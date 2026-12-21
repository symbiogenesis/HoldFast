/* SPDX-License-Identifier: Apache-2.0 */
/* [Hosted ABI and lifetime contract](../../docs/language/application-profile.md#rain-gauge-application). */
#include <node_api.h>
#include <stdlib.h>
#include <string.h>

/* A complete owned packet, with one byte for the resulting band. */
typedef struct { uint8_t data[20]; } Reading;
typedef struct {
    napi_ref callback;
    uint32_t generation;
    bool busy;
    Reading *queue;
    uint32_t capacity, count;
    uint32_t live, peak_live, peak_reserved;
#ifdef RAIN_TEST
    bool fail_growth;
#endif
} Subscription;

#define REQUIRE(call) do { if ((call) != napi_ok) {                         \
    napi_throw_error(env, "Binding", #call); return NULL;                   \
} } while (0)

static napi_value status(napi_env env, const char *message) {
    napi_value result;
    REQUIRE(napi_create_string_utf8(env, message, NAPI_AUTO_LENGTH, &result));
    return result;
}

static napi_value number(napi_env env, uint32_t value) {
    napi_value result;
    REQUIRE(napi_create_uint32(env, value, &result));
    return result;
}

/* Do not truncate, coerce, or invoke a user-controlled numeric conversion. */
static bool unsigned_value(napi_env env, napi_value arg, uint32_t limit, uint32_t *out) {
    double raw;
    if (napi_get_value_double(env, arg, &raw) != napi_ok ||
        !(raw >= 0 && raw <= limit) || (uint32_t)raw != raw) return false;
    *out = (uint32_t)raw;
    return true;
}

static void release(napi_env env, Subscription *s) {
    if (s->callback) napi_delete_reference(env, s->callback);
    s->callback = NULL;
    free(s->queue);
    s->queue = NULL;
    s->live = s->count = s->capacity = 0;
#ifdef RAIN_TEST
    s->fail_growth = false;
#endif
}

static void finalize(napi_env env, void *data, void *hint) {
    (void)hint;
    release(env, data);
    free(data);
}

static napi_value subscribe(napi_env env, napi_callback_info info) {
    size_t argc = 1;
    napi_value fn;
    void *data;
    REQUIRE(napi_get_cb_info(env, info, &argc, &fn, NULL, &data));
    Subscription *s = data;
    if (s->callback || s->busy) return status(env, "Busy");
    if (s->generation == UINT32_MAX) return status(env, "Exhausted");
    napi_valuetype type;
    if (!argc || napi_typeof(env, fn, &type) != napi_ok || type != napi_function)
        return status(env, "Callback");
    REQUIRE(napi_create_reference(env, fn, 1, &s->callback));
    s->peak_live = s->peak_reserved = 0;
    return number(env, ++s->generation);
}

static bool authorized(napi_env env, Subscription *s, size_t argc, napi_value *argv) {
    uint32_t id;
    return argc && s->callback && unsigned_value(env, argv[0], UINT32_MAX, &id)
        && id == s->generation;
}

static napi_value unsubscribe(napi_env env, napi_callback_info info) {
    size_t argc = 1;
    napi_value id;
    void *data;
    REQUIRE(napi_get_cb_info(env, info, &argc, &id, NULL, &data));
    if (!authorized(env, data, argc, &id)) return status(env, "Expired");
    release(env, data);
    return status(env, "Closed");
}

static const char *decode(napi_env env, napi_value input, Reading *reading, uint16_t *rain) {
    napi_typedarray_type type;
    napi_value buffer;
    size_t length;
    void *bytes;
    bool local;
    if (napi_get_typedarray_info(env, input, &type, &length, &bytes, &buffer, NULL) != napi_ok ||
        type != napi_uint8_array || length < 4 || length > 19 || !bytes ||
        napi_is_arraybuffer(env, buffer, &local) != napi_ok || !local) return "Shape";
    uint8_t *d = reading->data;
    memcpy(d, bytes, length);
    if (d[0] != length - 3) return "Shape";
    if (!holdfast_utf8_valid(d + 1, d[0])) return "Key";
    *rain = (uint16_t)(d[length - 2] * 256u + d[length - 1]);
    return ValidRain(*rain) ? NULL : "Rain";
}

static bool grow(Subscription *s) {
    if (s->count < s->capacity) return true;
#ifdef RAIN_TEST
    if (s->fail_growth) {
        s->fail_growth = false;
        return false;
    }
#endif
    uint32_t capacity = s->capacity ? 2 * s->capacity : 1;
    Reading *queue = malloc(capacity * sizeof(Reading));
    if (!queue) return false;
    s->peak_reserved = (capacity + s->capacity) * sizeof(Reading);
    if (s->count) memcpy(queue, s->queue, s->count * sizeof(Reading));
    free(s->queue);
    s->queue = queue;
    s->capacity = capacity;
    return true;
}

static napi_value submit(napi_env env, napi_callback_info info) {
    size_t argc = 2;
    napi_value args[2];
    void *data;
    REQUIRE(napi_get_cb_info(env, info, &argc, args, NULL, &data));
    Subscription *s = data;
    if (!authorized(env, s, argc, args)) return status(env, "Expired");
    if (s->busy) return status(env, "Busy");
    if (argc < 2) return status(env, "Shape");
    Reading reading = {0};
    uint16_t rain;
    const char *error = decode(env, args[1], &reading, &rain);
    if (error) return status(env, error);
    if (s->count == 4) return status(env, "Full");

    /* All borrowed bytes are dead before calling back. Close may free the old queue. */
    uint8_t *d = reading.data;
    napi_value callback, receiver, result, params[2];
    REQUIRE(napi_get_reference_value(env, s->callback, &callback));
    REQUIRE(napi_get_undefined(env, &receiver));
    REQUIRE(napi_create_string_utf8(env, (const char *)(d + 1), d[0], &params[0]));
    REQUIRE(napi_create_uint32(env, rain, &params[1]));
    s->busy = true;
    napi_status outcome = napi_call_function(env, receiver, callback, 2, params, &result);
    s->busy = false;
    if (outcome == napi_pending_exception) {
        napi_value exception;
        REQUIRE(napi_get_and_clear_last_exception(env, &exception));
        return status(env, "Exception");
    }
    if (outcome != napi_ok) return status(env, "Binding");
    if (!s->callback) return status(env, "Expired");
    uint32_t adjusted;
    if (!unsigned_value(env, result, UINT16_MAX, &adjusted) || !ValidRain((uint16_t)adjusted))
        return status(env, "Calibration");
    uint8_t band = RainBand((uint16_t)adjusted);
    d[d[0] + 1] = (uint8_t)(adjusted >> 8);
    d[d[0] + 2] = (uint8_t)adjusted;
    d[d[0] + 3] = band;
    if (!grow(s)) return status(env, "Allocation");
    s->queue[s->count++] = reading;
    s->live += d[0] + 4;
    if (s->live > s->peak_live) s->peak_live = s->live;
    return number(env, band);
}

static napi_value take(napi_env env, napi_callback_info info) {
    size_t argc = 1;
    napi_value id, value;
    void *data;
    REQUIRE(napi_get_cb_info(env, info, &argc, &id, NULL, &data));
    Subscription *s = data;
    if (!authorized(env, s, argc, &id)) return status(env, "Expired");
    if (s->busy) return status(env, "Busy");
    if (!s->count) return status(env, "Empty");
    size_t bytes = 4 + s->queue[0].data[0];
    REQUIRE(napi_create_buffer_copy(env, bytes, s->queue[0].data, NULL, &value));
    s->live -= bytes;
    --s->count;
    memmove(s->queue, s->queue + 1, s->count * sizeof(Reading));
    return value;
}

#ifdef RAIN_TEST
static napi_value last_generation(napi_env env, napi_callback_info info) {
    void *data;
    REQUIRE(napi_get_cb_info(env, info, NULL, NULL, NULL, &data));
    Subscription *s = data;
    if (s->callback || s->busy) return status(env, "Busy");
    s->generation = UINT32_MAX - 1;
    return number(env, s->generation);
}

static napi_value fail_growth(napi_env env, napi_callback_info info) {
    void *data;
    REQUIRE(napi_get_cb_info(env, info, NULL, NULL, NULL, &data));
    ((Subscription *)data)->fail_growth = true;
    return number(env, 1);
}

static napi_value stats(napi_env env, napi_callback_info info) {
    napi_value value;
    void *data;
    REQUIRE(napi_get_cb_info(env, info, NULL, NULL, NULL, &data));
    Subscription *s = data;
    uint32_t fields[] = {s->callback != NULL, s->count, s->live, s->capacity * sizeof(Reading),
                         s->peak_live, s->peak_reserved};
    REQUIRE(napi_create_buffer_copy(env, sizeof fields, fields, NULL, &value));
    return value;
}

#endif

static napi_value init(napi_env env, napi_value exports) {
    if (!check_widths()) {
        napi_throw_error(env, "ABI", "scalar round trip failed");
        return NULL;
    }
    Subscription *s = calloc(1, sizeof *s);
    if (!s || napi_set_instance_data(env, s, finalize, NULL) != napi_ok) {
        free(s);
        napi_throw_error(env, "Binding", "subscription initialization failed");
        return NULL;
    }
#define METHOD(name, fn) {name, NULL, fn, NULL, NULL, NULL, napi_default_method, s}
    napi_property_descriptor methods[] = {
        METHOD("subscribe", subscribe), METHOD("close", unsubscribe),
        METHOD("submit", submit), METHOD("take", take),
#ifdef RAIN_TEST
        METHOD("failGrowth", fail_growth), METHOD("stats", stats), METHOD("lastGeneration", last_generation),
#endif
    };
    REQUIRE(napi_define_properties(env, exports, sizeof methods / sizeof methods[0], methods));
    return exports;
}

NAPI_MODULE(rain, init)
