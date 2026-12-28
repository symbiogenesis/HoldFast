/* SPDX-License-Identifier: Apache-2.0 */
typedef struct holdfast_Link__Node Link;
typedef struct holdfast_Slot Slot;

static int same(const Link *a, const Link *b) {
    return a->Pool == b->Pool && a->Index == b->Index && a->Generation == b->Generation;
}

static int unchanged(const Slot *a, const Slot *b) {
    return a->Pool == b->Pool && a->Index == b->Index && a->Generation == b->Generation &&
           a->Live == b->Live && a->Readers == b->Readers && a->Pinned == b->Pinned &&
           a->Item.Value == b->Item.Value && same(&a->Child, &b->Child);
}

_Static_assert(sizeof(Link) == 3 && sizeof(Slot) == 20, "two slots reserve 8 data and 32 metadata bytes");

static int refused(Slot *a, Slot *b) {
    Slot left = *a, right = *b;
    return !Reset(a, b) && unchanged(a, &left) && unchanged(b, &right);
}

static int replacements(void) {
    Slot a = {0}, b = {.Index = 1}, foreign = {.Index = 1, .Pool = 1};
    if (!refused(&b, &a) || !refused(&a, &foreign)) return 21;
    for (unsigned pool = 0; pool < 256; ++pool) {
        if (a.Pool != pool || b.Pool != pool || a.Index || b.Index != 1 ||
            a.Live || b.Live || a.Generation || b.Generation || a.Readers || b.Readers ||
            a.Pinned || b.Pinned || !Initialize(&a, 9) || !Initialize(&b, 17)) return 22;
        Link parent = a.Child, target = b.Child;
        if (!SetChild(&a, &parent, &b, &target)) return 23;
        if (Close(&b, &target) || !Borrow(&a, &parent) || !refused(&a, &b) ||
            !Close(&a, &parent)) return 24;
        for (unsigned i = 1; i <= 255; ++i)
            if (!Borrow(&b, &target) || b.Readers != i || !refused(&a, &b)) return 25;
        Slot full = b;
        if (Borrow(&b, &target) || Recycle(&b, &target) || !unchanged(&full, &b)) return 26;
        for (unsigned old = 0; old < pool; ++old) {
            Link stale = {old, 1, 0};
            if (Resolves(&b, &stale) || Close(&b, &stale) || !unchanged(&full, &b)) return 27;
        }
        for (unsigned i = 255; i > 0; --i)
            if (!Close(&b, &target) || b.Readers != i - 1) return 28;
        for (unsigned side = 0; side < 2; ++side) {
            Slot *s = side ? &a : &b;
            s->Pinned = 1;
            if (!refused(&a, &b)) return 29;
            s->Pinned = 0;
        }
        if (pool == 255) return refused(&a, &b) ? 0 : 30;
        if (!Recycle(&a, &parent) || !Reset(&a, &b) || Resolves(&b, &target)) return 31;
    }
    return 32;
}

int main(void) {
    int status = replacements();
    if (status) return status;
    Slot parent = {.Pool = 1}, target = {.Pool = 1, .Index = 1}, other = {.Pool = 2, .Index = 1};
    unsigned char value = 0;
    if (!Initialize(&parent, 42) || !Initialize(&other, 7)) return 1;
    Link root = parent.Child, foreign = other.Child;
    if (!Follow(&parent, &root, &parent, &value) || value != 42) return 2;
    Link stale = {0};
    for (unsigned g = 0; g < 256; ++g) {
        if (!Initialize(&target, 73) || target.Generation != g || !target.Live) return 3;
        if (g && (Follow(&parent, &root, &target, &value) || value != 19 ||
                  SetChild(&parent, &root, &target, &stale))) return 11;
        Link child = target.Child;
        Link expected = {1, 1, g};
        if (!same(&child, &expected) || Resolves(&target, &foreign)) return 4;
        Slot before = parent;
        if (SetChild(&parent, &root, &other, &foreign) || !unchanged(&parent, &before)) return 5;
        for (unsigned blocked = 0; blocked < 2; ++blocked) {
            parent.Readers = blocked;
            parent.Pinned = !blocked;
            Slot snapshot = parent;
            if (SetChild(&parent, &root, &target, &child) || Recycle(&parent, &root) ||
                Initialize(&parent, 1) || !unchanged(&parent, &snapshot)) return 6;
        }
        parent.Readers = parent.Pinned = 0;
        if (!SetChild(&parent, &root, &target, &child) || !same(&parent.Child, &child) ||
            !Follow(&parent, &root, &target, &value) || value != 73) return 7;
        for (unsigned k = 0; k < 256; ++k) {
            Link trial = {1, 1, k};
            if (Resolves(&target, &trial) != (g == k)) return 8;
        }
        before = target;
        if (Recycle(&target, &child) != (g != 255)) return 9;
        if (g == 255) return !unchanged(&target, &before);
        value = 19;
        if (Follow(&parent, &root, &target, &value) || value != 19 || Recycle(&target, &child)) return 10;
        stale = child;
    }
    return 13;
}
