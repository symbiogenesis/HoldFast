/* SPDX-License-Identifier: Apache-2.0 */
typedef struct holdfast_Link__Node Link;
typedef struct holdfast_Slot Slot;

static int same(Link a, Link b) {
    return a.Pool == b.Pool && a.Index == b.Index && a.Generation == b.Generation;
}

static int unchanged(Slot a, Slot b) {
    return a.Pool == b.Pool && a.Index == b.Index && a.Generation == b.Generation &&
           a.Live == b.Live && a.Readers == b.Readers && a.Pinned == b.Pinned &&
           a.Item.Value == b.Item.Value && same(a.Child, b.Child);
}

int main(void) {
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
        if (!same(child, (Link){1, 1, g}) || Resolves(&target, &foreign)) return 4;
        Slot before = parent;
        if (SetChild(&parent, &root, &other, &foreign) || !unchanged(parent, before)) return 5;
        for (unsigned blocked = 0; blocked < 2; ++blocked) {
            parent.Readers = blocked;
            parent.Pinned = !blocked;
            Slot snapshot = parent;
            if (SetChild(&parent, &root, &target, &child) || Recycle(&parent, &root) ||
                Initialize(&parent, 1) || !unchanged(parent, snapshot)) return 6;
        }
        parent.Readers = parent.Pinned = 0;
        if (!SetChild(&parent, &root, &target, &child) || !same(parent.Child, child) ||
            !Follow(&parent, &root, &target, &value) || value != 73) return 7;
        for (unsigned k = 0; k < 256; ++k) {
            Link trial = {1, 1, k};
            if (Resolves(&target, &trial) != (g == k)) return 8;
        }
        before = target;
        if (Recycle(&target, &child) != (g != 255)) return 9;
        if (g == 255) return !unchanged(target, before);
        value = 19;
        if (Follow(&parent, &root, &target, &value) || value != 19 || Recycle(&target, &child)) return 10;
        stale = child;
    }
    return 13;
}
