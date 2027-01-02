# Exact and longest-prefix lookup

Use [Math.Tries](Tries.hf) when a key can have both an exact binding and
a less specific fallback. A `Trie<T>` is a persistent binary map for
the [mathematical target](../../../docs/tooling/elaboration-prototype.md#locked-mathematical-packages).
Start with `Empty<T>()`. A key is a `Path` of zero or more `Low` and
`High` steps ending at `Stop()`. `Bits` converts a Boolean vector in
order, with `false` taking the low branch. The empty path names the root.

## Forward a message

The [routing client](../../../examples/library-clients/routing/Table.hf)
accepts four-bit addresses. Suppose the root routes to port 7 and the
prefix `1` routes to port 0. Query address `1010` with no external fallback.

| Edit to that starting table | Exact lookup | Longest prefix | Why |
| --- | --- | --- | --- |
| None | `None` | `Some(0)` | The prefix `1` matches. Zero is a valid port. |
| Bind `10` to 3 | `None` | `Some(3)` | The longer prefix wins. |
| Remove `1` | `None` | `Some(7)` | Only the default matches. |
| Bind `1010` to 5 | `Some(5)` | `Some(5)` | An exact match wins over both prefixes. |

Call `Update(table, key, Some(port))` to install or replace a binding,
and `Update(table, key, None<Nat>)` to withdraw it. Each call returns a
new table. Removing a prefix leaves its descendants in place.
`Subtree(table, prefix)` gives a view rooted at the chosen prefix.
For example, within the subtree at `1`, the key `010` names the original
key `1010`. A lookup in the subtree can use a caller-supplied fallback
when it needs an inherited route.

## Proofs and costs

- `ReadUpdate` and `ReadOther` prove what happens at the edited key and
  at every other key. `SameReflexive` and `SameSound` justify the key comparison.
- `Rebase` proves that descending through two prefixes agrees with
  descending through their concatenation.
- `ExactWins` establishes precedence of an exact binding.
  `LongestPrefixCorrect` equates one downward pass carrying the last match with
  `Deepest`, a specification which checks descendants before falling back
  on the way up. Both use `Prefer`, which calls
  [`Core.Values.FirstSome`](../../core/values/Values.hf). Its `FirstSomeAssociative` law
  lets the proof regroup fallbacks without changing their priority.
- `RemoveSingleton` proves that deleting the only binding after insertion
  into an empty tree restores the empty constructor.

For an existing path of length `d`, reads and updates take `d` branch
steps. Updates rebuild at most `d + 1` nodes, reusing the other subtrees.
The update prunes unbound leaves. Raw constructors are public, so two trees
can still have the same bindings and different shapes. Compare their lookups
when reasoning about arbitrary inputs. For a representation that enforces
a unique shape by construction, see [Appel and Leroy's binary tries](https://arxiv.org/abs/2110.05063).

From the checkout root, [lock and replay](../../README.md#import-a-package)
`routing` v1. The [tests](../../../tools/tests/test_holdfast_tries.py)
also reject a wrong branch, a stale fallback, a broken comparator, a missed
prune, a wrong address width and a missing exclusion.
