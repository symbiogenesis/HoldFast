# Repository licensing

Copyright 2026 Edward Miller.

[REUSE.toml](REUSE.toml) assigns the licenses for this repository. The
[license texts](LICENSES/) govern their terms. [THIRD-PARTY.md](THIRD-PARTY.md)
records upstream terms and the scope of HoldFast's use.

## Repository licenses

| Path | License |
| --- | --- |
| Original Markdown and `docs/evidence/*.json` | [CC-BY-4.0](LICENSES/CC-BY-4.0.txt) |
| Original code, examples, site assets, configuration, and dependency lock metadata | [Apache-2.0](LICENSES/Apache-2.0.txt) |
| Octicons GitHub mark ([SVG asset](docs/github.svg)) | [MIT](LICENSES/MIT.txt) |
| Verbatim texts under [LICENSES/](LICENSES/) | Terms stated by each license steward |

## File markings

Begin original source, configuration, and comment-bearing site assets with
the SPDX license identifier in that format's comment syntax. Markdown, JSON,
lock files, `py.typed` markers and binary assets use the path assignments
in [REUSE.toml](REUSE.toml).

<!-- REUSE-IgnoreStart -->

```text
# SPDX-License-Identifier: Apache-2.0
```

<!-- REUSE-IgnoreEnd -->

[REUSE.toml](REUSE.toml) supplies copyright and license assignments by path.
`python tools/run.py check` uses [MarkGuard](tools/README.md#shared-licensing-checks)
to compare tracked assignments, opening marks, copyright declarations and
license text digests with the [repository policy](licensing.toml).
It also verifies the full MIT notice embedded in the SVG asset.
Paths in the manifest's `closest` annotations are relative to the repository
root. `*` matches within a path component and `**` matches recursively. The last
matching annotation supplies the assignment. [Validation commands](tools/README.md#commands)

For an independent audit, run `python tools/run.py licensing audit` with the
[reference tool](tools/README.md#shared-licensing-checks) on the search path.

## Terms this tree does not carry

No tracked file is subject to a reciprocal or non-commercial license.
Verify the selected revision's own license and dependency notices before
incorporating an upstream. Record the scope of use and distribution in
[THIRD-PARTY.md](THIRD-PARTY.md).
