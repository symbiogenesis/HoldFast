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
| Embedded Octicons GitHub mark in the [playground](docs/index.html) | [MIT](LICENSES/MIT.txt) |
| Verbatim texts under [LICENSES/](LICENSES/) | Terms stated by each license steward |

## File markings

Begin original source, configuration, and comment-bearing site assets with
the SPDX license identifier in that format's comment syntax. Markdown, JSON,
lock files, and binary assets use the path assignments in [REUSE.toml](REUSE.toml).

<!-- REUSE-IgnoreStart -->

```text
# SPDX-License-Identifier: Apache-2.0
```

<!-- REUSE-IgnoreEnd -->

[REUSE.toml](REUSE.toml) supplies copyright and license assignments by path.
`python tools/run.py check` verifies assignments and opening marks for tracked
files, checks additional SPDX license declarations against those assignments,
and verifies the embedded MIT notice and the tracked license texts. Paths in the
manifest's `closest` annotations are relative to the repository root. `*` matches
within a path component and `**` matches recursively. The last matching
annotation supplies the assignment. [Validation commands](tools/README.md#commands)

Run `reuse lint` from the repository root for a full REUSE specification audit.
[FSFE REUSE tool](https://reuse.software/dev/)

## Terms this tree does not carry

No tracked file is subject to a reciprocal or non-commercial license.
Verify the selected revision's own license and dependency notices before
incorporating an upstream. Record the scope of use and distribution in
[THIRD-PARTY.md](THIRD-PARTY.md).
