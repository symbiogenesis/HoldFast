# Third-Party Software and References

This file records the selected revisions, licensing terms, and uses of
HoldFast's third-party dependencies and development tools. It also identifies
references evaluated for possible reuse. [Repository licensing](COPYRIGHT.md)

## CheriAsm

HoldFast tracks a [source pin](tools/cheriasm-pin.json) for
[CheriAsm](https://github.com/symbiogenesis/CheriAsm). The
[runner](tools/run.py) prepares the Python package from that commit and
verifies its file digests. HoldFast redistributes the package under
[Apache-2.0](LICENSES/Apache-2.0.txt) in the
[offline starter](tools/README.md#offline-release-closure). HoldFast supplies
the [encoding table](tools/generated/dialect-table.json) and checks the
[packet images](tools/README.md#shared-cheri-assembler) it builds.

```text
CheriAsm
Copyright 2026 Edward Miller
Adapted from FreeHold and HoldFast.
```

## GitFanout

The [worktree and batch commands](tools/fanout.md#shared-gitfanout-manager)
use [GitFanout](https://github.com/symbiogenesis/GitFanout) under
[Apache-2.0](LICENSES/Apache-2.0.txt). HoldFast records the reviewed
commit and module digests in a [pin](tools/gitfanout-pin.json).
Developers and CI load the package into an ignored cache. HoldFast does
not redistribute it in the source tree, starter or compiler runtime.

```text
GitFanout
Copyright 2026 Edward Miller
Adapted from FreeHold and HoldFast.
```

## MarkGuard

HoldFast uses [MarkGuard](https://github.com/symbiogenesis/MarkGuard)
as an external development tool under [Apache-2.0](LICENSES/Apache-2.0.txt).
The [pin](tools/markguard.json) records the reviewed Git commit and module
digests. HoldFast does not redistribute MarkGuard in its source tree,
compiler runtime or offline starter.
The [optional audit](tools/README.md#shared-licensing-checks) invokes
[FSFE REUSE](https://reuse.software/dev/) as a separately installed
development command. HoldFast does not redistribute that executable.

```text
MarkGuard
Copyright 2026 Edward Miller
Adapted from HoldFast and FreeHold.
```

## ArenaPlan placement cases

The [shared placement cases](tools/tests/fixtures/arena-placement-cases.json) are a
verbatim copy of the [expanded cases](https://github.com/symbiogenesis/ArenaPlan/blob/3b4be87b0eed700544a5bfa32f987f668a368c52/examples/cross-check/expanded.json) from
[ArenaPlan](https://github.com/symbiogenesis/ArenaPlan), copyright 2026
Edward Miller. The file has SHA-256
`1addb708ebbf46725aa63295908caf42694e3162c09072f9bc2cd5f1c0c0e98b`.
ArenaPlan distributes these synthetic inputs under
[Apache-2.0](LICENSES/Apache-2.0.txt). HoldFast ships the inputs for
[placement checks](docs/assurance/arena-placement.md#proof-and-checks).

The [lifetime exporter](tools/toolchain/arena_lifetimes.py) optionally builds
the [ArenaPlan binding](https://github.com/symbiogenesis/ArenaPlan/tree/f8c5a7f979dcdf1d7261a6f75799c97b59a02252)
from a local clone at the pinned commit under Apache-2.0. HoldFast does
not redistribute the extension or its sources.

## Documentation highlighting

The [Pages builder](docs/tooling/playground.md#language-guides-and-discovery)
uses pinned Pygments 2.21.1 to tokenize labeled code blocks. The selected
[license](https://github.com/pygments/pygments/blob/2.21.1/LICENSE) is BSD-2-Clause.
The wheel is a locked build dependency. The published Pages output contains
HoldFast's authored snippets with HTML spans and HoldFast's CSS.

The site renderer and repository corpus reader use `markdown-it-py` 4.4.0
with `mdurl` 0.1.2 under MIT terms. The renderer emits HoldFast's Markdown as HTML and the
corpus reader uses parser source maps for tracked checks. The libraries stay
in the build environment. [markdown-it-py license](https://github.com/executablebooks/markdown-it-py/blob/v4.4.0/LICENSE)
· [mdurl license](https://pypi.org/project/mdurl/0.1.2/#metadata)

## Offline JSON Schema validation

The [schema validator](tools/toolchain/schema.py) and [SARIF producer](tools/toolchain/sarif.py)
use `jsonschema-rs` 0.68.0 under the
[MIT license](https://github.com/Stranger6667/jsonschema/blob/python-v0.68.0/LICENSE),
copyright 2020–2026 Dmitry Dygalo. Both disable external reference retrieval.
The [Python lock](tools/uv.lock) pins the wheels, whose CycloneDX inventories
list the bundled Rust dependencies and their licenses. The native extension
stays in the tools environment. HoldFast distributes no validator source or binaries.

## Model and compiler inspection

The [locked Python tools](tools/pyproject.toml) use the following packages
locally. HoldFast distributes its adapters and lock metadata. No upstream
source, wheel or native extension is bundled with the compiler or website.

- [`musil` 0.36.23](https://pypi.org/project/musil/0.36.23/) checks finite
  progress queries. Its wheel includes the MIT license, copyright 2026
  Jorge Cardona.
- [`pyelftools` 0.33](https://github.com/eliben/pyelftools/blob/v0.33/LICENSE)
  reads ELF and DWARF under the Unlicense. The bundled
  [Construct](https://github.com/eliben/pyelftools/blob/v0.33/elftools/construct/LICENSE)
  code is MIT, copyright 2009 Tomer Filiba and 2010–2011 Corbin Simpson.
- The [`tree-sitter` 0.27.0](https://pypi.org/project/tree-sitter/0.27.0/)
  Python binding and [`tree-sitter-c` 0.24.2](https://pypi.org/project/tree-sitter-c/0.24.2/)
  grammar inspect emitted C. Their wheels include MIT notices for Max
  Brunsfeld and GitHub (2019) and Max Brunsfeld (2014), respectively.

## Rocq4All

The optional [kernel comparison](docs/extensions/proof-automation-kernel-diversity.md#rocq4all-trial)
uses two external files from the Galilei demonstration. Save the linked
files under their listed names in the same directory. The runner checks
both hashes before starting Node.js. No upstream source, binary or
JavaScript bundle ships in HoldFast or its playground.

| External file | SHA-256 |
| --- | --- |
| [worker.js](https://galilei.com/research/who-specs-the-provers/checker/assets/h81bk4mysawawksi6m43jr77i2i6i4ld-rocq4all-independent-checker-web/worker.js) | `97b25d1e1d8ba1e614967e60adcdcd570c36981ac5a4e2eec1d9751d8fd8d024` |
| [checker.wasm](https://galilei.com/research/who-specs-the-provers/checker/assets/h81bk4mysawawksi6m43jr77i2i6i4ld-rocq4all-independent-checker-web/checker.wasm) | `8277a5b017a1318107a25eedcb96a6883c8ffe88ec78be8c8d9b459c53c2c01c` |

The [demo viewer](https://galilei.com/research/who-specs-the-provers/checker/viewer.js) reports Rocq4All
revision `6cf8df87f9ed492f864550796a539d05c5d10616`. At that revision
the [project](https://github.com/MetaRocq/Rocq4All/blob/6cf8df87f9ed492f864550796a539d05c5d10616/LICENSE)
and [partial library](https://github.com/MetaRocq/Rocq4All/blob/6cf8df87f9ed492f864550796a539d05c5d10616/utils/partial/LICENSE)
have MIT licenses. The [set model notice](https://github.com/MetaRocq/Rocq4All/blob/6cf8df87f9ed492f864550796a539d05c5d10616/setmodel/NOTICE)
identifies material under CC-BY-4.0. The reported revision supplies
context for the format. The hashes identify the actual trial files.
The trial establishes neither a reproducible build from those sources
nor redistribution rights for the hosted bundle.

## Independent SCIP reader

The locked-package index targets the [SCIP schema at revision `1c2b6db`](https://github.com/scip-code/scip/blob/1c2b6db7e560d5233c944f36e4ac1377cc6963fc/scip.proto),
SHA-256 `b38021b65ef90cbbf6af9c829ff75192859ad9b5da05439ef154bea4ceb2bf03`.
The [offline qualification](tools/toolchain/scip_reader.py) invokes the external
Linux ARM64 `scip print --json` reader and queries its decoded occurrences and
relationships for the current and renamed package. Supply the `scip` executable
from the [v0.10.0 release](https://github.com/scip-code/scip/releases/tag/v0.10.0).
The archive has SHA-256 `6ab677dc2c4bf2955975d0530766152e45daaa988f9404068d8adecacd0bb24c`
and the executable has SHA-256 `2e808bcfc73711f1ab598412ac6ec6f7c68c2c3c07e02f63b05221a2250a357e`.
The selected revision's [license](https://github.com/scip-code/scip/blob/1c2b6db7e560d5233c944f36e4ac1377cc6963fc/LICENSE)
is Apache-2.0. The schema and reader are external development inputs. HoldFast
distributes its own encoder and qualification harness.

The qualification resolves decoded relationship targets after collecting symbols
from all documents. In v0.10.0 the separate `scip lint` command checks each
document's relationships while traversing an unordered document map. It can
report a missing target when it visits a generated definition before its
authored source. [Upstream linter](https://github.com/scip-code/scip/blob/1c2b6db7e560d5233c944f36e4ac1377cc6963fc/cmd/scip/lint.go)

<a id="independent-sarif-importer"></a>

## Independent SARIF importer

The optional [pure batch SARIF qualification](docs/tooling/tooling-protocols.md#qualified-pure-batch-sarif)
uses the external `sarif-tools` 3.0.5 importer. Its wheel license specifies MIT,
copyright Microsoft Corporation. Qualification imports its reader API with
`jsonpath-ng` 1.18.0 (Apache-2.0) and PyYAML 6.0.5 (MIT, copyright
2017–2021 Ingy döt Net and 2006–2016 Kirill Simonov).
The `jsonpath-ng` wheel includes PLY 3.11. Its `lex.py` and `yacc.py`
carry the three-clause BSD license, copyright 2001–2018 David M. Beazley
(Dabeaz LLC).
The isolated process reads the pinned wheel ZIPs directly. The PyYAML
wheel's native extension and the reader's report-export dependencies are
outside the exercised pure-Python closure.

[Reader license](https://github.com/microsoft/sarif-tools/blob/v3.0.5/LICENSE) · [jsonpath-ng release](https://pypi.org/project/jsonpath-ng/1.18.0/) · [PyYAML release](https://pypi.org/project/PyYAML/6.0.5/)

| External wheel | SHA-256 |
| --- | --- |
| `sarif_tools-3.0.5-py3-none-any.whl` | `682d22559095ca4a210a401e21f0585fdb8015e826c0d160ab3cbadee326952f` |
| `jsonpath_ng-1.18.0-py3-none-any.whl` | `9ac6c390bb4119d82504c047d430fb8785cb135458e5a1c2874a4246fa900f6a` |
| `pyyaml-6.0.5-cp315-cp315-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl` | `0f935902142c023cf270be95ea6ef994e733d066bfc6b9f1427060bf46776a53` |

The schema input is the official
[OASIS SARIF 2.1.0 schema](https://docs.oasis-open.org/sarif/sarif/v2.1.0/os/schemas/sarif-schema-2.1.0.json),
SHA-256 `ad6db49878699b091f3eeb765b6e29e92a34bad4da88664d000c923b549c3a25`.
The [standard's notices](https://docs.oasis-open.org/sarif/sarif/v2.1.0/os/sarif-v2.1.0-os.html)
and [repository license](https://github.com/oasis-tcs/sarif-spec/blob/main/LICENSE.md)
give copyright 2020 OASIS Open, with its stated document,
computer-language-definition and IPR policies. The schema remains an external
development input checked by the [offline validator](#offline-json-schema-validation).
Its contents are not relicensed or vendored into this tree. No upstream schema,
reader, dependency source, wheel or native binary is copied into the tracked
tree, compiler runtime, or a HoldFast/FreeHold image. Retained reports contain
HoldFast-authored fixtures, observed records and tool identities. This use is
limited to local development qualification.

## Independent compilation database reader

The native [C bridge qualification](docs/tooling/tooling-protocols.md#locked-mathematical-package-builds)
runs Ubuntu ARM64 `clang-scan-deps` from LLVM 21.1.8,
SHA-256 `268678d396d51830acbe20f958005cecc9ac155de5822807e3390c0ed3cde995`.
The selected [Clang license](https://github.com/llvm/llvm-project/blob/llvmorg-21.1.8/clang/LICENSE.TXT)
and the installed Ubuntu package's copyright record specify Apache-2.0 with LLVM
exceptions. The reader consumes local compilation databases as an external
development tool. Its executable and upstream source remain outside the repository
and release artifacts.

## LLVM optimization remark reader

The [remarks qualifier](docs/tooling/tooling-protocols.md#compiler-decisions-and-performance-traces)
runs Ubuntu ARM64 `llvm-remarkutil` and `libLLVM.so.21.1` as external development
tools. Both come from LLVM 21.1.8, Ubuntu package revision `1:21.1.8-6ubuntu1`.
The executable SHA-256 is `18bdbf0d5d387911b585cd97786ffcb3dcdcc8a539784a2963e293afdec208a3`
and the shared library SHA-256 is `a8d595321c634d717fe5d8a03396837c5631b389698125b93061b7638d5a6e7c`.
The revision's [LLVM license](https://github.com/llvm/llvm-project/blob/llvmorg-21.1.8/llvm/LICENSE.TXT)
specifies Apache-2.0 with LLVM Exceptions and identifies separately licensed
third-party components. Ubuntu's `libllvm21` copyright record has SHA-256
`b2ed2fd344e8ddbf2e0c83113bd40fa1853438be61a0ff20af5acd187c07cbf6`.
The tracked tree distributes HoldFast's harness and authored fixture records. LLVM
executables, shared libraries and upstream source stay with the external tool
installation.

## JavaScript linter

The [repository gate](tools/toolchain/javascript.py) runs the standalone
[Oxlint 1.100.0 release](https://github.com/oxc-project/oxc/releases/tag/oxlint_v1.100.0).
It verifies the Windows or Linux archive and executable before use. Oxlint is
MIT, copyright VoidZero Inc., contributors and Boshen. The binaries are cached
for development and CI and are outside the repository and published site.
[Upstream license](https://github.com/oxc-project/oxc/blob/oxlint_v1.100.0/LICENSE)

<a id="independent-gallina-source-map-reader"></a>
<a id="boolean-web-execution-engine"></a>

## Independent Node.js runtime

The [Gallina source map lookup](tools/toolchain/gallina_source_map.py) uses
`node:module` SourceMap. The [Boolean web exporter](tools/toolchain/web_output.py)
executes generated ES modules, and the [syntax qualifier](tools/toolchain/highlight_qualification.py)
runs Tree-sitter generation and the TextMate consumer. The
[rain gauge trial](docs/language/application-profile.md#rain-gauge-application)
loads a locally built C11 add-on through Node-API 10. It uses the release's
external headers, TypeScript execution, HTTP and built-in SQLite 3.54.1.
The add-on and headers stay in local test builds. The repository distributes
only the original binding and trial sources. These tools check the shared
[executable and Node-API header pins](tools/toolchain/node_runtime.py).
Supply Node.js 26.15.1 from the [official Linux ARM64 release archive](https://nodejs.org/dist/v26.15.1/node-v26.15.1-linux-arm64.tar.xz).
The [release checksums](https://nodejs.org/dist/v26.15.1/SHASUMS256.txt) give archive
SHA-256 `47740c479c839dec174bfffccda8207540211c4d33031759fa168472f2fa6420`.
Its `bin/node` has SHA-256 `62ef2e996f2243b00e542354359321a1fad6325906847ae49f6df1db3c2b5f5b`.
Preserve the release layout. Pass that executable with `--node PATH` to the
source-map, rain, syntax and Boolean web qualifiers. The web exporter also
accepts the pinned executable on PATH. Node.js stays external and is MIT with
separate notices for bundled dependencies.
[SourceMap API](https://nodejs.org/download/release/v26.15.1/docs/api/module.html#class-modulesourcemap)
· [Release license and notices](https://github.com/nodejs/node/blob/v26.15.1/LICENSE)

## CI environment setup and audits

The static checks, Pages build and dependency audit use the shared
[tool setup action](.github/actions/setup-toolchain/action.yml). It invokes
`actions/setup-python` v7.1.0 at `6d4fd22b20465ccc0f7354476588e8df7c9ca0e0`.
The action is MIT, copyright 2018 GitHub, Inc. and contributors. Its upstream
code and runtime stay in hosted development tooling.
[Action license](https://github.com/actions/setup-python/blob/6d4fd22b20465ccc0f7354476588e8df7c9ca0e0/LICENSE)

The setup action installs the exact `uv` version from the
[tool manifest](tools/pyproject.toml). `uv` 0.14.0 is available under
Apache-2.0 or MIT and checks the Python lock against upstream advisories in the
[dependency audit workflow](.github/workflows/dependency-audit.yml).
The [static workflow](.github/workflows/static.yml) uses locked `zizmor` 1.33.1
(MIT) for offline workflow analysis. These tools stay in the development environment.
[uv Apache-2.0](https://github.com/astral-sh/uv/blob/0.14.0/LICENSE-APACHE)
· [uv MIT](https://github.com/astral-sh/uv/blob/0.14.0/LICENSE-MIT)
· [zizmor license](https://github.com/zizmorcore/zizmor/blob/v1.33.1/LICENSE)

The [Pages build](.github/workflows/pages.yml) uses
[`actions/upload-pages-artifact` v5.0.1](https://github.com/actions/upload-pages-artifact/blob/184611a949513b20f61dfa428290541c8711cfdf/action.yml)
to archive `out/site`. The composite pins `actions/upload-artifact` v7.0.1
at `043fb46d1a93c77aae656e7c1c64a875d1fc6a0a` to upload the tar file.
Both actions use the MIT license. Their code and bundled dependencies
run on the hosted runner and stay outside the published site.
[Pages upload license](https://github.com/actions/upload-pages-artifact/blob/184611a949513b20f61dfa428290541c8711cfdf/LICENSE)
· [Artifact upload license](https://github.com/actions/upload-artifact/blob/043fb46d1a93c77aae656e7c1c64a875d1fc6a0a/LICENSE)
· [Dependency notices](https://github.com/actions/upload-artifact/tree/043fb46d1a93c77aae656e7c1c64a875d1fc6a0a/.licenses/npm)

<a id="browser-editor-assets"></a>

## Browser playground assets

The [HoldFast playground](docs/tooling/playground.md) bundles the standalone
editor contributions and default editor worker from the ESM distribution of
`monaco-editor` 0.58.0, revision `a310cd1f26fa78568172faa19d252c0c11b90256`.
The [npm archive](https://registry.npmjs.org/monaco-editor/-/monaco-editor-0.58.0.tgz)
has SHA-256 `253af1cef64c21ada6743ab7b6786116fa00e30a0a42107f860e7a745d0ebfde`.
Its `LICENSE` specifies MIT, copyright 2016–present Microsoft Corporation.
Pages and the loopback server distribute verified minified modules, styles,
the original Codicons font and the following notices under `monaco/`.
The [asset preparation tool](tools/toolchain/site_monaco.py) owns the byte pins.
Preparation replaces Monaco's embedded DOMPurify module with the exact release
listed below. The dependency updater qualifies the resulting editor and worker in Chromium.

| Published notice | Scope |
| --- | --- |
| `LICENSE.txt` and `ThirdPartyNotices.txt` | Monaco MIT and the upstream notices, including marked, TypeScript, Unicode, DOM, WebGL and HTML materials under their stated terms |
| `DOMPurify-LICENSE.txt` | Cure53 and contributors, using the Apache-2.0 option from [DOMPurify 3.5.3](https://github.com/cure53/DOMPurify/blob/3.5.3/LICENSE) |
| `babel-LICENSE.txt` | MIT copyright Sebastian McKenzie and contributors, with Facebook, Inc. attribution for regenerator. DOMPurify bundles iterator and generator helpers. The notice comes from the [@babel/helpers 7.29.20 archive](https://registry.npmjs.org/@babel/helpers/-/helpers-7.29.20.tgz) selected by the [sanitizer lock](https://github.com/cure53/DOMPurify/blob/3.5.3/package-lock.json). |
| `VSCode-Diff-LICENSE.txt` | MIT copyright Microsoft Corporation from the [@vscode/diff 0.0.2-145 package](https://registry.npmjs.org/@vscode/diff/-/diff-0.0.2-145.tgz) |
| `Codicons-LICENSE.txt` | CC-BY-4.0 attribution and terms for [Microsoft and contributors' Codicons](https://github.com/microsoft/vscode-codicons#legal-notices) |

The preparation tool runs esbuild 0.28.2 as a native build tool and verifies its
platform archive before extraction. Its [license](https://github.com/evanw/esbuild/blob/v0.28.2/LICENSE.md)
is MIT, copyright 2020 Evan Wallace. The esbuild executable, input archives and
generated browser assets remain outside the tracked tree. Only the generated
browser assets and their notices enter the Pages artifact and loopback allowlist.

The [playground header](docs/index.html) uses Primer Octicons v19.44.0's
[16-pixel GitHub mark](https://github.com/primer/octicons/blob/29e4a4b83fd280f6bb05ac903e5ea36aa80001b7/icons/mark-github-16.svg)
as a link to the HoldFast repository. Its [release license](https://github.com/primer/octicons/blob/29e4a4b83fd280f6bb05ac903e5ea36aa80001b7/LICENSE)
is MIT, copyright 2026 GitHub Inc. Both the hosted and local playgrounds serve
the [standalone SVG](docs/github.svg) containing the complete license notice.
Use of the mark follows
[GitHub's logo guidelines](https://brand.github.com/foundations/logo).

<a id="independent-trace-importer"></a>

## Independent trace importer

The optional [pure trace qualification](docs/tooling/pure-prototype.md#bounded-compiler-traces)
uses an externally provisioned Perfetto `v60.0` `trace_processor_shell`, revision
`94182a3dcb832f85f16f14f5788e9e93e4b5425e`. Its revision's
[LICENSE](https://github.com/google/perfetto/blob/v60.0/LICENSE)
has SHA-256
`9b569417be9f195f8ffa709a23836c4e0f880b2752b09653baa8a98d3b02db3a` and specifies
Apache-2.0 for the principal work, copyright 2017 The Android Open Source
Project, with the file-specific Chromium BSD notice, syntaqlite Apache-2.0
notice, public-domain parser-grammar declaration and Niels Provos BSD notice
stated in that same file. The reader runs only as an independent local
development tool; no upstream source, executable, library or wrapper is copied
into the tracked tree, compiler runtime or a HoldFast/FreeHold image. This record
does not authorize a distribution closure.

The harness accepts these exact official standalone prebuilts, checking bytes
before and after qualification and checking their reported source revision:

| Target | Official executable | SHA-256 |
| --- | --- | --- |
| Windows AMD64 | [trace_processor_shell.exe](https://commondatastorage.googleapis.com/perfetto-luci-artifacts/v60.0/windows-amd64/trace_processor_shell.exe) | `3227674c9abb7338a6e2480dc887b09bb0d9dc8fd7a4ec840c8684e747327f4e` |
| Linux AMD64 | [trace_processor_shell](https://commondatastorage.googleapis.com/perfetto-luci-artifacts/v60.0/linux-amd64/trace_processor_shell) | `57f1f64decc7be0b8251d9ad15e2917efbb737c0ca7b320ad3211a419f3f20cf` |
| Linux ARM64 | [trace_processor_shell](https://commondatastorage.googleapis.com/perfetto-luci-artifacts/v60.0/linux-arm64/trace_processor_shell) | `eb0f338765532d24d7509f2551d5c7cb315f11e67bae3906cd4c9e87aa98f9cc` |

The command requires the reader path explicitly and performs no downloads or
dependency installation. The executable remains in an ignored external-tool
directory alongside the upstream license; retained reports contain HoldFast-authored
fixture data, SQL observations and tool identities. Qualification of one target
does not claim execution on every target in the pin table or browser UI coverage.

<a id="independent-syntax-consumers"></a>

## Independent syntax consumers

The optional [editor-asset qualification](docs/tooling/highlighting.md) runs
Tree-sitter CLI `0.27.3`, revision
`a1e07467b9bcfffe154936c496450ef0f7c0e80a`, as an independent parser/query
consumer and generator. Its revision's
[LICENSE](https://github.com/tree-sitter/tree-sitter/blob/v0.27.3/LICENSE)
specifies MIT, copyright 2018 Max Brunsfeld, and has SHA-256
`c5cfb43042b6b72045f4ba997834d0a7786d2793d91680868b5815b39f14fc78`.
The official
[Linux ARM64 release archive](https://github.com/tree-sitter/tree-sitter/releases/download/v0.27.3/tree-sitter-linux-arm64.gz)
has SHA-256 `e6f441fac912f570d5acb20102207d72ed7dd45ce4f14db6396e1a72efbbb1e5`.
Its executable has SHA-256
`8bcb3122580752180213d3e006910d925bcd29e5e011fb7a9cfc911efc011898`.
Generated parser C, Tree-sitter runtime headers, compiled language libraries and
the CLI remain in isolated/ignored development directories with upstream
notices; none is copied into tracked source or a HoldFast/FreeHold image. The
tracked grammar, queries and external scanner are original Apache-2.0 work.

The lexical consumer is Microsoft's VS Code tokenization engine
[`vscode-textmate` `9.4.1`](https://registry.npmjs.org/vscode-textmate/-/vscode-textmate-9.4.1.tgz)
(archive SHA-256 `af75054e838d6157ee7b51a5318ffe3f0247bdde5e5c52db51571e4984c53e75`)
with [`vscode-oniguruma` `2.0.1`](https://registry.npmjs.org/vscode-oniguruma/-/vscode-oniguruma-2.0.1.tgz)
(archive SHA-256 `3b42911fd9609f2cc3b9c6dd52236b3da73780e633aa7dc381267006b7e7da21`),
running on the [Node.js host runtime](#independent-nodejs-runtime). Both packages
specify MIT, copyright Microsoft Corporation.
`vscode-textmate/LICENSE.md` SHA-256
`b5cb7ff7859e7d282d98fc43ab081b0dda5dc659dc3385cf65740c759a7e6a6c`
and `vscode-oniguruma/LICENSE.txt` SHA-256
`ddde8aba8fe72b4830e27901fc78733eb6db7b6c653161075de213a6adeda3fd`.
Oniguruma's package `NOTICES.txt` has SHA-256
`615d94d89eacc046241518c247f6650a5df80d1adf4b284a756f500867620b35`.
The bundled Oniguruma `6.9.5_rev1` is BSD-2-Clause, copyright 2002-2020 K. Kosako.
Their pinned JavaScript/Wasm implementation bytes and release metadata are
checked by the [qualifier](tools/toolchain/highlight_qualification.py).
Packages and notices remain externally provisioned local development tools;
no upstream JavaScript, Wasm, package or Node runtime is vendored, added to the
Python environment or distributed in the syntax extension or a HoldFast/FreeHold
image. The harness records the selected Node executable and refuses changed
runtime bytes before publishing the report.

<a id="development-tools-contained-by-use"></a>

## Development parser generator

The [Menhir switch](tools/opam/menhir.lock) supplies Dune and OCaml to build the
[Menhir fork at `3f178a1fe1fb22edde7fc8333864d1dcf4997256`](https://github.com/symbiogenesis/Menhir/tree/3f178a1fe1fb22edde7fc8333864d1dcf4997256).
The [source pin](tools/toolchain/menhir_fork.py) binds its filtered Git archive
by SHA-512. HoldFast builds the generator privately in native build directories.
The independent [proof switch](tools/opam/rocq.lock) installs Rocq 9.3.1
and Stdlib 9.2.0. OCaml uses LGPL-2.1-or-later with the OCaml linking exception.
Rocq core and Stdlib use LGPL-2.1-only. The installed toolchains stay in local
opam prefixes.
[Menhir OCaml 5.5.2 license](https://github.com/ocaml/ocaml/blob/5.5.2/LICENSE)
· [Rocq OCaml 5.5.2 license](https://github.com/ocaml/ocaml/blob/5.5.2/LICENSE)
· [Rocq license](https://github.com/rocq-prover/rocq/blob/V9.3.1/LICENSE)
· [Stdlib license](https://github.com/rocq-prover/stdlib/blob/V9.2.0/LICENSE)

The proof switch uses [ocamlfind 1.9.9~preview](https://opam.ocaml.org/packages/ocamlfind/ocamlfind.1.9.9~preview/)
for OCaml 5.5 support. This [MIT-licensed revision](https://github.com/ocaml/ocamlfind/blob/1faecd4016c615e1d8806643c8e4eb3d08dcdf97/LICENSE)
stays in the local build environment.

Both switches use the `compiler-cloning.enabled` virtual build package
to select how opam constructs OCaml. Its opam metadata is CC0-1.0+ and stays
in the local switch. [Package definition](https://opam.ocaml.org/packages/compiler-cloning/compiler-cloning.enabled/opam)

HoldFast runs Menhir's code backend in isolated native build directories.
It links no Menhir runtime into the development parser. The fork's root
`LICENSE` has SHA-256
`9c97527b92b577647880abd2a5eaf5bf0f3b3df1bd09d9f93fc4e103eb1d30d5`.
The generator is GPL-2.0-only. Its bundled Fix, PPrint, and Bitsets libraries
use LGPL-2.0-only with their OCaml linking exceptions. GPL v2 section 0 makes
coverage of generator output depend on whether the output is based on the generator.
Distributing generated source, binaries or the compiler bootstrap requires
qualification of their terms. [Parser qualification](docs/tooling/parser.md#promotion-and-retirement)

### HoldFast parser support library

The [checked-parser qualification](docs/tooling/parser.md#rocq-support-prerequisite)
builds the generator and `coq-menhirlib` from the same authenticated fork
revision. The `coq-menhirlib/LICENSE` specifies
LGPL-3.0-or-later and has SHA-256
`218c42550a9b4ff6e48bf38218908755fe156b2e5c586531c2eb8893248a102d`.
The fork includes the [proof-command fix](https://gitlab.inria.fr/fpottier/menhir/-/commit/6dedce5de5df8f139c42326f3bd95e7a1c878674)
and keeps `IsItemsMap` abstract in `Validator_complete.v`.
The generator, generated `HoldFastPureGrammar.v`, compiled Rocq library and
extracted `holdfast-checked-parser` executable remain in isolated native build
directories with `LICENSE.generator` and `LICENSE.support` staged alongside them.
Exports are limited to JSON receipts.

### Generated development tests

The [generated-test runner](tools/toolchain/generated_tests.py) pins Hypothesis
6.179.0 (MPL-2.0) and its dependency `sortedcontainers` 2.4.0 (Apache-2.0,
copyright 2014–2019 Grant Jenks). The Hypothesis source archive includes
`vendor/pretty.py` with Armin Ronacher's BSD notice, a public-domain leap-second
table, and the IANA root-zone table. The wheels contain a native extension
built from MPL-2.0 Rust source. The wheels lack separate notices for the
extension's Cargo dependencies. The bundled HypoFuzz frontend includes
MIT, ISC, BSD-3-Clause and combined CC-BY-4.0 and MIT notices. HoldFast
does not distribute the wheels or serve the frontend.
The runner installs the pinned versions in
an isolated environment and verifies installed versions, license digests and
the Hypothesis native extension digest. The repository retains HoldFast-authored
regression data. [Generated-test contract](docs/tooling/tooling-protocols.md#generated-development-tests)

The [syntax campaigns](docs/tooling/parser.md#generated-syntax-campaigns) use
the [Menhir generator above](#development-tools-contained-by-use) to generate
terminal names from HoldFast's grammar and interpret them as concrete syntax
trees. Retained fixtures contain HoldFast terminal sequences, HoldFast source and
expected observations. The runner uses the code backend and keeps Menhir
runtime libraries and generated error catalogs outside the fixtures.

## Independent editor clients

The optional [LSP 3.17 probe](docs/tooling/lsp-prototype.md#protocol-probe)
uses a separately supplied [lspdev 0.2.1 release](https://github.com/phillarmonic/lspdev/releases/tag/v0.2.1)
at revision `f0eef965c18d3e8aaf5aff44971d45bd84bcc7ac`. Its
[license](https://github.com/phillarmonic/lspdev/blob/f0eef965c18d3e8aaf5aff44971d45bd84bcc7ac/LICENSE)
is MIT, copyright 2026 Phillarmonic Software. The
[probe](tools/toolchain/lspdev.py) pins the Windows and Linux ARM64 and x64
executables from the release archives. HoldFast distributes no binary or
[Go dependencies](https://github.com/phillarmonic/lspdev/blob/f0eef965c18d3e8aaf5aff44971d45bd84bcc7ac/go.mod).

The [LSP client qualifier](tools/toolchain/lsp_clients.py) pins Neovim 0.13.0
(Apache-2.0 AND Vim) and Vim with `yegappan/lsp`. It checks exact archive,
executable, runtime and license identities for the selected platform. The
Neovim notice covers the bundled `netrw` runtime. The [Windows Vim 9.2.1600
archives](https://github.com/vim/vim-win32-installer/releases/tag/v9.2.1600)
use the Vim license and include [libsodium 1.0.22](https://github.com/jedisct1/libsodium/blob/1.0.22-RELEASE/LICENSE)
under the ISC license. Ubuntu 26.04 ARM64 uses the distribution's
`2:9.1.2141-1ubuntu4.9` packages and notices. The plugin revision is
`04fa7de0fe50183aea6c9b1f513a1b5c972622b0` (MIT, copyright 2020–2026
Yegappan Lakshmanan). The qualifier stages only the required files in temporary
directories. The repository distributes HoldFast's harness and fixtures.
[Neovim license](https://github.com/neovim/neovim/blob/v0.13.0/LICENSE.txt) ·
[Vim license](https://github.com/vim/vim/blob/v9.2.1600/LICENSE) ·
[Plugin license](https://github.com/yegappan/lsp/blob/04fa7de0fe50183aea6c9b1f513a1b5c972622b0/LICENSE)

The [Neovim advisories](https://github.com/neovim/neovim/security/advisories)
for 0.13.0 include remote UI and [MessagePack decoding](https://github.com/neovim/neovim/security/advisories/GHSA-88q7-hhwg-wjmg)
issues. The qualifiers run the headless editor with `-u NONE -i NONE`, which
skips user configuration and ShaDa state. They use local fixtures and pinned
clients without a remote UI or untrusted MessagePack input.

The pure local rename application qualifier also runs GNU Emacs 30.2 with its
built-in Eglot client, version 1.17.30, as an external batch editor. The
selected Ubuntu 26.04 ARM64 `emacs-nox`, `emacs-bin-common` and `emacs-common`
packages have version `1:30.2+1-2ubuntu1`. The installed package notice
identifies the upstream `emacs-30.2` tag and records GPL-3.0-or-later for
the editor. Eglot's source header names the Free Software Foundation and
GPL-3.0-or-later. The [rename qualifier](tools/toolchain/lsp_rename_clients.py)
checks exact SHA-256 identities for the editor executable, the explicitly
loaded Eglot bytecode, the shipped GNU GPL version 3 text and the distribution's
copyright file. Only the test harness and HoldFast source fixture are distributed
here. [Emacs 30.2 Eglot source and license](https://github.com/emacs-mirror/emacs/blob/emacs-30.2/lisp/progmodes/eglot.el)

The [BSP interoperability qualifier](tools/toolchain/bsp_client.py) runs the
same pinned Neovim editor with bsp.nvim revision
`42f77554d1242b71174da0216e1d29705da7b9d0` as an external build client.
Its root license is Apache-2.0 (SHA-256
`c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`).
The qualifier verifies the archive, stages the license and Lua modules in a
temporary directory and exercises the client's project loader and build requests.
The repository distributes the HoldFast harness. [Pinned client and license](https://github.com/616b2f/bsp.nvim/blob/42f77554d1242b71174da0216e1d29705da7b9d0/LICENSE)

The [DAP qualifier](tools/toolchain/dap_clients.py) runs the same pinned Neovim
with nvim-dap 0.10.0 (revision `b8abfc6baba5d9a561ca5d1a82aa790bc8175e6a`,
GNU GPL version 3 license text) and the same pinned Emacs with its bundled
JSONRPC library and Dape 0.28.0 (revision
`1d45904b40bfdbdbe0e29546a13d7859a478f710`, GPL-3.0-or-later).
It identifies the DAP specification and schema at revision
`33b31f1f5243fc56bb531af1846974c383fe6877` (documentation CC-BY-3.0-US,
code MIT). The qualifier checks the archives and the selected license files and
stages the external clients locally. The repository distributes the HoldFast
harness.
[nvim-dap license](https://github.com/mfussenegger/nvim-dap/blob/b8abfc6baba5d9a561ca5d1a82aa790bc8175e6a/LICENSE.txt) ·
[Dape license](https://github.com/svaante/dape/blob/1d45904b40bfdbdbe0e29546a13d7859a478f710/LICENSE) ·
[DAP license](https://github.com/microsoft/debug-adapter-protocol/blob/33b31f1f5243fc56bb531af1846974c383fe6877/License.txt)

## FreeHold Clight proof replay

The [packet replay](tools/README.md#packet-clight-additions) uses the
external FreeHold Q39 compiler and rebuilds its Clight proof dependencies
privately for evaluation. The selected compiler's `LICENSE` provides an
LGPL-2.1-or-later option for the used library, common, C frontend and
RISC-V units and identifies Flocq as LGPL-3.0-or-later. Its list of
dual-licensed files excludes `security/Split.v`. The compiler's INRIA
non-commercial terms apply to this evaluation. The
[representation replay](tools/README.md#packet-clight-representation)
also builds a private research copy from the selected OCaml sources,
including the typed driver, with a call to HoldFast's
[observer](tools/toolchain/PacketObserver.ml) before Clight printing.
The [compiler instance](tools/README.md#packet-compiler-instance)
privately instantiates the external function parameter and proves its
properties in the selected compiler's `common/Events.v` under the
LGPL-2.1-or-later option. The specialized source, objects, temporary
compiler and linked libraries stay in the private
build directory. HoldFast distributes no upstream compiler sources,
compiled libraries or runtime code.
[FreeHold compiler terms](https://github.com/symbiogenesis/FreeHold/blob/main/THIRD-PARTY.md#compcert-and-secomp)

## Optional Rocq diagnostics

These tools run in [scratch experiments](docs/tooling/rocq-experiments.md).
HoldFast distributes no upstream source, plugin, executable or generated
proof from these experiments. They supply no evidence for release claims.

- [qed-bisect 0.1.0](https://github.com/aizelin/qed-bisect/blob/1acb4a378740f36f0c97df223c861741929e30bb/LICENSE)
  is Apache-2.0, copyright 2026 The qed-bisect Authors
  ([NOTICE](https://github.com/aizelin/qed-bisect/blob/1acb4a378740f36f0c97df223c861741929e30bb/NOTICE)).
  The [timing recipe](docs/tooling/agent-proof-playbook.md#timing-a-proof)
  checks the script digest before use.
- [rocq-read-file 0.0.3](https://github.com/theorem-labs/rocq-read-file/blob/4549a0691ae4168e22d39142995400522c04ef54/LICENSE)
  is MIT, copyright 2026 Theorem.
- [rocq-mcp-evolve](https://github.com/LLM4Rocq/rocq-mcp-evolve/blob/e21543c32252b3026c69c862c5e49ad11b345df8/LICENSE)
  is Apache-2.0. Its local build uses `memprof-limits` 0.3.0 under
  LGPL-3.0 with a linking exception.
- [Sulfur 0.8](https://github.com/TheoWinterhalter/rocq-sulfur/blob/234fbc56a818bbef4ef5ffb4db63bfbffc56fd1c/LICENSE)
  is MIT, copyright 2026 The rocq-sulfur authors. It depends on
  [Equations 1.3.2+9.3](https://github.com/mattam82/Coq-Equations/blob/v1.3.2-9.3/LICENSE)
  under LGPL-2.1-only.

## References evaluated for reuse

[CoqEAL and Trocq](docs/assurance/verification-strategy.md#existing-tooling-and-implementation-owners)
and QCheck are unselected candidates. A concrete consumer must qualify the
selected release and dependency licenses before incorporation. The [Plinth/Plutus paper](docs/assurance/verification-strategy.md#compilation-and-executable-models)
is a compiler-architecture reference only. No software source is taken from its
artifact, and the paper's publication licence supplies no software grant.

Under the [acceleration licensing screening](docs/assurance/verification-strategy.md#where-time-might-be-saved),
candidates for future qualification include `rocq-skills` (Apache-2.0),
`bytecodealliance/wasmtime` VeriISLE and `regalloc2` (Apache-2.0
with LLVM Exception), `katamaran-project/katamaran` (BSD-2-Clause),
`iris/diaframe` (BSD-3-Clause), `logsem/cerisier` (BSD-3-Clause, subject to
`extra/` exclusions), and `mit-plv/bedrock2` and `mit-plv/kami` (MIT).
Each requires pinned-revision qualification and dependency review before
adoption. The [WSL trials](#q25fp-and-q25fe-local-wsl-development-tools)
record the builds and terms for local use of `rocq-mcp`, Carcara, cvc5 and Ethos.

Reciprocal or non-commercial upstreams—including
`smtcoq/smtcoq` (CeCILL-C), `mit-plv/koika` (LGPL-2.1),
`NUS-Program-Verification/AutoRocq` (GPL-3.0), and Chamois-CompCert
(CompCert non-commercial)—are excluded from incorporation and serve as clean-room
design references only.

## Ante comparison compiler

The [borrow comparison](docs/language/loan-analysis.md#nested-row-invalidation)
builds Ante as an external development tool at revision
`3916c257dd01e23a05564f925ea15b1f70a7435e`. Its root license is MIT, copyright
2022 Jake Fecher. The `aminicoro` submodule at
`97ba5a836085b221e4e49a1bd16ca82bd9b16a56` offers Unlicense or MIT terms.
HoldFast distributes its own replay harness and fixtures. The upstream
checkout, Cargo dependencies, compiler binary and C build outputs are local
development inputs and outputs. [Ante license](https://github.com/jfecher/ante/blob/3916c257dd01e23a05564f925ea15b1f70a7435e/LICENSE) ·
[Minicoro license](https://github.com/jfecher/minicoro/blob/97ba5a836085b221e4e49a1bd16ca82bd9b16a56/LICENSE)

<a id="q25fp-and-q25fe-local-wsl-development-tools"></a>

## Q25fp and Q25fe local WSL development tools

These tools are provisioned in WSL as local development inputs only; HoldFast
does not redistribute their binaries or source trees in this repository, and
host distribution packaging remains deferred under [Q25ff](PLAN.md#q25ff).

- **Q25fp interactive Rocq bridge (`LLM4Rocq/pyrocq` and `LLM4Rocq/rocq-mcp`):**
  `pyrocq` `0.1.0` (`d894975d1a1165e6f2301904ad8889d12cf84f02`, Apache-2.0;
  `pyrocq-server` SHA-256
  `db29af15946dfbb7cdcbae08d02506875a13646a80eb9b98ef0c77bd44f0f960` in opam
  switch `holdfast-rocq-mcp-9.3.0-ocaml-5.4.1`) and `rocq-mcp` `v0.4.0`
  (`dc92feed7eb1bcecf073040d11030f8d56d2b7bf`, Apache-2.0; `rocq-mcp` SHA-256
  `5b0e3cdc158c21050759816e80217da7581f88affda7cb61c49eae22ae2cce42`).
  LGPL-2.1-or-later `coq-lsp` (`0.2.5+9.1`) was declined and superseded
  because it requires `ocaml < 5.3` and `rocq-core < 9.2`.
  [pyrocq license](https://github.com/LLM4Rocq/pyrocq/blob/d894975d1a1165e6f2301904ad8889d12cf84f02/LICENSE) ·
  [rocq-mcp license](https://github.com/LLM4Rocq/rocq-mcp/blob/dc92feed7eb1bcecf073040d11030f8d56d2b7bf/LICENSE)
- **Q25fe GPL-free `cvc5` `1.4.2`:** BSD-3-Clause (`COPYING`), SHA-256
  `1808ca9bfefec9dd4a857452a3b020d433bb1907894fe00aa7999338a22ae01d`, built with
  `cln: no`, `glpk: no`, `cocoa: no`, `normaliz: no` (`ldd` confirms zero GPL
  shared libraries).
- **Q25fe `Ethos` `0.2.5` and `Cpc.eo`:** BSD-3-Clause (`COPYING`), `ethos`
  SHA-256 `982e9afd04686abdb3456797939b5a02e0b7b3728a63a9e9ae9a8980f8be9152` and
  `Cpc.eo` SHA-256
  `d13767eb873649c9f40482c99242c42081cf25308962f11c1981ce8e878770ad`.
- **Q25fe `Carcara` `1.1.0` and `cvc5-1.4.2-qf.rare` (trial only):**
  `ufmg-smite/carcara` (`819f30914665019898cbad7e09d3962053b6f97a`, Apache-2.0
  root license; `carcara` SHA-256
  `4f94a271b9235da2fdf840689ef82ec9f2f209600e81be8d6a4efead53fbe33b`, RARE file
  SHA-256 `7c04bea16ed68f756f400d6351b26e26b34538afe4443501a134f46ea946df73`).
  The default Cargo build links `rug`/`gmp-mpfr-sys` (`LGPL-3.0`), so `Carcara`
  is restricted to local trial evaluation and excluded from host distribution.
- **Q25fe `Z3` `5.3.3`:** MIT comparison oracle only, SHA-256
  `7b0f9d01672be3bcc973de8081d38df7156b019231f7681d3e1e7f5cfdbac29c`.
