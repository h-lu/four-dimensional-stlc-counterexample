# Verification of Theorems 1.1 and 1.2

**Local checks passed on 2027-01-01 UTC.** The two claims were checked together. No GitHub workflow was dispatched, and there has been no Palomar submission, official mechanical report, rendering decision, review or registration for this candidate. The [semantic comparison](SEMANTIC.md) identifies the statements and proofs. The [local results](verification/RESULTS.json) record the hashes and scope of the checks.

## Reproduce the checks

Use the directory containing this file as the project root. Start in a clean checkout with Elan, Git, GNU coreutils, Bash, Python 3.11 or later, and a Linux host that permits Bubblewrap to create user namespaces. Obtain the dependencies from the committed manifest and the corresponding Mathlib cache.

```sh
sha256sum --check SHA256SUMS
lake exe cache get
./check.sh
lake comparator --config comparator.json
```

For a direct check of all 46 published input files, replace the third command with `./check.sh --upstream /path/to/original-checkout`. The original checkout should be at [6953e66695d086ca32c725e39c96f580ec72e622](https://github.com/h-lu/four-dimensional-stlc-counterexample/tree/6953e66695d086ca32c725e39c96f580ec72e622). The other checks work without that checkout. `check.sh` uses one Lean worker by default and raises the stack limit to 64 MiB for the fresh replay. The proof libraries are built with `warningAsError`. The only expected warnings are the two statement placeholders in `Challenge.lean`, at the declarations on lines 109 and 122.

For the independent export and kernel checks, use a local Git clone of [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) containing the exact commit below, its Python requirements, `tar` and the pinned con-ron executable. Supply a new directory outside the project for the output. The following command was tested with these three arguments.

```sh
./verification/replay.sh /path/to/PalomarSubmission /path/to/con-ron /new/output/directory
```

The script takes the verifier helpers from a Git archive of the required commit, checks the project inputs and local dependency pins, and checks the con-ron executable against the pipeline manifest before use. It writes the two exports, protected configuration, root list, NanoDa input, digests and checker logs to the output directory. The per-run Challenge alias and absolute paths in the NanoDa configuration can vary. Preserve the outputs of each run together.

## Pinned inputs

| Item | Identity |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0`, Git `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` from that toolchain |
| Mathlib | [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), matching Lean 4.36.0 |
| Other dependencies | All eight inherited revisions match that Mathlib commit's manifest. [lake-manifest.json](lake-manifest.json) pins all nine packages by full Git revision. |
| PalomarSubmission | [e6254aed82dfc3bace3b4a7109c2c29a1cca56e8](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8), `full`, `palomar-standard-v1` |
| Independent checker | The [checker manifest](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/checker-revisions.json) selects con-ron from [Lean v4.37.0-rc2](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc2) for Lean 4.36.0 |
| NanoDa | `nanoda_bin` from the project toolchain, with four threads and the pinned workflow's replay settings |

For a fresh con-ron installation, verify the SHA-256 of `lean-4.37.0-rc2-linux.tar.zst` against `21f6c1950765a2fcfd34d9925904fe0032f85ca0601df147037b38b3fe0a1ce6`. Extract `bin/con-ron` and verify its digest `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`. The local run reused a cached binary with this digest. Use the 4.36.0 toolchain for the Lean build and the other checks.

## Source and statement audit

- [UPSTREAM.sha256](verification/UPSTREAM.sha256) reproduces the frozen 46-file public input list. [sources.sha256](verification/sources.sha256) covers all 29 Lean files, the toolchain, Lake configuration, manifest and Comparator input. [SHA256SUMS](SHA256SUMS) covers the entire candidate except the checksum file itself.
- [alignment.py](verification/alignment.py) reverses the module and visibility changes and checks all 25 original proof, statement and audit modules against the frozen file hashes. It compares the Challenge definitions with `Paper.lean`, the two expanded theorem types with `statement11` and `statement12`, the direct applications in `Solution` and the exact Comparator configuration.
- The sole tactic edit removes a trailing `<;> try rfl` in [Lip.shift](STLC/Join.lean#L46-L54). Lean 4.36 identified it as unused. Exports of `STLC.Lip.shift` with and without that suffix on 4.36 had 508,809 records each. The only eight differing records were generated `_hyg` name indices. No statement, premise or proof step needed to close a goal changed.
- The two external audit programs were adapted for module visibility. [Check.lean](verification/Check.lean) imports only `Solution`, checks the original and packaged proofs at the published types and prints the axiom reports. [Inspect.lean](verification/Inspect.lean) loads the full proof environment at trust level zero, including private proof data. It checks declaration kinds, the actual proof links and the transitive dependencies. Neither program contributes to the proof.
- The official source scanner and `lean --deps-json` passed for all 29 files, totaling 3,290 physical lines. The largest file has 197 lines. Challenge has 127 lines and 5,813 bytes. Its five direct imports are Mathlib modules. Lake resolved Challenge and Solution to the intended source files with no dependency shadowing.
- The pinned Git verification helper checked Mathlib's official history and exact manifest closure in a separate clone. The isolated Challenge had 4,514 reachable imported modules, comprising 1,721 Lean and Lake modules, 2,504 Mathlib modules and 289 modules from Mathlib's dependencies. The pinned source audit found no untrusted source.
- The pinned Licensee detector identified the single root [LICENSE](LICENSE) as `Apache-2.0`. [formalization.yaml](formalization.yaml) passed the Palomar metadata checks and the [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json). The provenance is `source-based` and `substantive-development`. The complete proof development is included locally.

## Local results

The clean build began without project build products or Lake configuration state. It used separate, revision-checked copies of cached dependencies. `lake build Solution` succeeded first. `lake build` then built the independent Challenge. A second build produced identical public, private and server `.olean` files and `.ir` files for all 27 library modules.

| Check | Observation |
| --- | --- |
| `./check.sh --upstream …` | Exit 0, including both builds, the checks below and a fresh kernel replay |
| Axiom reports | All 16 contained exactly `propext`, `Classical.choice` and `Quot.sound` |
| Proof links | `Paper.theorem_1_1 → Paper.check11 → STLC.theorem_1_1` and `Paper.theorem_1_2 → Paper.check12 → STLC.theorem_1_2` |
| Full Solution dependency audit | 26 project modules, 540 distinct declarations, 415 theorem entries, 47,754 transitive declarations visited. No Challenge import, unsafe or partial dependency, or additional axiom |
| Lean replay | All 25 modules with declarations passed in separate processes. `STLC.lean` only re-exports imports. `lake env leanchecker --fresh -v Solution` also passed |
| Project Comparator | `lake comparator --config comparator.json` accepted both theorems together using the default Lean kernel |
| Isolated Comparator | The protected configuration and both precomputed exports were accepted with the normal Bubblewrap sandbox |
| con-ron | `--jobs=2 --verified` accepted 46,392 declarations on the same Solution export |
| NanoDa | Advisory replay of that export exited 0. Both independent checkers also accepted a small valid control and rejected its deliberately ill-typed copy |

An initial single-process `leanchecker -v STLC Paper Audit Solution` invocation exited 139, including a retry with a larger stack. The reproducible script checks each module in a separate process and also runs `--fresh` on the whole Solution. Both paths passed. An early comparator smoke test inside a restricted outer sandbox lacked namespace permissions. The successful tests used a host permitting Bubblewrap, with the normal Comparator isolation enabled throughout.

## Export evidence

The local check compiled an isolated copy of Challenge with only the toolchain and dependency libraries available. The pinned helpers generated the protected alias, protected configuration, ordered search path and 35 export roots. Those roots include the two public theorem names, the three standard axioms, four quotient declarations and the 26 primitive targets selected for this toolchain. The Solution build never imports Challenge. The Comparator consumed the two read-only exports from an empty working directory. con-ron and NanoDa then consumed that same Solution export. Digests were checked after every stage.

| Export | Bytes | SHA-256 |
| --- | ---: | --- |
| Challenge | 156,193,581 | `1a126a4e815dc46bf854b0badd68ae902a19b0bf37358ca8fb0de2737f427939` |
| Solution | 330,940,834 | `07670394f707d31ae21a968feff72841da69a6187b3109727109dceea31caafe` |

The two local runs used different generated Challenge aliases and produced byte-identical exports. A separate pass over all export records found both statement roots in Challenge. Only Challenge contained `sorryAx` for its deliberate placeholders. Solution contained all six theorem entries in the two proof chains and exactly the three permitted axiom entries. Reading back the archived files also confirmed that the exported proofs of the two Solution targets are the constants `Paper.check11` and `Paper.check12`, respectively. The local verification scripts do not generate or override the registry's report.

## Local rendering check

In a separate workspace the pinned [rendering script](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/scripts/render_challenge.py) prepared the renderer manifest for [Verso 6674cf83c82a2c260bf5827d44e58f26568f7cbe](https://github.com/PalomarRegistry/verso/tree/6674cf83c82a2c260bf5827d44e58f26568f7cbe). The nine submitted dependencies retained their revisions. The render-only packages stayed outside this project. The Challenge, Solution and Comparator files were byte-identical to the inputs above.

`lake build Challenge:literate`, the pinned core-notation audit, `lake exe verso-html` and the unmodified sanitizer all succeeded locally. The metadata and sanitized page retained both theorems in Comparator order. The largest file was `Challenge/index.html` at 151,800 bytes, below the 8 MiB limit. The core signatures exposed the universal jet clause and both right-hand limits. The rendered files were checked locally without requesting a registry render.

## Outstanding official checks

The [manual caller](.github/workflows/palomar-preflight.yml) pins both the workflow reference and `pipeline_commit`. The repository and commit come from the dispatched GitHub ref. The operator selects the truthful relationship to the proof development at dispatch. Both allowed choices were checked locally against the pinned input contract. No identity was asserted to a service.

The caller expects this directory as the **entire repository root**, with root-relative `comparator.json` and `formalization.yaml`. The older public checkout contains unported Lean files that a recursive source scan would include. Keep it separate.

The local host used Bubblewrap 0.11.1 and cached dependency data. The [standard profile](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/verification-profile.json) provisions Bubblewrap 0.12.0 and applies its own runner, resource, source retrieval and sandbox checks. The [pinned toolchain policy](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/toolchains.json) accepts Lean 4.36.0. It has a [pinned Verso entry](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/verso-toolchains.json) outside the window guaranteed to receive new rendering fixes.

The coordinator still needs to verify the intended public repository and exact commit and arrange the complete reusable workflow when authorized. Consult the [official preflight instructions](https://submit.palomar-registry.org/llms.txt), [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) and [specification](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/docs/specification.md). A successful preflight leaves registration and review to Palomar.
