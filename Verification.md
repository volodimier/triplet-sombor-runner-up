# Verification record

The local run of 20 December 2026 covers the Lean sources and configuration at [`00a22f58`](https://github.com/volodimier/triplet-sombor-runner-up/commit/00a22f5873054b2fdc07747f154e065d5327c343). All 74 Lean source files and four build or comparison configuration files in the check directory matched the Git revision byte for byte. The [thirteen statements](Challenge.lean) cover the full [runner-up classification](paper/Classification.md), the two sharp gap constants, their optimality and the equality cases.

## Lean and kernel replay

[Local check log](verification/Lean.txt) · [Axiom queries](Audit.lean) · [Replay program](Replay.lean) · [Reproduction script](verify.py)

The project was built from its Lean sources with cached dependencies at the pinned revisions. Lean 4.37.0 and Mathlib v4.37.0 were used. The script audits 181 named results in 71 proof modules, including supplementary work. It permits only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay rechecks 1,066 project declarations including generated and private declarations in an environment built from the external dependencies. It rejects an import of the specification by the proofs. This replay uses Lean's own kernel.

The thirteen intentional warnings in the separate `Challenge` build correspond to its thirteen unproved specifications. The [solution](Solution.lean) imports the actual proof modules. All theorem proofs are checked with warnings treated as errors.

## Comparator

### Standard sandbox review

On 20 December 2026, Anthropic’s Claude independently reviewed [`83f9f242`](https://github.com/volodimier/triplet-sombor-runner-up/commit/83f9f242242d61904cf9b2056510404e89058819) and ran Comparator in its standard sandbox. The JSON report records `sandboxed: true` and an overall verdict of `accepted`. All thirteen statements matched, the axiom check passed and all six kernels accepted the proofs. This includes the three additional statements for the exceptional tie, the triangle-free case and the multipartite case.

To reproduce that check on a supported host, use a fresh checkout of the [reviewed revision](https://github.com/volodimier/triplet-sombor-runner-up/tree/83f9f242242d61904cf9b2056510404e89058819) and run

```sh
lake comparator --config comparator.json --paranoid --json
```

The [configuration](https://github.com/volodimier/triplet-sombor-runner-up/blob/83f9f242242d61904cf9b2056510404e89058819/comparator.json) and all Lean sources match the local run below byte for byte. The two runs used different sandbox settings. Palomar conducts its own checks on the submitted commit.

### Local run with an outer sandbox

[Local JSON report](verification/Comparator.json) · [Default sandbox failure](verification/Default-sandbox.json) · [Configuration](comparator.json)

On the local host, the first attempt with Comparator's built-in sandbox resolved the dependencies, then stopped before compiling the specification. The host denied the network namespace's request for a NETLINK_ROUTE socket. The [failure report](verification/Default-sandbox.json) records that no theorem was checked in this attempt.

For the accepted run, the project sources and all nine pinned dependency checkouts were copied to a fresh build directory. The local driver placed Comparator in an outer bubblewrap sandbox with a read-only source tree, writable `.lake`, isolated temporary directories and a seccomp filter denying socket creation. The inner sandbox was disabled inside this wrapper, which is why the report shows `sandboxed: false`. Use the default Comparator sandbox on a supported host. The local fallback does not reproduce Palomar's hosted environment or editorial review.

All thirteen exported solution statements matched their specifications. The axiom check and all six kernel checks succeeded.

| Kernel or checker | Result |
| --- | --- |
| Lean default | Accepted |
| Lean paranoid | Accepted |
| lean4lean | Accepted |
| NanoDa | Accepted |
| con-ron | Accepted |
| con-leche | Accepted |

### Earlier ten-statement check

On 20 December 2026, a separate review by Claude reported that all six checkers accepted the [earlier ten statements](https://github.com/volodimier/triplet-sombor-runner-up/tree/49f12d9aeae7fd8faae25dda61cc16fc6d793458) in a fresh checkout with Comparator's standard sandbox (`sandboxed: true`). That run predates the three new classification statements.

## Source and finite checks

The [source check](verification/Source-check.txt) used the [Palomar submission tools](https://github.com/PalomarRegistry/PalomarSubmission/tree/376657d4d8127a301358b3f10bbcf535307ef954) at revision `376657d4d8127a301358b3f10bbcf535307ef954`. The specification imports only Mathlib. The check compared all 1,681 non-toolchain files in its transitive import closure with the pinned Git blobs. The metadata and target list were also checked locally.

- [C++ enumeration](checks/verify.cpp) visits all 2,131,016 labelled simple graphs on three through seven vertices in Gray-code order. It counts every labelling of the winner and runner-up, including the tie.
- [Degree search](checks/search.py) tests all 135 order and clique-limit pairs through 17 vertices using degree domination and moment bounds to discard impossible competitors.
- [Two-move comparison](checks/moves.py) checks 1,785 combinations with both sizes repeated. The smaller size wins 1,706 times, the larger 79.

All three tests compare scores with integer bounds on square roots. Neither theorem uses these enumerations. In the log, machine-specific Python and temporary executable paths are abbreviated.
