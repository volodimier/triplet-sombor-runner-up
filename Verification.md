# Verification record

Local run on 20 December 2026. The [ten statements](Challenge.lean) cover both sharp gap constants, their optimality, the equality case and second place at $n=3$ or $r=n$. The full runner-up classification in the [research draft](paper/Runner-up.pdf) remains outside that list.

## Lean and kernel replay

[Local check log](verification/Lean.txt) · [Axiom queries](Audit.lean) · [Replay program](Replay.lean) · [Reproduction script](verify.py)

The project was built from its Lean sources with cached dependencies at the pinned revisions. Lean 4.37.0 and Mathlib v4.37.0 were used. The script audits 105 named results in 37 proof modules, including supplementary work. It permits only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay rechecks 509 project declarations including generated and private declarations in an environment built from the external dependencies. It rejects an import of the specification by the proofs. This replay uses Lean's own kernel.

The ten intentional warnings in the separate `Challenge` build correspond to its ten unproved specifications. The [solution](Solution.lean) imports the actual proof modules. All theorem proofs are checked with warnings treated as errors.

## Comparator

[Accepted JSON report](verification/Comparator.json) · [Default sandbox failure](verification/Default-sandbox.json) · [Configuration](comparator.json)

The regular `lake comparator --config comparator.json --paranoid --json` invocation stopped during dependency resolution. Bubblewrap could not create `/root` on this host's read-only filesystem. That attempt checked no theorem.

For the accepted run, the project sources and all nine pinned dependency checkouts were copied to a fresh build directory. The local driver placed Comparator in an outer bubblewrap sandbox with a read-only source tree, writable `.lake`, isolated temporary directories and a seccomp filter denying socket creation. The inner sandbox was disabled inside this wrapper, which is why the report shows `sandboxed: false`. Use the default Comparator sandbox on a supported host. The local fallback does not reproduce Palomar's hosted environment or editorial review.

All ten exported solution statements matched their specifications. The axiom check and all six kernel checks succeeded.

| Kernel or checker | Result |
| --- | --- |
| Lean default | Accepted |
| Lean paranoid | Accepted |
| lean4lean | Accepted |
| NanoDa | Accepted |
| con-ron | Accepted |
| con-leche | Accepted |

## Source and finite checks

The [source check](verification/Source-check.txt) used the [Palomar submission tools](https://github.com/PalomarRegistry/PalomarSubmission/tree/376657d4d8127a301358b3f10bbcf535307ef954) at revision `376657d4d8127a301358b3f10bbcf535307ef954`. The specification imports only Mathlib. The check compared all 1,681 non-toolchain files in its transitive import closure with the pinned Git blobs. The metadata and target list were also checked locally.

- [C++ enumeration](checks/verify.cpp) visits all 2,131,016 labelled simple graphs on three through seven vertices in Gray-code order. It counts every labelling of the winner and runner-up, including the tie.
- [Degree search](checks/search.py) tests all 135 order and clique-limit pairs through 17 vertices using degree domination and moment bounds to discard impossible competitors.
- [Two-move comparison](checks/moves.py) checks 1,785 combinations with both sizes repeated. The smaller size wins 1,706 times, the larger 79.

All three tests compare scores with integer bounds on square roots. The proof of the sharp constants does not use any of the enumerations. In the log, machine-specific Python and temporary executable paths are abbreviated.
