# Regular clusters and the Černý bound, in Lean 4

This repository contains a Lean 4 proof, with Mathlib, of a reset bound for synchronizing
automata that contain a regular cluster, and the paper it formalizes. A special case is that
every finite group is a Černý group.

Author: John Thompson. The theorem, its first proof and its first full Lean formalization are the
author's; the first proof was written up with AI assistance (ChatGPT and Claude). Benjamin
Steinberg, who posed the question of regular clusters, rewrote that paper and simplified the
proof. The main paper is his rewrite, published under the author's name at his request. The Lean
formalization in this repository is the author's re-formalization of the simplified proof.

These results cover a special class of automata. They do not prove the Černý conjecture.

## What is proved

An automaton `M : DFA α σ` has `n` states. A reset word maps all states to one state. The
automaton is synchronizing if it has a reset word.

Let `C` be a set of `m` states and `Γ` a nonempty set of letters. `(C, Γ)` is a regular cluster
with group `G` and tail length `ℓ` if:

1. every letter of `Γ` maps `C` into `C` and acts on `C` as a right translation of `G`, through a
   bijection `C ≃ G`;
2. the elements of `G` given by the letters of `Γ` generate `G`;
3. every word of length `ℓ` over `Γ` maps every state into `C`.

All theorems are restated in [`Cerny/Main.lean`](Cerny/Main.lean).

| Statement | Lean name |
| --- | --- |
| Theorem 1.1. For every nonempty proper subset `S` of `C` there are a word `v` of length at most `n` and a word `τ` of length `ℓ` over `Γ` such that more than `|S|` states of `C` are mapped into `S` by `vτ`. | `Cerny.Main.relative_extension` |
| Theorem 1.2. A synchronizing automaton with a regular cluster has a reset word of length at most (m − 1)(n − 1) + mℓ. | `Cerny.Main.regular_cluster_reset_bound` |
| The same automaton has a reset word of length at most (n − 1)². | `Cerny.Main.regular_cluster_cerny` |
| The case C = Q, ℓ = 0. Let the states be the elements of a finite group `G` of order `n`, and suppose that for each element `g` of a generating set of `G` some letter acts as `x ↦ xg`. The other letters are arbitrary. A synchronizing automaton of this kind has a reset word of length at most (n − 1)². | `Cerny.Main.finite_group_cerny` |

The proofs are in [`Cerny/RegularClusters/Paper.lean`](Cerny/RegularClusters/Paper.lean), with
one declaration for each numbered statement of the main paper.

### Historical results

Two earlier results of the author are kept with their original proofs in `Cerny/Historical/`.
Both are subsumed by the theorems above. They are restated in a separate section of
`Cerny/Main.lean` and are not compared by Palomar.

| Statement | Lean name |
| --- | --- |
| Finite `p`-groups are Černý groups. The circular case (Dubuc's theorem) is a hypothesis; it is not formalized here. | `Cerny.Main.pgroup_cerny` |
| Every finite group is a Černý group, by a Cayley–Hamilton argument for the pencil A + tB. | `Cerny.Main.finite_group_cerny_historical` |

## Papers

- [`paper/regular_clusters_v2.pdf`](paper/regular_clusters_v2.pdf): *Regular clusters and the
  Černý bound: a proof by returns, free slots and adjugates*. The main paper. The Lean
  formalization found small corrections, which are listed in a comment at the top of the
  source.
- Historical papers. Their results are subsumed by the main paper and verified in Lean: the
  first regular-cluster paper through the main proof, the other two in `Cerny/Historical/`.
  - [`paper/regular_clusters.pdf`](paper/regular_clusters.pdf): the first version of the main
    result;
  - [`paper/finite_groups.pdf`](paper/finite_groups.pdf): *Every finite group is a Černý group*;
  - [`paper/pgroup_cerny.pdf`](paper/pgroup_cerny.pdf): finite `p`-groups. Its explicit bound
    1 + (n − 2)(2n/p + p − 2) is sharper than (n − 1)² for odd `p` and does not follow from the
    main paper.

The proofs in all papers are AI-written. No human referee has reviewed them. Whether the Lean
statements match the papers was checked by reading, not by machine.

## Build and check

You need [elan](https://github.com/leanprover/elan). The toolchain is fixed by `lean-toolchain`
(`leanprover/lean4:v4.36.0`). Mathlib is pinned to the `v4.36.0` tag, commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```bash
lake exe cache get
lake --wfail build Cerny Solution
lake build Challenge          # contains deliberate sorry placeholders
```

The build of `Cerny/Main.lean` runs `#print axioms` on each theorem. Each one prints:

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

The repository contains no `axiom` declarations and no `native_decide`. Apart from the
placeholders in `Challenge.lean`, it contains no `sorry`.

## Layout

| Path | Contents |
| --- | --- |
| `Cerny/Main.lean` | Restatements of all theorems and the axiom checks |
| `Cerny/RegularClusters/` | The proof of the main paper (`Paper`, `Algebra`, `Flag`, `Paths`, `Cayley`, `Positivity`) and the case C = Q (`FiniteGroups`) |
| `Cerny/RegularClusters/Support/` | Supporting results. Some files hold more than the proof needs, including Zhu's one-cluster theorem; they are kept whole. |
| `Cerny/Historical/` | The historical results and their proofs |
| `Cerny/Core.lean`, `Cerny/DFA.lean`, `Cerny/DFA/` | Synchronizing words, transition matrices, the pairing used by the extension method |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | The Palomar comparison (see below) |
| `formalization.yaml` | Metadata in the formalization.yaml v0.4 format |
| `scripts/` | Local checks, from the Palomar template |
| `paper/` | The papers, and `paper/hexagon/` with the TeX source of the main paper |

## Palomar

The repository follows the submission format of the
[Palomar registry](https://palomar-registry.org/). It has not been submitted.

[`Challenge.lean`](Challenge.lean) imports only Mathlib and states the four theorems of the first
table in the namespace `RegularClusterCerny`. [`Solution.lean`](Solution.lean) proves them from
the library. [`comparator.json`](comparator.json) names them and permits only the axioms
`propext`, `Quot.sound` and `Classical.choice`.

Differences from the paper:

* A regular cluster is given by a bijection `e : C ≃ G` and a labelling `φ : α → G` of the
  letters, rather than by an abstract regular action. Values of `φ` outside `Γ` do not matter.
  The group `G` is finite.
* `Γ` must be nonempty. With `Γ` empty and `ℓ > 0`, the tail condition is vacuous.
* In `finite_group_cerny`, the generating set is any subset of `G`, with one translation letter
  for each element. The other letters are arbitrary.

Run the checks locally:

```bash
python3 scripts/check-lean-sources.py   # module headers and the 10,000-line cap
ruby scripts/validate-formalization.rb  # formalization.yaml
./scripts/verify-comparator.sh          # Linux only: needs bwrap
```

## Sources

- `Cerny/DFA.lean` derives from
  [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  (Apache-2.0). Some supporting files contain code ported from other Apache-2.0 Lean
  developments. See [`NOTICE`](NOTICE).
- The scripts in `scripts/`, `Gemfile`, `Gemfile.lock` and the CI workflow derive from
  [PalomarRegistry/PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
  (Apache-2.0).
- The only external dependency is [Mathlib](https://github.com/leanprover-community/mathlib4).

## Licence

Apache License 2.0. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
