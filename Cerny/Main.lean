/-
Copyright 2026 John Thompson.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Cerny.RegularClusters.FiniteGroups
public import Cerny.Historical.PGroup.Main
public import Cerny.Historical.Group.GroupDubucCH

@[expose] public section

/-!
# Main results

This file restates the main theorems of the library in one place. Each statement is proved by
the declaration named in its proof term.

Notation. `M : DFA α σ` is an automaton with finite state type `σ` and alphabet `α`; it has
`n = Fintype.card σ` states. `M.IsSynchronizing` says that some word maps all states to one
state, and `M.IsSynchronizingWord w` says that `w` is such a word (a reset word).

A regular cluster (`IsRegularCluster M Γ C G e φ ℓ`) is a set `C` of `m` states and a set `Γ`
of letters such that every letter of `Γ` maps `C` into itself and acts on `C` as the right
translation of a finite group `G` by `φ a`, through a bijection `e : C ≃ G`; the elements
`φ(Γ)` generate `G`; and every word of length `ℓ` over `Γ` maps every state into `C`.

The proofs of the first three results follow the paper *Regular clusters and the Černý bound:
a proof by returns, free slots and adjugates* (`Cerny/RegularClusters/Paper.lean`, one
declaration per numbered statement).

The last section restates two earlier results of the author with their original proofs, kept for
historical interest (`Cerny/Historical`). Both are subsumed by the regular-cluster theorem.
-/

namespace Cerny.Main

open Cerny.Multiscale.RegularCluster

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

/-! ### Regular clusters -/

/-- **Theorem 1.1 (relative extension).** Let `M` be a synchronizing automaton with `n` states
and `(C, Γ)` a regular cluster with tail length `ℓ` and `Γ` nonempty. For every nonempty proper
subset `S` of `C` there are a word `v` of length at most `n` and a word `τ` of length `ℓ` over
`Γ` such that more than `|S|` states of `C` are mapped into `S` by `v τ`. -/
theorem relative_extension {G : Type*} [Group G] [Fintype G] [DecidableEq G] {M : DFA α σ}
    {Γ : Finset α} {C : Finset σ} {e : C ≃ G} {φ : α → G} {ℓ : ℕ}
    (hR : IsRegularCluster M Γ C G e φ ℓ) (hΓ : Γ.Nonempty) (hM : M.IsSynchronizing)
    {S : Finset σ} (hS : S ⊆ C) (hS0 : S.Nonempty) (hS1 : S ≠ C) :
    ∃ v : List α, v.length ≤ Fintype.card σ ∧ ∃ τ : List α, (∀ a ∈ τ, a ∈ Γ) ∧
      τ.length = ℓ ∧ S.card < (C.filter fun q => M.evalFrom q (v ++ τ) ∈ S).card := by
  obtain ⟨v, hv, τ, ⟨hτΓ, hτl⟩, hlt⟩ := RegularClusters.theorem_1_1 hR hΓ hM hS hS0 hS1
  exact ⟨v, hv, τ, hτΓ, hτl, hlt⟩

/-- **Theorem 1.2 (reset bound).** Under the hypotheses of `relative_extension`, with `m = |C|`,
`M` has a reset word of length at most $(m-1)(n-1) + m\ell$. -/
theorem regular_cluster_reset_bound {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {e : C ≃ G} {φ : α → G} {ℓ : ℕ}
    (hR : IsRegularCluster M Γ C G e φ ℓ) (hΓ : Γ.Nonempty) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (C.card - 1) * (Fintype.card σ - 1) + C.card * ℓ :=
  (RegularClusters.theorem_1_2 hR hΓ hM).1

/-- **The Černý bound for regular clusters** (part of Theorem 1.2). Under the hypotheses of
`relative_extension`, with no condition on `ℓ`, `M` has a reset word of length at most
$(n-1)^2$. -/
theorem regular_cluster_cerny {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {e : C ≃ G} {φ : α → G} {ℓ : ℕ}
    (hR : IsRegularCluster M Γ C G e φ ℓ) (hΓ : Γ.Nonempty) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨-, -, -, w, hw, -, hwl⟩ := RegularClusters.theorem_1_2 hR hΓ hM
  exact ⟨w, hw, hwl⟩

/-! ### The case `C = Q`: every finite group is a Černý group -/

omit [DecidableEq α] in
/-- **Every finite group is a Černý group.** Let `M` be a synchronizing automaton whose states
are the elements of a finite group `G` of order `n`. Suppose that for each element `g` of a
generating set `D` of `G` some letter acts as the right translation $x \mapsto xg$. The other
letters are arbitrary. Then `M` has a reset word of length at most $(n-1)^2$. This is the case
`C = Q`, `ℓ = 0` of Theorem 1.2. -/
theorem finite_group_cerny {G : Type*} [Group G] [Fintype G] (M : DFA α G)
    (hM : M.IsSynchronizing) {D : Set G} (hD : Subgroup.closure D = ⊤)
    (hT : RegularClusters.HasTranslations M D) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 :=
  RegularClusters.finite_group_cerny M hM hD hT

/-! ### Historical results, subsumed by the regular-cluster theorem

These are two earlier results of the author, with their original proofs (`Cerny/Historical`).
They are not used above. Both are special cases of `finite_group_cerny`. -/

omit [DecidableEq α] in
/-- **Finite `p`-groups (historical).** Let `G` be a finite `p`-group of order `n` and `M` a
synchronizing automaton with state set `G` whose alphabet contains the right translations by a
generating set `D` of `G`, with arbitrary other letters. If the Černý bound holds for `M` when
`M` is circular (some letter is a cyclic permutation of all states; this is Dubuc's theorem,
which is not formalized here), then `M` has a reset word of length at most $(n-1)^2$. -/
theorem pgroup_cerny {G : Type*} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (M : DFA α G) {D : Set G} (hD : Subgroup.closure D = ⊤)
    (hT : Cerny.PGroup.HasTranslations M D) (hM : M.IsSynchronizing)
    (hcirc : M.IsCircular →
      ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 :=
  Cerny.PGroup.pgroup_cerny hG M hD hT hM hcirc

/-- **Every finite group is a Černý group (historical proof).** The statement of
`finite_group_cerny`, by the earlier proof through the Cayley–Hamilton theorem for the pencil
$A + tB$. -/
theorem finite_group_cerny_historical {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (M : DFA α G) (hM : M.IsSynchronizing) {D : Set G} (hD : Subgroup.closure D = ⊤)
    (hT : Cerny.PGroup.HasTranslations M D) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 :=
  Cerny.Multiscale.GroupDubucCH.cerny_of_translations_CH M hM hD hT

/-- The same statement, by the first historical proof, through a filtered Cayley–Hamilton
argument. -/
example {G : Type*} [Group G] [Fintype G] [DecidableEq G] (M : DFA α G)
    (hM : M.IsSynchronizing) {D : Set G} (hD : Subgroup.closure D = ⊤)
    (hT : Cerny.PGroup.HasTranslations M D) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 :=
  Cerny.Multiscale.GroupDubuc.cerny_of_translations M hM hD hT

end Cerny.Main

/-! ### Axioms

Each command below prints the axioms that the theorem depends on. The expected output is
`[propext, Classical.choice, Quot.sound]` in every case: no `sorryAx` and no other axiom. -/

#print axioms Cerny.Main.relative_extension
#print axioms Cerny.Main.regular_cluster_reset_bound
#print axioms Cerny.Main.regular_cluster_cerny
#print axioms Cerny.Main.finite_group_cerny
#print axioms Cerny.Main.pgroup_cerny
#print axioms Cerny.Main.finite_group_cerny_historical
#print axioms Cerny.Multiscale.GroupDubuc.cerny_of_translations
