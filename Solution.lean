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

public import Cerny.Main

@[expose] public section

/-!
# Regular clusters and the Černý bound: proofs

This file proves the statements of `Challenge.lean` from the `Cerny` library. It repeats the
definitions of `Challenge.lean` word for word; Comparator checks that they are identical to the
Challenge's. Each definition agrees with the library definition of the same name by unfolding:

* `IsSynchronizingWord` and `IsSynchronizing` with `DFA.IsSynchronizingWord` and
  `DFA.IsSynchronizing` (`Cerny/DFA.lean`);
* `IsRegularCluster` with `Cerny.Multiscale.RegularCluster.IsRegularCluster`
  (`Cerny/RegularClusters/Support/Cluster.lean`), field by field;
* `HasTranslations` with `Cerny.RegularClusters.HasTranslations`
  (`Cerny/RegularClusters/FiniteGroups.lean`).

The proofs use `Cerny/Main.lean`, which restates Theorems 1.1 and 1.2 of
`Cerny/RegularClusters/Paper.lean` and their case `C = Q`. The library theorems assume decidable
equality on the letters, the states and the group. The Challenge statements do not; the proofs
below supply it classically.
-/

namespace RegularClusterCerny

variable {α σ : Type*}

/-- A word `w` is a *reset word* (a synchronizing word) for the automaton `M` if reading `w`
from any state leads to one and the same state `p`. -/
def IsSynchronizingWord (M : DFA α σ) (w : List α) : Prop :=
  ∃ p : σ, ∀ q : σ, M.evalFrom q w = p

/-- The automaton `M` is *synchronizing* if it has a reset word. -/
def IsSynchronizing (M : DFA α σ) : Prop :=
  ∃ w : List α, IsSynchronizingWord M w

/-- `(C, Γ)` is a *regular cluster* of `M` with group `G`, bijection `e : C ≃ G`, labelling
`φ : α → G` and tail length `ℓ`:

* `stable`: every letter of `Γ` maps every state of `C` into `C`;
* `transl`: for `a ∈ Γ` and `q ∈ C`, $e(q \cdot a) = e(q)\,\varphi(a)$, so `a` acts on `C` as
  the right translation of `G` by `φ a`;
* `gen`: the set $\varphi(\Gamma)$ generates `G`;
* `tail`: every word of length `ℓ` with all letters in `Γ` maps every state into `C`. -/
structure IsRegularCluster (M : DFA α σ) (Γ : Finset α) (C : Finset σ) (G : Type*) [Group G]
    (e : C ≃ G) (φ : α → G) (ℓ : ℕ) : Prop where
  stable : ∀ a ∈ Γ, ∀ q ∈ C, M.step q a ∈ C
  transl : ∀ a (ha : a ∈ Γ) q (hq : q ∈ C), e ⟨M.step q a, stable a ha q hq⟩ = e ⟨q, hq⟩ * φ a
  gen : Subgroup.closure (φ '' (Γ : Set α)) = ⊤
  tail : ∀ u : List α, (∀ a ∈ u, a ∈ Γ) → u.length = ℓ → ∀ q, M.evalFrom q u ∈ C

/-- The alphabet of the automaton `M` on the group `G` contains, for each `g ∈ D`, a letter
that acts as the right translation $x \mapsto xg$. -/
def HasTranslations {G : Type*} [Group G] (M : DFA α G) (D : Set G) : Prop :=
  ∀ g ∈ D, ∃ c : α, ∀ x, M.step x c = x * g

theorem relative_extension [Fintype σ] [DecidableEq σ] {G : Type*} [Group G] [Fintype G]
    {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {e : C ≃ G} {φ : α → G} {ℓ : ℕ}
    (hR : IsRegularCluster M Γ C G e φ ℓ) (hΓ : Γ.Nonempty) (hM : IsSynchronizing M)
    {S : Finset σ} (hS : S ⊆ C) (hS0 : S.Nonempty) (hS1 : S ≠ C) :
    ∃ v : List α, v.length ≤ Fintype.card σ ∧ ∃ τ : List α, (∀ a ∈ τ, a ∈ Γ) ∧
      τ.length = ℓ ∧ S.card < (C.filter fun q => M.evalFrom q (v ++ τ) ∈ S).card := by
  classical
  exact Cerny.Main.relative_extension ⟨hR.stable, hR.transl, hR.gen, hR.tail⟩ hΓ hM hS hS0 hS1

theorem regular_cluster_reset_bound [Fintype σ] {G : Type*} [Group G] [Fintype G]
    {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {e : C ≃ G} {φ : α → G} {ℓ : ℕ}
    (hR : IsRegularCluster M Γ C G e φ ℓ) (hΓ : Γ.Nonempty) (hM : IsSynchronizing M) :
    ∃ w : List α, IsSynchronizingWord M w ∧
      w.length ≤ (C.card - 1) * (Fintype.card σ - 1) + C.card * ℓ := by
  classical
  exact Cerny.Main.regular_cluster_reset_bound ⟨hR.stable, hR.transl, hR.gen, hR.tail⟩ hΓ hM

theorem regular_cluster_cerny [Fintype σ] {G : Type*} [Group G] [Fintype G]
    {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {e : C ≃ G} {φ : α → G} {ℓ : ℕ}
    (hR : IsRegularCluster M Γ C G e φ ℓ) (hΓ : Γ.Nonempty) (hM : IsSynchronizing M) :
    ∃ w : List α, IsSynchronizingWord M w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  classical
  exact Cerny.Main.regular_cluster_cerny ⟨hR.stable, hR.transl, hR.gen, hR.tail⟩ hΓ hM

theorem finite_group_cerny {G : Type*} [Group G] [Fintype G] (M : DFA α G)
    (hM : IsSynchronizing M) {Γ : Set G} (hΓ : Subgroup.closure Γ = ⊤)
    (hT : HasTranslations M Γ) :
    ∃ w : List α, IsSynchronizingWord M w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 := by
  classical
  exact Cerny.Main.finite_group_cerny M hM hΓ hT

end RegularClusterCerny
