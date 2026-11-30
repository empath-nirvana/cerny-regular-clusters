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

public import Cerny.RegularClusters.Paper

@[expose] public section

/-!
# The case `C = Q`: every finite group is a Černý group

Let the states of an automaton be the elements of a finite group `G` of order `n`. Suppose that
for each element `g` of a generating set of `G` some letter acts as the right translation
$x \mapsto xg$, and let the other letters be arbitrary. Then a synchronizing automaton of this
kind has a reset word of length at most $(n-1)^2$.

This is the case `C = Q`, `ℓ = 0` of Theorem 1.2 (`theorem_1_2`). The translation letters form
the set `Γ`, and each of them is labelled by its group element.

## Main results

* `finite_group_cerny`: every finite group is a Černý group.
-/

namespace Cerny.RegularClusters

open Cerny.Multiscale.RegularCluster

variable {α G : Type*} [Group G] [Fintype G]

/-- The alphabet of the automaton `M` on the group `G` contains, for each `g ∈ D`, a letter
that acts as the right translation $x \mapsto xg$. -/
def HasTranslations (M : DFA α G) (D : Set G) : Prop :=
  ∀ g ∈ D, ∃ c : α, ∀ x, M.step x c = x * g

/-- **Every finite group is a Černý group.** Let `M` be a synchronizing automaton whose states
are the elements of a finite group `G` of order `n`. Suppose that for each `g` in a generating
set `D` of `G` some letter acts as the right translation $x \mapsto xg$. The other letters are
arbitrary. Then `M` has a reset word of length at most $(n-1)^2$. This is Theorem 1.2 with
`C = Q` and `ℓ = 0`. -/
theorem finite_group_cerny (M : DFA α G) (hM : M.IsSynchronizing) {D : Set G}
    (hD : Subgroup.closure D = ⊤) (hT : HasTranslations M D) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 := by
  classical
  -- the label of a letter: the group element it translates by, if any
  let φ : α → G := fun a =>
    if h : ∃ g ∈ D, ∀ x, M.step x a = x * g then h.choose else 1
  have hφ : ∀ g ∈ D, ∀ a : α, (∀ x, M.step x a = x * g) → φ a = g := by
    intro g hg a ha
    have h : ∃ g ∈ D, ∀ x, M.step x a = x * g := ⟨g, hg, ha⟩
    have hc := h.choose_spec.2 1
    simp only [φ, dite_eq_left h]
    rw [ha 1] at hc
    simpa using hc.symm
  -- one translation letter for each element of `D`
  let Γ : Finset α := (Finset.univ.filter (· ∈ D)).attach.image fun g =>
    (hT g.1 (Finset.mem_filter.mp g.2).2).choose
  have hΓ : ∀ a ∈ Γ, ∃ g ∈ D, ∀ x, M.step x a = x * g := by
    intro a ha
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨g.1, (Finset.mem_filter.mp g.2).2, (hT g.1 (Finset.mem_filter.mp g.2).2).choose_spec⟩
  have hR : IsRegularCluster M Γ Finset.univ G (Equiv.subtypeUnivEquiv Finset.mem_univ) φ 0 :=
    { stable := fun _ _ _ _ => Finset.mem_univ _
      transl := by
        intro a ha q hq
        obtain ⟨g, hg, hga⟩ := hΓ a ha
        simp [hga q, hφ g hg a hga]
      gen := by
        refine eq_top_iff.mpr (hD ▸ Subgroup.closure_mono ?_)
        intro g hg
        have hg' : g ∈ Finset.univ.filter (· ∈ D) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
        have hc := (hT g hg).choose_spec
        exact ⟨(hT g hg).choose, Finset.mem_image.mpr ⟨⟨g, hg'⟩, Finset.mem_attach _ _, rfl⟩,
          hφ g hg _ hc⟩
      tail := fun _ _ _ _ => Finset.mem_univ _ }
  rcases Γ.eq_empty_or_nonempty with hΓ0 | hΓ0
  · -- no translation letters: `D` is empty, so `G` is trivial and the empty word resets
    have hD0 : D = ∅ := by
      ext g
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hg
      have : (hT g hg).choose ∈ Γ := Finset.mem_image.mpr
        ⟨⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩, Finset.mem_attach _ _, rfl⟩
      simp [hΓ0] at this
    have htop : (⊤ : Subgroup G) = ⊥ := by rw [← hD, hD0, Subgroup.closure_empty]
    have hsub : Subsingleton G := ⟨fun a b => by
      have ha : a ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top b
      exact (Subgroup.mem_bot.mp ha).trans (Subgroup.mem_bot.mp hb).symm⟩
    exact ⟨[], ⟨1, fun q => Subsingleton.elim _ _⟩, by simp⟩
  · obtain ⟨-, -, -, w, hw, -, hwl⟩ := theorem_1_2 hR hΓ0 hM
    exact ⟨w, hw, by simpa using hwl⟩

end Cerny.RegularClusters
