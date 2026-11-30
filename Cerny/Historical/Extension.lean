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

public import Cerny.DFA
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The extension method

If every nonempty proper set of states of a synchronizing DFA with `n` states is extended by a
word of length at most `L`, then the DFA has a reset word of length at most `1 + (n - 2) L`.

This is the classical extension proposition: Y. Zhu, FSTTCS 2024 (LIPIcs 323, 34),
arXiv:2407.08135, Proposition 1.5; M. V. Volkov, arXiv:2508.15655 v4, Proposition 1 (for
non-singleton sets and `L = αn`).
-/

namespace Cerny

variable {α σ : Type*} [Fintype σ]

/-! ### From extension to a reset word -/

/-- Every nonempty set of states contains the image of a word of length at most
`(n - |P|) * L`, when every nonempty proper set extends within `L`. -/
theorem exists_range_subset_of_extension (M : DFA α σ) (L : ℕ)
    (hext : ∀ S : Set σ, S.Nonempty → S ≠ Set.univ →
      ∃ w : List α, w.length ≤ L ∧ S.ncard < (M.wordPreimage w S).ncard) :
    ∀ P : Set σ, P.Nonempty → ∃ w : List α, (∀ q, M.evalFrom q w ∈ P) ∧
      w.length ≤ (Fintype.card σ - P.ncard) * L := by
  intro P
  induction hd : Fintype.card σ - P.ncard using Nat.strong_induction_on generalizing P with
  | _ d ih =>
    intro hne
    by_cases hfull : P = Set.univ
    · exact ⟨[], fun q => by simp [hfull], by simp⟩
    · obtain ⟨v, hvl, hv⟩ := hext P hne hfull
      have hne' : (M.wordPreimage v P).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      have hle' := (Set.ncard_le_card (M.wordPreimage v P)).trans_eq Nat.card_eq_fintype_card
      obtain ⟨u, hu, hul⟩ :=
        ih (Fintype.card σ - (M.wordPreimage v P).ncard) (by omega) _ rfl hne'
      refine ⟨u ++ v, fun q => ?_, ?_⟩
      · rw [DFA.evalFrom_of_append]
        exact hu q
      · rw [List.length_append]
        have h1 : Fintype.card σ - (M.wordPreimage v P).ncard + 1 ≤ d := by omega
        calc u.length + v.length
            ≤ (Fintype.card σ - (M.wordPreimage v P).ncard) * L + L := (by
              exact Nat.add_le_add hul hvl)
          _ = (Fintype.card σ - (M.wordPreimage v P).ncard + 1) * L := by ring
          _ ≤ d * L := Nat.mul_le_mul_right _ h1

/-- **Extension method.** If every nonempty proper set of states extends within `L` letters,
a synchronizing DFA with $n$ states has a reset word of length at most $1 + (n-2)L$. -/
theorem reset_bound_of_extension (M : DFA α σ) (hM : M.IsSynchronizing) (L : ℕ)
    (hext : ∀ S : Set σ, S.Nonempty → S ≠ Set.univ →
      ∃ w : List α, w.length ≤ L ∧ S.ncard < (M.wordPreimage w S).ncard) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 1 + (Fintype.card σ - 2) * L := by
  obtain ⟨w0, p0, hp0⟩ := hM
  by_cases hn : Fintype.card σ ≤ 1
  · exact ⟨[], ⟨p0, fun q => Fintype.card_le_one_iff.1 hn q p0⟩, by simp⟩
  · have hna : ∃ a : α, ∃ q₁ q₂ : σ, q₁ ≠ q₂ ∧ M.step q₁ a = M.step q₂ a := by
      by_contra hno
      simp only [not_exists, not_and] at hno
      have hinj : ∀ w : List α, Function.Injective fun q => M.evalFrom q w := by
        intro w
        induction w with
        | nil => exact fun q₁ q₂ h => h
        | cons a v ih =>
          intro q₁ q₂ h
          by_contra hne
          exact hno a q₁ q₂ hne (ih h)
      exact hn (Fintype.card_le_one_iff.2 fun q₁ q₂ =>
        hinj w0 ((hp0 q₁).trans (hp0 q₂).symm))
    obtain ⟨a, q₁, q₂, hq, hstep⟩ := hna
    let P : Set σ := {q | M.step q a = M.step q₁ a}
    have hP2 : 2 ≤ P.ncard := by
      have hsub : ({q₁, q₂} : Set σ) ⊆ P := by
        rintro q (rfl | rfl)
        · rfl
        · exact hstep.symm
      have := Set.ncard_le_ncard hsub
      rwa [Set.ncard_pair hq] at this
    obtain ⟨u, hu, hul⟩ := exists_range_subset_of_extension M L hext P ⟨q₁, rfl⟩
    have hul' : u.length ≤ (Fintype.card σ - 2) * L :=
      hul.trans (Nat.mul_le_mul_right _ (by omega))
    refine ⟨u ++ [a], ⟨M.step q₁ a, fun q => ?_⟩, ?_⟩
    · rw [DFA.evalFrom_append_singleton]
      exact hu q
    · rw [List.length_append, List.length_singleton]
      omega

end Cerny
