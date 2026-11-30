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

public import Cerny.Historical.Circulant.SpectralGeneral
public import Cerny.Historical.PGroup.Main
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public section

/-!
# The undirected Dubuc theorem

Two letters `s, t` act as involutions,
and every state `q` has `s`- and `t`-neighbours `pos q + 1`, `pos q − 1` (in some order) for a
bijection `pos : σ → ZMod n` (`IsCycle`): their union graph is the `n`-cycle. Other letters are
arbitrary. Then every nonempty proper set extends within `n` letters (`IsCycle.extension`) and
`rt ≤ (n − 1)²` (`IsCycle.reset_bound`).

* **Lemma S.** `IsCycle.lemmaS` instantiates the generic `TwoFree.lemmaS_two`
  (`Cerny/Historical/Circulant/SpectralGeneral.lean`) with `A = P_s + P_t`, the character rows
  `y ↦ ψ(k · pos y)` (`eigRow`, eigenvalue `lamK k = ψ(k) + ψ(−k)`), Lagrange projectors on the
  distinct eigenvalues (`Eproj`), `d_μ = #{k ≠ 0 : lamK k = μ}` and
  `Π_μ (1 − μx + x²)^{d_μ} = (1 + ⋯ + x^{n−1})²` (`theta_cycle`).
* **Positivity, no grouping needed.** `U_e(P_s + P_t)` is the sum of the matrices of the
  alternating words of length `k ≤ e`, `k ≡ e (mod 2)` (`UM_eq_Wsum`). So the Lemma S sum is a
  sum, with weights `a_j ∈ {1, 2}`, over words `x_0 g_1 x_1 ⋯ g_r x_r` of length at most `n − 1`
  (`chainU_eq_sum_words`). Every word acts like one of these with the same controls and segment
  lengths (`exists_chainWords`). This replaces a grouping of the signed coefficients.
* **Induction.** `IsCycle.orth_level`: at level `r`, by induction on the word length, a word with
  `r` controls and length `≤ n − 2` is handled by Lemma S (`IsCycle.mu_eq_of_short`), and a longer
  one by the dependence of its `L + 1` prefix rows in the `(n − 1)`-dimensional zero-sum space
  (`pair_zero_of_long`). This replaces the generation bound of `Basic.lean`. Level `0` is the
  case `r = 0` of the same argument (`genLt 0 = 0`).
* **Dihedral form.** `dihedral_reset_bound`: on `DihedralGroup m` with letters acting as right
  translations by `sr 0`, `sr 1` (positions `r i ↦ 2i`, `sr j ↦ 1 − 2j`).
-/

set_option linter.unusedSectionVars false

namespace Cerny.Multiscale.Undirected

open Finset Matrix Cerny.Circulant Cerny.Circulant.TwoFree

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

/-! ### Reduced words in two involutions -/

section Words

variable (s t : α)

/-- The alternating word of length `k` starting with `s` (if `b`) or `t`. -/
def alt : Bool → ℕ → List α
  | _, 0 => []
  | b, k + 1 => (bif b then s else t) :: alt (!b) k

/-- The words of `U_e(P_s + P_t)`: the alternating words of length `k ≤ e`, `k ≡ e (mod 2)`,
both starting letters for `k ≥ 1` and the empty word once. -/
def Wds : ℕ → List (List α)
  | 0 => [[]]
  | 1 => [[s], [t]]
  | e + 2 => alt s t true (e + 2) :: alt s t false (e + 2) :: Wds e

omit [DecidableEq α] in
theorem length_alt (b : Bool) (k : ℕ) : (alt s t b k).length = k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [alt, ih]

theorem ctrl2_alt (b : Bool) (k : ℕ) : ctrl2 s t (alt s t b k) = 0 := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => cases b <;> simp [alt, ctrl2, ih]

omit [DecidableEq α] in
theorem alt_mem_Wds : ∀ (e k : ℕ) (b : Bool), k ≤ e → k % 2 = e % 2 → alt s t b k ∈ Wds s t e
  | 0, k, b, hk, _ => by
    obtain rfl : k = 0 := by omega
    simp [alt, Wds]
  | 1, k, b, hk, hp => by
    obtain rfl : k = 1 := by omega
    cases b <;> simp [alt, Wds]
  | e + 2, k, b, hk, hp => by
    by_cases hke : k = e + 2
    · subst hke
      cases b <;> simp [Wds]
    · exact List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (alt_mem_Wds e k b (by omega) (by omega)))

omit [DecidableEq α] in
theorem mem_Wds : ∀ (e : ℕ) (x : List α), x ∈ Wds s t e →
    ∃ b k, k ≤ e ∧ k % 2 = e % 2 ∧ x = alt s t b k
  | 0, x, hx => ⟨true, 0, le_rfl, rfl, by simpa [Wds, alt] using hx⟩
  | 1, x, hx => by
    simp only [Wds, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨true, 1, le_rfl, rfl, rfl⟩
    · exact ⟨false, 1, le_rfl, rfl, rfl⟩
  | e + 2, x, hx => by
    simp only [Wds, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨true, e + 2, le_rfl, rfl, rfl⟩
    · exact ⟨false, e + 2, le_rfl, rfl, rfl⟩
    · obtain ⟨b, k, hk, hp, rfl⟩ := mem_Wds e x hx
      exact ⟨b, k, by omega, by omega, rfl⟩

theorem ctrl2_of_mem_Wds {e : ℕ} {x : List α} (hx : x ∈ Wds s t e) :
    ctrl2 s t x = 0 ∧ x.length ≤ e := by
  obtain ⟨b, k, hk, hp, rfl⟩ := mem_Wds s t e x hx
  exact ⟨ctrl2_alt s t b k, by rw [length_alt]; exact hk⟩

end Words

/-! ### Matrices of the reduced words -/

section Expansion

variable {M : DFA α σ} {s t : α}

omit [DecidableEq α] in
theorem wordMatrix_eq_of_eval {w w' : List α} (h : ∀ q, M.evalFrom q w = M.evalFrom q w') :
    M.wordMatrix ℂ w = M.wordMatrix ℂ w' := by
  ext x y
  rw [DFA.wordMatrix_apply, DFA.wordMatrix_apply, h]

omit [Fintype σ] [DecidableEq σ] in
/-- Prepending a free letter to a word of `Wds e` acts like a word of `Wds (e + 1)`. -/
theorem Wds_cons (hinv : ∀ b, (b = s ∨ b = t) → ∀ q, M.step (M.step q b) b = q)
    {e : ℕ} {x : List α} (hx : x ∈ Wds s t e) {b : α} (hb : b = s ∨ b = t) :
    ∃ x' ∈ Wds s t (e + 1), ∀ q, M.evalFrom q x' = M.evalFrom q (b :: x) := by
  obtain ⟨c, k, hk, hp, rfl⟩ := mem_Wds s t e x hx
  cases k with
  | zero =>
    rcases hb with rfl | rfl
    · exact ⟨alt b t true 1, alt_mem_Wds b t _ _ _ (by omega) (by omega), fun q => rfl⟩
    · exact ⟨alt s b false 1, alt_mem_Wds s b _ _ _ (by omega) (by omega), fun q => rfl⟩
  | succ k =>
    by_cases hbc : b = (bif c then s else t)
    · refine ⟨alt s t (!c) k, alt_mem_Wds s t _ _ _ (by omega) (by omega), fun q => ?_⟩
      show _ = M.evalFrom (M.step (M.step q b) (bif c then s else t)) (alt s t (!c) k)
      rw [← hbc, hinv b hb]
    · refine ⟨alt s t (!c) (k + 2), alt_mem_Wds s t _ _ _ (by omega) (by omega), fun q => ?_⟩
      have hb' : (bif !c then s else t) = b := by
        cases c <;> rcases hb with rfl | rfl <;> simp_all
      rw [show alt s t (!c) (k + 2) = (bif !c then s else t) :: alt s t c (k + 1) by
        cases c <;> rfl, hb']

/-- `R_k = P_{alt_s(k)} + P_{alt_t(k)}`. -/
noncomputable def Rm (M : DFA α σ) (s t : α) (k : ℕ) : Matrix σ σ ℂ :=
  M.wordMatrix ℂ (alt s t true k) + M.wordMatrix ℂ (alt s t false k)

/-- `Σ_{w ∈ Wds e} P_w`. -/
noncomputable def Wsum (M : DFA α σ) (s t : α) (e : ℕ) : Matrix σ σ ℂ :=
  ((Wds s t e).map (M.wordMatrix ℂ)).sum

omit [DecidableEq α] in
theorem A_mul_Rm (hinv : ∀ b, (b = s ∨ b = t) → ∀ q, M.step (M.step q b) b = q) (k : ℕ) :
    (M.letterMatrix ℂ s + M.letterMatrix ℂ t) * Rm M s t (k + 1) =
      Rm M s t (k + 2) + Rm M s t k := by
  have hss : M.wordMatrix ℂ (s :: alt s t true (k + 1)) = M.wordMatrix ℂ (alt s t false k) :=
    wordMatrix_eq_of_eval fun q => by
      simp [alt, DFA.evalFrom_cons, hinv s (Or.inl rfl)]
  have htt : M.wordMatrix ℂ (t :: alt s t false (k + 1)) = M.wordMatrix ℂ (alt s t true k) :=
    wordMatrix_eq_of_eval fun q => by
      simp [alt, DFA.evalFrom_cons, hinv t (Or.inr rfl)]
  have hts : t :: alt s t true (k + 1) = alt s t false (k + 2) := rfl
  have hst : s :: alt s t false (k + 1) = alt s t true (k + 2) := rfl
  simp only [Rm, mul_add, add_mul, ← DFA.wordMatrix_cons, hss, htt, hts, hst]
  abel

omit [DecidableEq α] in
theorem Wsum_zero : Wsum M s t 0 = 1 := by
  simp [Wsum, Wds]

omit [DecidableEq α] in
theorem Wsum_one : Wsum M s t 1 = M.letterMatrix ℂ s + M.letterMatrix ℂ t := by
  simp [Wsum, Wds, DFA.wordMatrix_cons]

omit [DecidableEq α] in
theorem Rm_one : Rm M s t 1 = M.letterMatrix ℂ s + M.letterMatrix ℂ t := by
  simp [Rm, alt, DFA.wordMatrix_cons]

omit [DecidableEq α] in
theorem Rm_zero : Rm M s t 0 = 1 + 1 := by
  simp [Rm, alt]

omit [DecidableEq α] in
theorem Wsum_add_two (e : ℕ) : Wsum M s t (e + 2) = Rm M s t (e + 2) + Wsum M s t e := by
  simp [Wsum, Wds, Rm, add_assoc]

omit [DecidableEq α] in
theorem A_mul_Wsum (hinv : ∀ b, (b = s ∨ b = t) → ∀ q, M.step (M.step q b) b = q) (e : ℕ) :
    (M.letterMatrix ℂ s + M.letterMatrix ℂ t) * Wsum M s t (e + 1) =
      Rm M s t (e + 2) + (Wsum M s t e + Wsum M s t e) := by
  have key : ∀ e, ((M.letterMatrix ℂ s + M.letterMatrix ℂ t) * Wsum M s t (e + 1) =
      Rm M s t (e + 2) + (Wsum M s t e + Wsum M s t e)) ∧
      ((M.letterMatrix ℂ s + M.letterMatrix ℂ t) * Wsum M s t (e + 2) =
      Rm M s t (e + 3) + (Wsum M s t (e + 1) + Wsum M s t (e + 1))) := by
    intro e
    induction e with
    | zero =>
      refine ⟨?_, ?_⟩
      · have h := A_mul_Rm hinv 0
        rw [Rm_zero, Rm_one] at h
        rw [Wsum_one, Wsum_zero, h]
      · have h := A_mul_Rm hinv 1
        rw [Rm_one] at h
        rw [Wsum_add_two, Wsum_zero, mul_add, h, mul_one, Wsum_one]
        abel
    | succ e ih =>
      refine ⟨ih.2, ?_⟩
      rw [Wsum_add_two, mul_add, A_mul_Rm hinv (e + 2), ih.1, Wsum_add_two]
      abel
  exact (key e).1

omit [DecidableEq α] in
theorem UM_eq_Wsum (hinv : ∀ b, (b = s ∨ b = t) → ∀ q, M.step (M.step q b) b = q) (e : ℕ) :
    UM (M.letterMatrix ℂ s + M.letterMatrix ℂ t) e = Wsum M s t e := by
  have key : ∀ e, UM (M.letterMatrix ℂ s + M.letterMatrix ℂ t) e = Wsum M s t e ∧
      UM (M.letterMatrix ℂ s + M.letterMatrix ℂ t) (e + 1) = Wsum M s t (e + 1) := by
    intro e
    induction e with
    | zero => exact ⟨by rw [Wsum_zero]; rfl, by rw [Wsum_one]; rfl⟩
    | succ e ih =>
      refine ⟨ih.2, ?_⟩
      rw [show UM (M.letterMatrix ℂ s + M.letterMatrix ℂ t) (e + 1 + 1) =
        (M.letterMatrix ℂ s + M.letterMatrix ℂ t) * UM (M.letterMatrix ℂ s + M.letterMatrix ℂ t)
          (e + 1) - UM (M.letterMatrix ℂ s + M.letterMatrix ℂ t) e from rfl, ih.1, ih.2,
        A_mul_Wsum hinv, Wsum_add_two]
      abel
  exact (key e).1

end Expansion

/-! ### Chains of words -/

section Chains

variable {M : DFA α σ} {s t : α}

variable (s t) in
/-- The words of `chainU`: `x_0 g_1 x_1 ⋯ g_r x_r` with `x_i ∈ Wds e_i`. -/
def chainWords : (r : ℕ) → (Fin r → α) → (Fin (r + 1) → ℕ) → List (List α)
  | 0, _, e => Wds s t (e 0)
  | r + 1, g, e => (Wds s t (e 0)).flatMap fun x =>
      (chainWords r (Fin.tail g) (Fin.tail e)).map fun y => x ++ g 0 :: y

omit [DecidableEq α] in
theorem sum_flatMap_wordMatrix (l Y : List (List α)) (b : α) :
    ((l.flatMap fun x => Y.map fun y => x ++ b :: y).map (M.wordMatrix ℂ)).sum =
      (l.map (M.wordMatrix ℂ)).sum * M.letterMatrix ℂ b * (Y.map (M.wordMatrix ℂ)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      add_mul, add_mul]
    congr 1
    have hw : ∀ y, M.wordMatrix ℂ (x ++ b :: y) =
        M.wordMatrix ℂ x * M.letterMatrix ℂ b * M.wordMatrix ℂ y := by
      intro y
      rw [DFA.wordMatrix_append, DFA.wordMatrix_cons, mul_assoc]
    simp only [List.map_map, Function.comp_def, hw, List.sum_map_mul_left]

omit [DecidableEq α] in
theorem chainU_eq_sum_words (hinv : ∀ b, (b = s ∨ b = t) → ∀ q, M.step (M.step q b) b = q)
    (r : ℕ) (g : Fin r → α) (e : Fin (r + 1) → ℕ) :
    chainU (M.letterMatrix ℂ s + M.letterMatrix ℂ t) M r g e =
      ((chainWords s t r g e).map (M.wordMatrix ℂ)).sum := by
  induction r with
  | zero => exact UM_eq_Wsum hinv _
  | succ r ih =>
    simp only [chainU, chainWords]
    rw [sum_flatMap_wordMatrix, ih, UM_eq_Wsum hinv]
    rfl

theorem mem_chainWords {r : ℕ} {g : Fin r → α} {e : Fin (r + 1) → ℕ} {w : List α}
    (hw : w ∈ chainWords s t r g e) : ctrl2 s t w ≤ r ∧ w.length ≤ r + ∑ i, e i := by
  induction r generalizing w with
  | zero =>
    have := ctrl2_of_mem_Wds s t hw
    have hs : ∑ i : Fin (0 + 1), e i = e 0 := Fin.sum_univ_one e
    rw [hs]
    omega
  | succ r ih =>
    simp only [chainWords, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := hw
    have h1 := ctrl2_of_mem_Wds s t hx
    have h2 := ih hy
    rw [ctrl2_append, Fin.sum_univ_succ]
    simp only [ctrl2, List.length_append, List.length_cons]
    simp only [Fin.tail] at h2
    split_ifs <;> omega

omit [Fintype σ] [DecidableEq σ] in
theorem tail_update_zero {r : ℕ} (e : Fin (r + 2) → ℕ) (v : ℕ) :
    Fin.tail (Function.update e 0 v) = Fin.tail e := by
  funext i
  simp [Fin.tail, Function.update, Fin.succ_ne_zero]

omit [Fintype σ] [DecidableEq σ] in
theorem sum_update_zero {r : ℕ} (e : Fin (r + 1) → ℕ) :
    ∑ i, Function.update e 0 (e 0 + 1) i = ∑ i, e i + 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Function.update_self]
  have : ∀ i : Fin r, Function.update e 0 (e 0 + 1) i.succ = e i.succ := fun i =>
    Function.update_of_ne (Fin.succ_ne_zero i) _ _
  simp only [this]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem chainWords_cons_free (hinv : ∀ b, (b = s ∨ b = t) → ∀ q, M.step (M.step q b) b = q)
    {r : ℕ} {g : Fin r → α} {e : Fin (r + 1) → ℕ} {w : List α}
    (hw : w ∈ chainWords s t r g e) {b : α} (hb : b = s ∨ b = t) :
    ∃ w' ∈ chainWords s t r g (Function.update e 0 (e 0 + 1)),
      ∀ q, M.evalFrom q w' = M.evalFrom q (b :: w) := by
  cases r with
  | zero =>
    simp only [chainWords, Function.update_self] at hw ⊢
    exact Wds_cons hinv hw hb
  | succ r =>
    simp only [chainWords, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := hw
    obtain ⟨x', hx', hev⟩ := Wds_cons hinv hx hb
    refine ⟨x' ++ g 0 :: y, ?_, fun q => ?_⟩
    · simp only [chainWords, List.mem_flatMap, List.mem_map, Function.update_self,
        tail_update_zero]
      exact ⟨x', hx', y, hy, rfl⟩
    · rw [DFA.evalFrom_of_append, hev, ← List.cons_append, DFA.evalFrom_of_append]

omit [Fintype σ] [DecidableEq σ] in
/-- Every word acts like a word of `chainWords` with the same controls and segment lengths. -/
theorem exists_chainWords (hinv : ∀ b, (b = s ∨ b = t) → ∀ q, M.step (M.step q b) b = q)
    (w : List α) : ∃ r, r = ctrl2 s t w ∧ ∃ (g : Fin r → α) (e : Fin (r + 1) → ℕ),
      ∃ w' ∈ chainWords s t r g e, (∀ q, M.evalFrom q w' = M.evalFrom q w) ∧
        r + ∑ i, e i = w.length := by
  induction w with
  | nil =>
    exact ⟨0, rfl, Fin.elim0, fun _ => 0, [], by simp [chainWords, Wds], fun q => rfl,
      by simp⟩
  | cons b w ih =>
    obtain ⟨r, hr, g, e, w', hw', hev, hlen⟩ := ih
    by_cases hb : b = s ∨ b = t
    · obtain ⟨w'', hw'', hev'⟩ := chainWords_cons_free hinv hw' hb
      refine ⟨r, by simp [ctrl2, hb, hr], g, _, w'', hw'', fun q => ?_, ?_⟩
      · rw [hev', DFA.evalFrom_cons, DFA.evalFrom_cons, hev]
      · rw [sum_update_zero, List.length_cons]
        omega
    · refine ⟨r + 1, by simp [ctrl2, hb, hr]; omega, Fin.cons b g, Fin.cons 0 e, b :: w', ?_,
        fun q => ?_, ?_⟩
      · simp only [chainWords, Wds, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_map, Fin.tail_cons, Fin.cons_zero, List.nil_append]
        exact ⟨w', hw', rfl⟩
      · rw [DFA.evalFrom_cons, DFA.evalFrom_cons, hev]
      · rw [Fin.sum_cons, List.length_cons]
        omega

end Chains

/-! ### The spectral data of the undirected cycle -/

/-- The hypotheses of the undirected Dubuc theorem, positional form: `s, t` are involutions and
each state `q` has `s`- and `t`-neighbours `pos q ± 1` in some order. -/
structure IsCycle {n : ℕ} (M : DFA α σ) (s t : α) (pos : σ → ZMod n) : Prop where
  inj : Function.Injective pos
  invs : ∀ q, M.step (M.step q s) s = q
  invt : ∀ q, M.step (M.step q t) t = q
  adj : ∀ q, (pos (M.step q s) = pos q + 1 ∧ pos (M.step q t) = pos q - 1) ∨
    (pos (M.step q s) = pos q - 1 ∧ pos (M.step q t) = pos q + 1)

theorem IsCycle.hinv {n : ℕ} {M : DFA α σ} {s t : α} {pos : σ → ZMod n} (hC : IsCycle M s t pos) :
    ∀ b, (b = s ∨ b = t) → ∀ q, M.step (M.step q b) b = q := by
  rintro b (rfl | rfl)
  · exact hC.invs
  · exact hC.invt


section Cycle

open Polynomial

variable {n : ℕ} [NeZero n]

/-- The character rows `y ↦ ψ(k · pos y)`, `ψ = ZMod.stdAddChar`. -/
noncomputable def eigRow (pos : σ → ZMod n) (k : ZMod n) : σ → ℂ :=
  fun y => ZMod.stdAddChar (k * pos y)

/-- The eigenvalue `ψ(k) + ψ(−k) = 2 cos (2πk/n)`. -/
noncomputable def lamK (k : ZMod n) : ℂ := ZMod.stdAddChar k + ZMod.stdAddChar (-k)

theorem vecMul_letter_apply_of_invol {M : DFA α σ} {b : α} (hb : ∀ q, M.step (M.step q b) b = q)
    (v : σ → ℂ) (y : σ) : (v ᵥ* M.letterMatrix ℂ b) y = v (M.step y b) := by
  simp only [Matrix.vecMul, dotProduct, DFA.letterMatrix_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (M.step y b)]
  · rw [ite_eq_left (hb y)]
  · intro x _ hx
    rw [ite_eq_right]
    intro h
    exact hx (by rw [← h, hb x])
  · simp

theorem eigRow_vecMul {M : DFA α σ} {s t : α} {pos : σ → ZMod n}
    (hs : ∀ q, M.step (M.step q s) s = q) (ht : ∀ q, M.step (M.step q t) t = q)
    (hadj : ∀ q, (pos (M.step q s) = pos q + 1 ∧ pos (M.step q t) = pos q - 1) ∨
      (pos (M.step q s) = pos q - 1 ∧ pos (M.step q t) = pos q + 1)) (k : ZMod n) :
    eigRow pos k ᵥ* (M.letterMatrix ℂ s + M.letterMatrix ℂ t) = lamK k • eigRow pos k := by
  funext y
  rw [Matrix.vecMul_add, Pi.add_apply, vecMul_letter_apply_of_invol hs,
    vecMul_letter_apply_of_invol ht, Pi.smul_apply, smul_eq_mul]
  have h1 : eigRow pos k (y) * ZMod.stdAddChar k = ZMod.stdAddChar (k * (pos y + 1)) := by
    rw [eigRow, ← AddChar.map_add_eq_mul]; ring_nf
  have h2 : eigRow pos k (y) * ZMod.stdAddChar (-k) = ZMod.stdAddChar (k * (pos y - 1)) := by
    rw [eigRow, ← AddChar.map_add_eq_mul]; ring_nf
  rcases hadj y with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · simp only [eigRow, e1, e2] at *
    rw [lamK, ← h1, ← h2]; ring
  · simp only [eigRow, e1, e2] at *
    rw [lamK, ← h1, ← h2]; ring

theorem vecMul_aeval_of_eig {A : Matrix σ σ ℂ} {v : σ → ℂ} {c : ℂ} (h : v ᵥ* A = c • v)
    (p : ℂ[X]) : v ᵥ* aeval A p = p.eval c • v := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_one, eval_C]
  | add p q hp hq => rw [map_add, Matrix.vecMul_add, hp, hq, eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul,
      h, smul_smul]
    simp only [eval_mul, eval_X, mul_comm]

/-- Closure of the filtration under polynomials in `P_s + P_t`. -/
theorem aeval_mem_genLt {M : DFA α σ} {s t : α} (p : ℂ[X]) (k : ℕ) (v : σ → ℂ)
    (hv : v ∈ genLt M s t k) :
    v ᵥ* aeval (M.letterMatrix ℂ s + M.letterMatrix ℂ t) p ∈ genLt M s t k := by
  induction p using Polynomial.induction_on generalizing v with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_one]
    exact Submodule.smul_mem _ _ hv
  | add p q hp hq => rw [map_add, Matrix.vecMul_add]; exact add_mem (hp v hv) (hq v hv)
  | monomial j a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← Matrix.vecMul_vecMul, Matrix.vecMul_add]
    exact add_mem (vecMul_free_mem_genLt (Or.inl rfl) (ih v hv))
      (vecMul_free_mem_genLt (Or.inr rfl) (ih v hv))

/-- Fourier inversion along `pos`. -/
theorem eq_sum_eigRow {pos : σ → ZMod n} (hinj : Function.Injective pos) (v : σ → ℂ) :
    v = ∑ k : ZMod n, ((n : ℂ)⁻¹ * ∑ y, v y * ZMod.stdAddChar (-k * pos y)) • eigRow pos k := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eigRow]
  have h1 : ∀ k : ZMod n, (n : ℂ)⁻¹ * (∑ y, v y * ZMod.stdAddChar (-k * pos y)) *
      ZMod.stdAddChar (k * pos x) =
      (n : ℂ)⁻¹ * ∑ y, v y * ZMod.stdAddChar (k * (pos x - pos y)) := by
    intro k
    rw [mul_assoc, Finset.sum_mul]
    refine congrArg ((n : ℂ)⁻¹ * ·) ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hs : ∀ y, ∑ k : ZMod n, ZMod.stdAddChar (k * (pos x - pos y)) =
      if pos x - pos y = 0 then (n : ℂ) else 0 := by
    intro y
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
    split_ifs <;> simp
  simp_rw [hs]
  rw [Finset.sum_eq_single x]
  · rw [sub_self, ite_eq_left rfl, ← mul_assoc, mul_comm _ (v x), mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), mul_one]
  · intro y _ hy
    rw [ite_eq_right, mul_zero]
    intro h
    exact hy (hinj (sub_eq_zero.mp h)).symm
  · simp

theorem matrix_eq_zero_of_eigRow {pos : σ → ZMod n} (hinj : Function.Injective pos)
    {B : Matrix σ σ ℂ} (hB : ∀ k, eigRow pos k ᵥ* B = 0) : B = 0 := by
  have hv : ∀ v : σ → ℂ, v ᵥ* B = 0 := by
    intro v
    rw [eq_sum_eigRow hinj v, Matrix.sum_vecMul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.smul_vecMul, hB, smul_zero]
  ext x y
  have := congrFun (hv (Pi.single x 1)) y
  simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using this

variable (n) in
/-- The distinct eigenvalues. -/
noncomputable def Lam : Finset ℂ := univ.image (lamK (n := n))

theorem lamK_mem_Lam (k : ZMod n) : lamK k ∈ Lam n := Finset.mem_image_of_mem _ (mem_univ k)

/-- The spectral projector `E_μ = L_μ(A)`, `L_μ` the Lagrange basis polynomial on `Lam n`. -/
noncomputable def Eproj (A : Matrix σ σ ℂ) (μ : Lam n) : Matrix σ σ ℂ :=
  aeval A (Lagrange.basis (Lam n) id (μ : ℂ))

/-- `d_μ = #{k ≠ 0 : λ_k = μ}`. -/
noncomputable def dmult (μ : Lam n) : ℕ :=
  (univ.filter fun k : ZMod n => k ≠ 0 ∧ lamK k = (μ : ℂ)).card

theorem eval_basis_lamK (μ : Lam n) (k : ZMod n) :
    (Lagrange.basis (Lam n) id (μ : ℂ)).eval (lamK k) = if lamK k = μ then 1 else 0 := by
  split_ifs with h
  · rw [h]
    exact Lagrange.eval_basis_self (v := id) (Set.injOn_id _) μ.2
  · exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm h) (lamK_mem_Lam k)

theorem eval_basis_self' (μ : Lam n) : (Lagrange.basis (Lam n) id (μ : ℂ)).eval (μ : ℂ) = 1 :=
  Lagrange.eval_basis_self (v := id) (Set.injOn_id _) μ.2

section Data

variable {M : DFA α σ} {s t : α} {pos : σ → ZMod n}

theorem IsCycle.eig (hC : IsCycle M s t pos) (k : ZMod n) :
    eigRow pos k ᵥ* (M.letterMatrix ℂ s + M.letterMatrix ℂ t) = lamK k • eigRow pos k :=
  eigRow_vecMul hC.invs hC.invt hC.adj k

theorem IsCycle.eigRow_vecMul_Eproj (hC : IsCycle M s t pos) (μ : Lam n) (k : ZMod n) :
    eigRow pos k ᵥ* Eproj (M.letterMatrix ℂ s + M.letterMatrix ℂ t) μ =
      (if lamK k = μ then (1 : ℂ) else 0) • eigRow pos k := by
  rw [Eproj, vecMul_aeval_of_eig (hC.eig k), eval_basis_lamK]

theorem IsCycle.sum_Eproj (_hC : IsCycle M s t pos) :
    ∑ μ : Lam n, Eproj (M.letterMatrix ℂ s + M.letterMatrix ℂ t) μ = 1 := by
  unfold Eproj
  rw [← map_sum, Finset.sum_coe_sort (Lam n) (fun μ => Lagrange.basis (Lam n) id μ),
    Lagrange.sum_basis (v := id) (Set.injOn_id _) ⟨_, lamK_mem_Lam 0⟩, map_one]

theorem IsCycle.Eproj_mul (hC : IsCycle M s t pos) (μ : Lam n) :
    Eproj (M.letterMatrix ℂ s + M.letterMatrix ℂ t) μ * (M.letterMatrix ℂ s + M.letterMatrix ℂ t) =
      (μ : ℂ) • Eproj (M.letterMatrix ℂ s + M.letterMatrix ℂ t) μ := by
  rw [← sub_eq_zero]
  apply matrix_eq_zero_of_eigRow hC.inj
  intro k
  rw [Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, hC.eigRow_vecMul_Eproj, Matrix.smul_vecMul,
    hC.eig, Matrix.vecMul_smul, hC.eigRow_vecMul_Eproj]
  split_ifs with h <;> simp [h]

theorem IsCycle.finrank_le (hC : IsCycle M s t pos) (μ : Lam n) :
    Module.finrank ℂ ↥(LinearMap.ker (Matrix.vecMulLinear (M.letterMatrix ℂ s +
        M.letterMatrix ℂ t) - (μ : ℂ) • LinearMap.id) ⊓
        LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q)) ≤ dmult μ := by
  set F := (univ.filter fun k : ZMod n => k ≠ 0 ∧ lamK k = (μ : ℂ)).image (eigRow pos)
  have hle : LinearMap.ker (Matrix.vecMulLinear (M.letterMatrix ℂ s +
        M.letterMatrix ℂ t) - (μ : ℂ) • LinearMap.id) ⊓
        LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q) ≤
      Submodule.span ℂ (F : Set (σ → ℂ)) := by
    rintro v ⟨hv1, hv2⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Matrix.vecMulLinear_apply, sub_eq_zero] at hv1
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hv2
    simp only [LinearMap.sum_apply, LinearMap.proj_apply] at hv2
    have hvE : v = v ᵥ* Eproj (M.letterMatrix ℂ s + M.letterMatrix ℂ t) μ := by
      rw [Eproj, vecMul_aeval_of_eig hv1, eval_basis_self', one_smul]
    have hsum := eq_sum_eigRow hC.inj v
    rw [hvE]
    nth_rw 1 [hsum]
    rw [Matrix.sum_vecMul]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [Matrix.smul_vecMul, hC.eigRow_vecMul_Eproj]
    by_cases hk0 : k = 0
    · subst hk0
      have : ∑ y, v y * ZMod.stdAddChar (-0 * pos y) = 0 := by
        simp only [neg_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
        exact hv2
      rw [this, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    · split_ifs with h
      · rw [one_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [hk0, h]))
      · rw [zero_smul, smul_zero]
        exact Submodule.zero_mem _
  refine (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card F).trans ?_)
  exact Finset.card_image_le

end Data

/-- `Π_{k ∈ ZMod n} (1 − ψ(k) x) = 1 − x^n`. -/
theorem prod_one_sub_stdAddChar :
    ∏ k : ZMod n, (1 - C (ZMod.stdAddChar k) * X : ℂ[X]) = 1 - X ^ n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hζ : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod n)) n := by
    have h := ZMod.stdAddChar_coe (N := n) 1
    simp only [Int.cast_one, mul_one] at h
    rw [h]
    exact Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  rw [sb_one_sub_X_pow_eq_prod hn hζ]
  symm
  refine Finset.prod_nbij' (fun i => (i : ZMod n)) (fun k => k.val) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact mem_univ _
  · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
  · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
  · intro k _; exact ZMod.natCast_zmod_val k
  · intro i _
    rw [← nsmul_one, AddChar.map_nsmul_eq_pow]

theorem quadP_lamK (k : ZMod n) :
    quadP (lamK k) = (1 - C (ZMod.stdAddChar k) * X) * (1 - C (ZMod.stdAddChar (-k)) * X) := by
  have h : ZMod.stdAddChar k * ZMod.stdAddChar (-k) = (1 : ℂ) := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h' : C (ZMod.stdAddChar k) * C (ZMod.stdAddChar (-k)) = (1 : ℂ[X]) := by
    rw [← map_mul, h, map_one]
  rw [quadP, lamK, map_add]
  linear_combination (-(X : ℂ[X]) ^ 2) * h'

theorem theta_cycle :
    ∏ μ : Lam n, quadP (μ : ℂ) ^ dmult μ = (∑ i ∈ range n, (X : ℂ[X]) ^ i) ^ 2 := by
  set Z := univ.filter fun k : ZMod n => k ≠ 0
  have h1 : ∏ μ : Lam n, quadP (μ : ℂ) ^ dmult μ = ∏ k ∈ Z, quadP (lamK k) := by
    unfold dmult
    rw [Finset.prod_coe_sort (Lam n) (fun μ => quadP μ ^ (univ.filter fun k : ZMod n =>
      k ≠ 0 ∧ lamK k = μ).card)]
    rw [← Finset.prod_fiberwise_of_maps_to (s := Z) (t := Lam n) (g := lamK)
      (fun k _ => lamK_mem_Lam k)]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2],
      Finset.prod_const, Finset.filter_filter]
  set G := ∏ k ∈ Z, (1 - C (ZMod.stdAddChar k) * X : ℂ[X])
  have h2 : ∏ k ∈ Z, (1 - C (ZMod.stdAddChar (-k)) * X : ℂ[X]) = G := by
    refine Finset.prod_nbij' (fun k => -k) (fun k => -k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simpa [Z] using hk
    · intro k hk; simpa [Z] using hk
    · intro k _; simp
    · intro k _; simp
    · intro k _; rfl
  have h3 : G = ∑ i ∈ range n, (X : ℂ[X]) ^ i := by
    have hZ : Z = univ.erase 0 := Finset.filter_ne' univ 0
    have hmul : (1 - X) * G = 1 - X ^ n := by
      rw [← prod_one_sub_stdAddChar, ← Finset.mul_prod_erase univ _ (mem_univ (0 : ZMod n)),
        ← hZ, AddChar.map_zero_eq_one, map_one, one_mul]
    apply mul_left_cancel₀ sb_one_sub_X_ne_zero
    rw [hmul, mul_comm, geom_sum_mul_neg]
  rw [h1]
  simp_rw [quadP_lamK]
  rw [Finset.prod_mul_distrib, h2, ← h3, sq]

theorem sum_dmult : ∑ μ : Lam n, dmult μ = n - 1 := by
  unfold dmult
  rw [Finset.sum_coe_sort (Lam n) (fun μ => (univ.filter fun k : ZMod n =>
      k ≠ 0 ∧ lamK k = μ).card)]
  have h := Finset.card_eq_sum_card_fiberwise (s := univ.filter fun k : ZMod n => k ≠ 0)
    (t := Lam n) (f := lamK) (fun k _ => lamK_mem_Lam k)
  simp only [Finset.filter_filter] at h
  rw [← h, Finset.filter_ne' univ 0, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
    ZMod.card]

/-- **Lemma S for the undirected cycle.** -/
theorem IsCycle.lemmaS {M : DFA α σ} {s t : α} {pos : σ → ZMod n} (hC : IsCycle M s t pos)
    {r : ℕ} (hr : r + 2 ≤ n) (f : α) (g : Fin r → α) :
    ∑ e ∈ boxH r (n - 1 - r), aC (n - 1 - r - ∑ i, e i) •
      (uRow M ℂ f ᵥ* chainU (M.letterMatrix ℂ s + M.letterMatrix ℂ t) M r g e) ∈
        genLt M s t r :=
  lemmaS_two (E := Eproj (M.letterMatrix ℂ s + M.letterMatrix ℂ t)) (lam := fun μ : Lam n => μ)
    (d := dmult) (fun _ k v hv => aeval_mem_genLt _ k v hv) hC.sum_Eproj hC.Eproj_mul
    hC.finrank_le theta_cycle sum_dmult hr f g

end Cycle

/-! ### The induction -/

section Induction

variable {M : DFA α σ} {s t : α}

/-- `L_r ⊥ [S]` in pairing form, controls relative to `s, t`. -/
def OrthT (M : DFA α σ) (s t : α) (S : Set σ) (r : ℕ) : Prop :=
  ∀ f w, ctrl2 s t w ≤ r → mu M S (f :: w) = mu M S w

omit [DecidableEq σ] in
theorem mu_congr {S : Set σ} {u u' : List α} (h : ∀ q, M.evalFrom q u = M.evalFrom q u') :
    mu M S u = mu M S u' := by
  unfold mu
  congr 1
  ext q
  simp [DFA.mem_wordPreimage, h q]

omit [DecidableEq σ] in
/-- Leftmost-control deletion: below level `r`, words with at most `r` controls keep `|S|`. -/
theorem mu_eq_ncard_of_prev (hinv : ∀ b, (b = s ∨ b = t) → ∀ q, M.step (M.step q b) b = q)
    {S : Set σ} {r : ℕ} (hprev : ∀ r' < r, OrthT M s t S r') (x : List α)
    (hx : ctrl2 s t x ≤ r) : mu M S x = S.ncard := by
  induction x with
  | nil => simp [mu]
  | cons b x ih =>
    simp only [ctrl2] at hx
    by_cases hb : b = s ∨ b = t
    · have hperm : M.IsPermutationLetter b :=
        Function.Involutive.bijective (f := fun q => M.step q b) (hinv b hb)
      rw [mu_cons_of_isPermutationLetter S hperm]
      exact ih (by rw [ite_eq_left hb] at hx; omega)
    · rw [ite_eq_right hb] at hx
      rw [hprev (ctrl2 s t x) (by omega) b x le_rfl]
      exact ih (by omega)

theorem genLt_orth {S : Set σ} {r : ℕ} (hprev : ∀ r' < r, OrthT M s t S r') :
    ∀ v ∈ genLt M s t r, v ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, w, hw, rfl⟩ := hx
    rw [uRow_wordMatrix_dotProduct, hprev (ctrl2 s t w) hw f w le_rfl, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

theorem pair_list_sum (S : Set σ) (f : α) (l : List (List α)) :
    (uRow M ℂ f ᵥ* (l.map (M.wordMatrix ℂ)).sum) ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) =
      (l.map fun w => ((mu M S (f :: w) : ℂ) - mu M S w)).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.map_cons, List.sum_cons, Matrix.vecMul_add, add_dotProduct, ih,
      uRow_wordMatrix_dotProduct, List.map_cons, List.sum_cons]

theorem finrank_Z_le :
    Module.finrank ℂ ↥(LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q)) ≤
      Fintype.card σ - 1 := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨p⟩⟩
  · have h0 : Module.finrank ℂ (σ → ℂ) = 0 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]
    have := Submodule.finrank_le
      (LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q))
    omega
  have hsurj : LinearMap.range (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨Pi.single p c, ?_⟩
    simp [LinearMap.sum_apply, Pi.single_apply]
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q)
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hrank
  omega

theorem ctrl2_take_le (w : List α) {p q : ℕ} (h : p ≤ q) :
    ctrl2 s t (w.take p) ≤ ctrl2 s t (w.take q) := by
  have := List.take_append_drop p (w.take q)
  rw [List.take_take, min_eq_left h] at this
  conv_rhs => rw [← this]
  rw [ctrl2_append]
  omega

/-- **Long words.** A word of length `L ≥ n − 1` pairs to zero if all shorter words with no more
controls do: its `L + 1` prefix rows are dependent in the `(n − 1)`-dimensional zero-sum space. -/
theorem pair_zero_of_long {S : Set σ} (f : α) (w : List α)
    (hL : Fintype.card σ - 1 ≤ w.length)
    (ih : ∀ w' : List α, ctrl2 s t w' ≤ ctrl2 s t w → w'.length < w.length →
      (uRow M ℂ f ᵥ* M.wordMatrix ℂ w') ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) = 0) :
    (uRow M ℂ f ᵥ* M.wordMatrix ℂ w) ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) = 0 := by
  classical
  set L := w.length with hLdef
  set Z := LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q)
  let x : Fin (L + 1) → σ → ℂ := fun i => uRow M ℂ f ᵥ* M.wordMatrix ℂ (w.take i)
  have hxZ : ∀ i, x i ∈ Z := fun i =>
    genLt_le_ker (M := M) (s := s) (t := t) (L + 1)
      (Submodule.subset_span ⟨f, w.take i, by
        have := ctrl2_le_length s t (w.take i)
        have := List.length_take_le i w
        omega, rfl⟩)
  let vec : Fin (L + 1) → Z := fun i => ⟨x i, hxZ i⟩
  have hdep : ¬ LinearIndependent ℂ vec := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    have : Module.finrank ℂ Z ≤ Fintype.card σ - 1 := finrank_Z_le
    simp only [Fintype.card_fin] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum0, p₀, hp₀⟩ := hdep
  let Pnz : Finset (Fin (L + 1)) := univ.filter fun p => c p ≠ 0
  obtain ⟨q, hqmem, hqmax⟩ := Finset.exists_max_image Pnz (fun p => p.val) ⟨p₀, by simp [Pnz, hp₀]⟩
  have hcq : c q ≠ 0 := (mem_filter.mp hqmem).2
  have hsumP : ∑ p ∈ Pnz, c p • x p = 0 := by
    have hval := congrArg Subtype.val hsum0
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] at hval
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun p => c p ≠ 0)] at hval
    have hrest : ∑ p ∈ univ.filter (fun p => ¬ c p ≠ 0), c p • x p = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [not_not.mp (mem_filter.mp hp).2, zero_smul]
    rw [hrest, add_zero] at hval
    exact hval
  have hxq : x q = ∑ p ∈ Pnz.erase q, (-(c p / c q)) • x p := by
    have hadd := Finset.add_sum_erase Pnz (fun p => c p • x p) hqmem
    rw [hsumP] at hadd
    have hcqx : c q • x q = - ∑ p ∈ Pnz.erase q, c p • x p := eq_neg_of_add_eq_zero_left hadd
    calc x q = (c q)⁻¹ • (c q • x q) := by rw [smul_smul, inv_mul_cancel₀ hcq, one_smul]
      _ = (c q)⁻¹ • (- ∑ p ∈ Pnz.erase q, c p • x p) := by rw [hcqx]
      _ = ∑ p ∈ Pnz.erase q, (-(c p / c q)) • x p := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, ← neg_smul, div_eq_inv_mul]
  have hlt : ∀ p ∈ Pnz.erase q, p.val < q.val := by
    intro p hp
    refine lt_of_le_of_ne (hqmax p (Finset.mem_of_mem_erase hp)) fun h => ?_
    exact Finset.ne_of_mem_erase hp (Fin.ext h)
  have hw : uRow M ℂ f ᵥ* M.wordMatrix ℂ w = x q ᵥ* M.wordMatrix ℂ (w.drop q) := by
    simp only [x, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append, List.take_append_drop]
  rw [hw, hxq, Matrix.sum_vecMul, sum_dotProduct]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Matrix.smul_vecMul, smul_dotProduct]
  have hpq := hlt p hp
  have hq := q.isLt
  simp only [x, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append]
  rw [ih _ ?_ ?_, smul_zero]
  · have h1 := ctrl2_take_le (s := s) (t := t) w (le_of_lt hpq)
    have h2 := List.take_append_drop q.val w
    have h3 : ctrl2 s t w = ctrl2 s t (w.take q) + ctrl2 s t (w.drop q) := by
      rw [← ctrl2_append, h2]
    rw [ctrl2_append]
    omega
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

/-- `a_j` as a natural number. -/
def aN (j : ℕ) : ℕ := if j = 0 then 1 else 2

theorem aC_eq (j : ℕ) : aC j = (aN j : ℂ) := by
  unfold aC aN
  split_ifs <;> simp

theorem list_deficit {S : Set σ} (f : α) (l : List (List α))
    (h : ∀ u ∈ l, mu M S (f :: u) ≤ S.ncard ∧ mu M S u = S.ncard) :
    (l.map fun u => ((mu M S (f :: u) : ℂ) - mu M S u)).sum =
      -(((l.map fun u => S.ncard - mu M S (f :: u)).sum : ℕ) : ℂ) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have hu := h u (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, ih fun v hv => h v (List.mem_cons_of_mem _ hv),
      List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_sub hu.1, hu.2]
    ring

/-- **Short words, via Lemma S.** -/
theorem IsCycle.mu_eq_of_short {n : ℕ} [NeZero n] {pos : σ → ZMod n} (hC : IsCycle M s t pos)
    {S : Set σ} (hshort : ∀ w : List α, w.length ≤ n → (M.wordPreimage w S).ncard ≤ S.ncard)
    {r : ℕ} (hprev : ∀ r' < r, OrthT M s t S r') (f : α) (w : List α) (hwr : ctrl2 s t w = r)
    (hwlen : w.length + 2 ≤ n) : mu M S (f :: w) = mu M S w := by
  obtain ⟨r', hr', g, e, w', hw', hev, hlen⟩ := exists_chainWords (M := M) hC.hinv w
  have hrr : r' = r := hr'.trans hwr
  subst hrr
  have hr2 : r' + 2 ≤ n := by have := ctrl2_le_length s t w; omega
  have hdel := mu_eq_ncard_of_prev hC.hinv hprev
  have hgood : ∀ e' ∈ boxH r' (n - 1 - r'), ∀ u ∈ chainWords s t r' g e',
      mu M S (f :: u) ≤ S.ncard ∧ mu M S u = S.ncard := by
    intro e' he' u hu
    have h1 := mem_chainWords hu
    have h2 : ∑ i, e' i ≤ n - 1 - r' := (Finset.mem_filter.mp he').2
    exact ⟨hshort (f :: u) (by simp only [List.length_cons]; omega), hdel u h1.1⟩
  have hpair := genLt_orth hprev _ (hC.lemmaS hr2 f g)
  rw [sum_dotProduct] at hpair
  simp_rw [smul_dotProduct, chainU_eq_sum_words hC.hinv, pair_list_sum] at hpair
  rw [Finset.sum_congr rfl fun e' he' => by rw [list_deficit f _ (hgood e' he'), aC_eq,
    smul_eq_mul, mul_neg, ← Nat.cast_mul]] at hpair
  rw [Finset.sum_neg_distrib, neg_eq_zero, ← Nat.cast_sum, Nat.cast_eq_zero,
    Finset.sum_eq_zero_iff] at hpair
  have hemem : e ∈ boxH r' (n - 1 - r') := by
    simp only [boxH, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i => ?_, by omega⟩
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have h0 := hpair e hemem
  rw [mul_eq_zero] at h0
  have hlist : ((chainWords s t r' g e).map fun u => S.ncard - mu M S (f :: u)).sum = 0 :=
    h0.resolve_left (by unfold aN; split_ifs <;> simp)
  have hw0 := List.sum_eq_zero_iff.mp hlist _ (List.mem_map_of_mem hw')
  have hgw := hgood e hemem w' hw'
  have hfw : mu M S (f :: w) = mu M S (f :: w') :=
    mu_congr fun q => by rw [DFA.evalFrom_cons, DFA.evalFrom_cons, hev]
  have hw : mu M S w = mu M S w' := mu_congr fun q => (hev q).symm
  rw [hfw, hw, hgw.2]
  omega

/-- **One level of the induction.** -/
theorem IsCycle.orth_level {n : ℕ} [NeZero n] {pos : σ → ZMod n} (hC : IsCycle M s t pos)
    (hn : Fintype.card σ = n) {S : Set σ}
    (hshort : ∀ w : List α, w.length ≤ n → (M.wordPreimage w S).ncard ≤ S.ncard)
    {r : ℕ} (hprev : ∀ r' < r, OrthT M s t S r') : OrthT M s t S r := by
  have key : ∀ L f w, ctrl2 s t w ≤ r → w.length = L →
      (uRow M ℂ f ᵥ* M.wordMatrix ℂ w) ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) = 0 := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      intro f w hw hL
      by_cases hlt : ctrl2 s t w < r
      · rw [uRow_wordMatrix_dotProduct, hprev _ hlt f w le_rfl, sub_self]
      by_cases hsh : w.length + 2 ≤ n
      · rw [uRow_wordMatrix_dotProduct,
          hC.mu_eq_of_short hshort hprev f w (by omega) hsh, sub_self]
      · exact pair_zero_of_long f w (by omega) fun w' hc hl =>
          ih w'.length (hL ▸ hl) f w' (hc.trans hw) rfl
  intro f w hw
  have := key _ f w hw rfl
  rw [uRow_wordMatrix_dotProduct, sub_eq_zero] at this
  exact_mod_cast this

/-- **The undirected Dubuc extension lemma.** Let `s, t` be letters acting as involutions such
that every state `q` has `s`- and `t`-neighbours `pos q + 1` and `pos q − 1` (in some order), for
a bijection `pos` of the states with `ZMod n`. Then every nonempty proper set of states of a
synchronizing automaton extends within `n` letters. The other letters are arbitrary. -/
theorem IsCycle.extension {n : ℕ} {pos : σ → ZMod n} (hC : IsCycle M s t pos)
    (hn : Fintype.card σ = n) (hM : M.IsSynchronizing) {S : Set σ} (hS0 : S.Nonempty)
    (hS1 : S ≠ Set.univ) :
    ∃ w : List α, w.length ≤ n ∧ S.ncard < (M.wordPreimage w S).ncard := by
  subst hn
  have : Nonempty σ := ⟨hS0.some⟩
  have : NeZero (Fintype.card σ) := ⟨Fintype.card_ne_zero⟩
  by_contra hcon
  have hcon' : ∀ w : List α, w.length ≤ Fintype.card σ →
      (M.wordPreimage w S).ncard ≤ S.ncard :=
    fun w hw => not_lt.1 fun h => hcon ⟨w, hw, h⟩
  have horth : ∀ r, OrthT M s t S r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih => exact hC.orth_level rfl hcon' ih
  have hconst : ∀ w, mu M S w = S.ncard := by
    intro w
    induction w with
    | nil => simp [mu]
    | cons f w ih => rw [horth _ f w le_rfl, ih]
  have hlt : S.ncard < Fintype.card σ := by
    have := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hS1)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at this
  have hpos : 0 < S.ncard := (Set.ncard_pos).mpr hS0
  obtain ⟨z, q0, hz⟩ := hM
  have h1 := hconst z
  unfold mu at h1
  by_cases hq : q0 ∈ S
  · have hfull : M.wordPreimage z S = Set.univ := by
      ext x
      simp [DFA.mem_wordPreimage, hz, hq]
    rw [hfull, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
    omega
  · have hemp : M.wordPreimage z S = ∅ := by
      ext x
      simp [DFA.mem_wordPreimage, hz, hq]
    rw [hemp, Set.ncard_empty] at h1
    omega

/-- **The undirected Dubuc theorem.** Under the hypotheses of `IsCycle.extension`, a
synchronizing automaton with `n` states has a reset word of length at most `(n − 1)²`. -/
theorem IsCycle.reset_bound {n : ℕ} {pos : σ → ZMod n} (hC : IsCycle M s t pos)
    (hn : Fintype.card σ = n) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  subst hn
  obtain ⟨w, hw, hlen⟩ := reset_bound_of_extension M hM (Fintype.card σ) fun S h0 h1 =>
    hC.extension rfl hM h0 h1
  by_cases hn : Fintype.card σ ≤ 1
  · obtain ⟨w0, p0, hp0⟩ := hM
    exact ⟨[], ⟨p0, fun q => Fintype.card_le_one_iff.1 hn q p0⟩, by simp⟩
  refine ⟨w, hw, hlen.trans (le_of_eq ?_)⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card σ = k + 2 := ⟨Fintype.card σ - 2, by omega⟩
  rw [hk, show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
  ring

end Induction

/-! ### The dihedral form -/

section Dihedral

open DihedralGroup

/-- `i ↦ 2 i`, `ZMod m → ZMod (2 m)`. -/
noncomputable def emb2 (m : ℕ) : ZMod m →+ ZMod (2 * m) :=
  ZMod.lift m ⟨zmultiplesHom (ZMod (2 * m)) 2, by
    have h := ZMod.natCast_self (2 * m)
    push_cast at h
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul]
    linear_combination h⟩

theorem emb2_intCast (m : ℕ) (k : ℤ) : emb2 m (k : ZMod m) = 2 * (k : ZMod (2 * m)) := by
  rw [emb2, ZMod.lift_coe]
  simp [zmultiplesHom_apply, zsmul_eq_mul, mul_comm]

theorem emb2_injective (m : ℕ) : Function.Injective (emb2 m) := by
  rw [injective_iff_map_eq_zero]
  intro i hi
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  rw [emb2_intCast, show (2 : ZMod (2 * m)) * (k : ZMod (2 * m)) = ((2 * k : ℤ) : ZMod (2 * m))
    by push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hi
  exact Int.dvd_of_mul_dvd_mul_left (by norm_num) hi

theorem emb2_ne_one_sub (m : ℕ) (i j : ZMod m) : emb2 m i ≠ 1 - emb2 m j := by
  intro h
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective j
  rw [emb2_intCast, emb2_intCast, ← sub_eq_zero,
    show (2 : ZMod (2 * m)) * (a : ZMod (2 * m)) - (1 - 2 * (b : ZMod (2 * m))) =
      ((2 * a - 1 + 2 * b : ℤ) : ZMod (2 * m)) by push_cast; ring,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨c, hc⟩ := h
  push_cast at hc
  have : 2 * a - 1 + 2 * b = 2 * ((m : ℤ) * c) := by rw [hc]; ring
  omega

/-- Positions on the Cayley cycle of `DihedralGroup m` with respect to `sr 0, sr 1`:
`r i ↦ 2 i`, `sr j ↦ 1 − 2 j`. -/
noncomputable def dpos (m : ℕ) : DihedralGroup m → ZMod (2 * m)
  | r i => emb2 m i
  | sr j => 1 - emb2 m j

theorem dpos_injective (m : ℕ) : Function.Injective (dpos m) := by
  rintro (i | i) (j | j) h
  · exact congrArg r (emb2_injective m h)
  · exact absurd h (emb2_ne_one_sub m i j)
  · exact absurd h.symm (emb2_ne_one_sub m j i)
  · exact congrArg sr (emb2_injective m (sub_right_injective h))

theorem isCycle_dihedral {m : ℕ} {β : Type*} {M : DFA β (DihedralGroup m)} {cs ct : β}
    (hs : ∀ x, M.step x cs = x * sr 0) (ht : ∀ x, M.step x ct = x * sr 1) :
    IsCycle M cs ct (dpos m) where
  inj := dpos_injective m
  invs q := by rw [hs, hs, mul_assoc, sr_mul_sr, sub_self, ← one_def, mul_one]
  invt q := by rw [ht, ht, mul_assoc, sr_mul_sr, sub_self, ← one_def, mul_one]
  adj q := by
    have h1 : emb2 m 1 = 2 := by
      rw [show (1 : ZMod m) = ((1 : ℤ) : ZMod m) by simp, emb2_intCast]
      simp
    rcases q with i | j
    · left
      rw [hs, ht, r_mul_sr, r_mul_sr]
      simp only [dpos, map_sub, map_zero, h1]
      constructor <;> ring
    · right
      rw [hs, ht, sr_mul_sr, sr_mul_sr]
      simp only [dpos, map_sub, map_zero, h1]
      constructor <;> ring

/-- **Undirected Dubuc for `DihedralGroup m`.** A synchronizing automaton on `DihedralGroup m`
with letters acting as the right translations by `sr 0` and `sr 1` has a reset word of length at
most `(n − 1)²`, `n = 2 m`. The other letters are arbitrary. -/
theorem dihedral_reset_bound {m : ℕ} [NeZero m] {β : Type*} [DecidableEq β]
    (M : DFA β (DihedralGroup m)) (hM : M.IsSynchronizing) {cs ct : β}
    (hs : ∀ x, M.step x cs = x * sr 0) (ht : ∀ x, M.step x ct = x * sr 1) :
    ∃ w : List β, M.IsSynchronizingWord w ∧
      w.length ≤ (Fintype.card (DihedralGroup m) - 1) ^ 2 :=
  (isCycle_dihedral hs ht).reset_bound DihedralGroup.card hM

end Dihedral

end Cerny.Multiscale.Undirected
