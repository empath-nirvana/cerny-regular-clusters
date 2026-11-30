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

public import Mathlib
public import Cerny.DFA.Classes
public import Cerny.DFA.Matrix
public import Cerny.DFA.Augmentation

@[expose] public section

/-!
# Core preliminaries: pairing, controls, the filtration, long words, extension

Generic over the state type `σ`; no group structure. `M` is a DFA, `D` a finite set of letters
(the *free* letters), and every other letter is a *control*.

* `uRow M f = 𝟙 P_f − 𝟙` and `μ(w) = |S w⁻¹|` satisfy `u_f P_w [S]ᵀ = μ(f w) − μ(w)`
  (`uRow_wordMatrix_dotProduct`).
* `ctrlD D w` counts controls; `genD M D r = span {u_f P_w : ctrlD w < r}` is the filtration,
  inside `DFA.zeroSum ℂ σ` (`genD_le_zeroSum`).
* `Orth M D S r`: `μ(f w) = μ(w)` whenever `w` has at most `r` controls, i.e. `genD (r + 1) ⊥ [S]`
  (`genD_orth`).
* `asm gs i j ls = l_0 g_i l_1 ⋯ g_{i+j−1} l_j`; every word has this shape with free segments
  (`exists_asm`).
* `pair_zero_of_long`: a word of length `≥ n − 1` pairs to zero if all shorter words with no more
  controls do (dependence of `n` prefix rows in the `(n − 1)`-dimensional zero-sum space).
* `reset_bound_of_extension`, `sq_reset_bound_of_extension`: the extension method.
-/

namespace Cerny.Core

open Matrix

/-! ### Pairing -/

section Pairing

variable {α σ : Type*} (M : DFA α σ)

/-- The row `u_f = 𝟙 P_f − 𝟙`. -/
def uRow [Fintype σ] [DecidableEq σ] (R : Type*) [Ring R] (f : α) : σ → R :=
  (fun _ => (1 : R)) ᵥ* M.letterMatrix R f - fun _ => 1

/-- `μ(w) = |S w⁻¹|`. -/
noncomputable def mu (S : Set σ) (w : List α) : ℕ := (M.wordPreimage w S).ncard

/-- `u_f P_w [S]ᵀ = μ(f w) − μ(w)`. -/
theorem uRow_wordMatrix_dotProduct [Fintype σ] [DecidableEq σ] (K : Type*) [Field K]
    (S : Set σ) (f : α) (w : List α) :
    (uRow M K f ᵥ* M.wordMatrix K w) ⬝ᵥ S.indicator (fun _ => (1 : K)) =
      (mu M S (f :: w) : K) - mu M S w := by
  unfold uRow mu
  rw [Matrix.sub_vecMul, sub_dotProduct, Matrix.vecMul_vecMul, ← DFA.wordMatrix_cons]
  have h1 := M.one_vecMul_wordMatrix_dotProduct (R := K) (f :: w) S
  have h2 := M.one_vecMul_wordMatrix_dotProduct (R := K) w S
  rw [Pi.one_def] at h1 h2
  rw [h1, h2]

/-- A permutation letter does not change `μ`. -/
theorem mu_cons_of_isPermutationLetter (S : Set σ) {f : α} (hf : M.IsPermutationLetter f)
    (w : List α) : mu M S (f :: w) = mu M S w := by
  unfold mu
  rw [DFA.wordPreimage_cons]
  have hinj : Function.Injective fun q => M.evalFrom q [f] := by
    intro x y hxy
    exact hf.1 (by simpa using hxy)
  have hsurj : Function.Surjective fun q => M.evalFrom q [f] := by
    intro y
    obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨x, by simpa using hx⟩
  exact Set.ncard_preimage_of_injective_subset_range hinj
    (by rw [hsurj.range_eq]; exact Set.subset_univ _)

end Pairing

/-! ### Controls and the filtration -/

section Ctrl

variable {α σ : Type*} [DecidableEq α]

/-- The number of controls (letters outside `D`) in a word. -/
def ctrlD (D : Finset α) : List α → ℕ
  | [] => 0
  | b :: w => (if b ∈ D then 0 else 1) + ctrlD D w

theorem ctrlD_append (D : Finset α) (u v : List α) :
    ctrlD D (u ++ v) = ctrlD D u + ctrlD D v := by
  induction u with
  | nil => simp [ctrlD]
  | cons b u ih => simp only [List.cons_append, ctrlD, ih]; omega

theorem ctrlD_le_length (D : Finset α) (w : List α) : ctrlD D w ≤ w.length := by
  induction w with
  | nil => simp [ctrlD]
  | cons b w ih => simp only [ctrlD, List.length_cons]; split_ifs <;> omega

theorem ctrlD_take_le {D : Finset α} (w : List α) {p q : ℕ} (h : p ≤ q) :
    ctrlD D (w.take p) ≤ ctrlD D (w.take q) := by
  have := List.take_append_drop p (w.take q)
  rw [List.take_take, min_eq_left h] at this
  conv_rhs => rw [← this]
  rw [ctrlD_append]
  omega

theorem ctrlD_of_forall_mem {D : Finset α} {l : List α} (hl : ∀ a ∈ l, a ∈ D) :
    ctrlD D l = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [ctrlD, ite_eq_left (hl b (List.mem_cons_self ..)),
      ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))]

variable [Fintype σ] [DecidableEq σ]

/-- `genD r = span {u_f P_w : ctrlD w < r}`; `genD 0 = 0`. -/
def genD (M : DFA α σ) (D : Finset α) (r : ℕ) : Submodule ℂ (σ → ℂ) :=
  Submodule.span ℂ {v | ∃ f w, ctrlD D w < r ∧ v = uRow M ℂ f ᵥ* M.wordMatrix ℂ w}

variable {M : DFA α σ} {D : Finset α}

theorem genD_mono : Monotone (genD M D) := by
  intro r r' h
  apply Submodule.span_mono
  rintro _ ⟨f, w, hw, rfl⟩
  exact ⟨f, w, by omega, rfl⟩

theorem uRow_mem_genD (f : α) : uRow M ℂ f ∈ genD M D 1 :=
  Submodule.subset_span ⟨f, [], by simp [ctrlD], by simp⟩

theorem vecMul_letter_mem_genD' (b : α) {r : ℕ} {v : σ → ℂ} (hv : v ∈ genD M D r) :
    v ᵥ* M.letterMatrix ℂ b ∈ genD M D (r + if b ∈ D then 0 else 1) := by
  have hle : (genD M D r).map (Matrix.vecMulLinear (M.letterMatrix ℂ b)) ≤
      genD M D (r + if b ∈ D then 0 else 1) := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨f, w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ⟨f, w ++ [b], ?_, ?_⟩
    · rw [ctrlD_append]
      simp only [ctrlD]
      split_ifs <;> omega
    · simp [DFA.wordMatrix_append, DFA.wordMatrix_cons, Matrix.vecMul_vecMul]
  exact hle ⟨v, hv, rfl⟩

theorem vecMul_letter_mem_genD (b : α) {r : ℕ} {v : σ → ℂ} (hv : v ∈ genD M D r) :
    v ᵥ* M.letterMatrix ℂ b ∈ genD M D (r + 1) :=
  genD_mono (by split_ifs <;> omega) (vecMul_letter_mem_genD' b hv)

theorem vecMul_free_mem_genD {b : α} (hb : b ∈ D) {r : ℕ} {v : σ → ℂ}
    (hv : v ∈ genD M D r) : v ᵥ* M.letterMatrix ℂ b ∈ genD M D r := by
  have := vecMul_letter_mem_genD' b hv
  rwa [ite_eq_left hb, add_zero] at this

omit [DecidableEq α] in
theorem uRow_wordMatrix_mem_zeroSum (f : α) (w : List α) :
    uRow M ℂ f ᵥ* M.wordMatrix ℂ w ∈ DFA.zeroSum ℂ σ := by
  have hrow : ∀ (P : Matrix σ σ ℂ) (v : σ → ℂ), (∀ x, ∑ y, P x y = 1) →
      ∑ y, (v ᵥ* P) y = ∑ x, v x := by
    intro P v hP
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hP]
  have hw : ∀ x, ∑ y, M.wordMatrix ℂ w x y = 1 := fun x => by simp [DFA.wordMatrix_apply]
  have hf : ∀ x, ∑ y, M.letterMatrix ℂ f x y = 1 := fun x => by simp [DFA.letterMatrix_apply]
  rw [DFA.mem_zeroSum, hrow _ _ hw]
  simp only [uRow, Pi.sub_apply, Finset.sum_sub_distrib]
  rw [hrow _ _ hf]
  simp

/-- `genD r ⊆ Z`. -/
theorem genD_le_zeroSum (r : ℕ) : genD M D r ≤ DFA.zeroSum ℂ σ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, w, -, rfl⟩
  exact uRow_wordMatrix_mem_zeroSum f w

end Ctrl

theorem finrank_zeroSum_le {σ : Type*} [Fintype σ] :
    Module.finrank ℂ (DFA.zeroSum ℂ σ) ≤ Fintype.card σ - 1 := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have h0 : Module.finrank ℂ (σ → ℂ) = 0 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]
    have := Submodule.finrank_le (DFA.zeroSum ℂ σ)
    omega
  · exact (DFA.finrank_zeroSum ℂ).le

/-! ### Words as free segments separated by controls -/

section Words

variable {α : Type*}

/-- Shift the control sequence. -/
def consN (b : α) (gs : ℕ → α) : ℕ → α
  | 0 => b
  | k + 1 => gs k

/-- The word `l_0 g_i l_1 g_{i+1} ⋯ g_{i+j−1} l_j`. -/
def asm (gs : ℕ → α) : (i j : ℕ) → (Fin (j + 1) → List α) → List α
  | _, 0, ls => ls 0
  | i, j + 1, ls => ls 0 ++ gs i :: asm gs (i + 1) j (Fin.tail ls)

theorem asm_consN (b : α) (gs : ℕ → α) :
    ∀ (i j : ℕ) (ls : Fin (j + 1) → List α), asm (consN b gs) (i + 1) j ls = asm gs i j ls
  | _, 0, _ => rfl
  | i, j + 1, ls => by
    simp only [asm]
    rw [asm_consN b gs (i + 1) j]
    rfl

theorem asm_update_zero (gs : ℕ → α) (b : α) :
    ∀ (i j : ℕ) (ls : Fin (j + 1) → List α),
      asm gs i j (Function.update ls 0 (b :: ls 0)) = b :: asm gs i j ls
  | _, 0, ls => by simp [asm]
  | i, j + 1, ls => by simp [asm, Fin.tail_update_zero]

theorem length_asm (gs : ℕ → α) :
    ∀ (i j : ℕ) (ls : Fin (j + 1) → List α), (asm gs i j ls).length = j + ∑ k, (ls k).length
  | _, 0, ls => by simp [asm]
  | i, j + 1, ls => by
    simp only [asm, List.length_append, List.length_cons, length_asm gs (i + 1) j,
      Fin.sum_univ_succ, Fin.tail]
    ring

variable [DecidableEq α] {D : Finset α}

theorem ctrlD_asm (gs : ℕ → α) :
    ∀ (i j : ℕ) (ls : Fin (j + 1) → List α), (∀ k, ∀ a ∈ ls k, a ∈ D) →
      ctrlD D (asm gs i j ls) ≤ j
  | _, 0, ls, h => by simp [asm, ctrlD_of_forall_mem (h 0)]
  | i, j + 1, ls, h => by
    have := ctrlD_asm gs (i + 1) j (Fin.tail ls) (fun k => h k.succ)
    simp only [asm, ctrlD_append, ctrlD, ctrlD_of_forall_mem (h 0)]
    split_ifs <;> omega

/-- Every word is `l_0 g_0 l_1 ⋯ g_{r−1} l_r` with `l_k` over `D` and `r = ctrlD D w`. -/
theorem exists_asm (d : α) (w : List α) :
    ∃ r, r = ctrlD D w ∧ ∃ (gs : ℕ → α) (ls : Fin (r + 1) → List α),
      (∀ k, ∀ a ∈ ls k, a ∈ D) ∧ asm gs 0 r ls = w := by
  induction w with
  | nil => exact ⟨0, rfl, fun _ => d, fun _ => [], fun k => by simp, rfl⟩
  | cons b w ih =>
    obtain ⟨r, hr, gs, ls, hls, hw⟩ := ih
    by_cases hb : b ∈ D
    · refine ⟨r, by simp [ctrlD, hb, hr], gs, Function.update ls 0 (b :: ls 0), fun k => ?_,
        by rw [asm_update_zero, hw]⟩
      by_cases hk : k = 0
      · subst hk
        simp only [Function.update_self]
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hb
        · exact hls 0 a ha
      · simp only [Function.update_of_ne hk]
        exact hls k
    · refine ⟨r + 1, by simp [ctrlD, hb, hr]; omega, consN b gs, Fin.cons [] ls,
        fun k => ?_, ?_⟩
      · refine Fin.cases ?_ (fun k => ?_) k
        · simp
        · simpa using hls k
      · simp only [asm, Fin.cons_zero, Fin.tail_cons, List.nil_append]
        rw [show (1 : ℕ) = 0 + 1 from rfl, asm_consN, hw]
        rfl

end Words

/-! ### Orthogonality levels and long words -/

section Orth

variable {α σ : Type*} [DecidableEq α] {M : DFA α σ} {D : Finset α}

/-- `genD (r + 1) ⊥ [S]` in pairing form. -/
def Orth (M : DFA α σ) (D : Finset α) (S : Set σ) (r : ℕ) : Prop :=
  ∀ f w, ctrlD D w ≤ r → mu M S (f :: w) = mu M S w

/-- Leftmost-control deletion: a word with `≤ r` controls keeps `|S|` once all lower levels
are orthogonal. -/
theorem mu_eq_ncard_of_prev (hD : ∀ a ∈ D, M.IsPermutationLetter a) {S : Set σ} {r : ℕ}
    (hprev : ∀ r' < r, Orth M D S r') (x : List α) (hx : ctrlD D x ≤ r) :
    mu M S x = S.ncard := by
  induction x with
  | nil => simp [mu]
  | cons b x ih =>
    simp only [ctrlD] at hx
    by_cases hb : b ∈ D
    · rw [mu_cons_of_isPermutationLetter M S (hD b hb)]
      exact ih (by rw [ite_eq_left hb] at hx; omega)
    · rw [ite_eq_right hb] at hx
      rw [hprev (ctrlD D x) (by omega) b x le_rfl]
      exact ih (by omega)

variable [Fintype σ] [DecidableEq σ]

theorem genD_orth {S : Set σ} {r : ℕ} (hprev : ∀ r' < r, Orth M D S r') :
    ∀ v ∈ genD M D r, v ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, w, hw, rfl⟩ := hx
    rw [uRow_wordMatrix_dotProduct, hprev (ctrlD D w) hw f w le_rfl, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- **Long words.** A word of length `L ≥ n − 1` pairs to zero if all shorter words with no more
controls do: its `L + 1` prefix rows are dependent in the `(n − 1)`-dimensional zero-sum space, so
the last nonzero coefficient expresses one prefix row through earlier ones. -/
theorem pair_zero_of_long {S : Set σ} (f : α) (w : List α)
    (hL : Fintype.card σ - 1 ≤ w.length)
    (ih : ∀ w' : List α, ctrlD D w' ≤ ctrlD D w → w'.length < w.length →
      (uRow M ℂ f ᵥ* M.wordMatrix ℂ w') ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) = 0) :
    (uRow M ℂ f ᵥ* M.wordMatrix ℂ w) ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) = 0 := by
  classical
  set L := w.length with hLdef
  let x : Fin (L + 1) → σ → ℂ := fun i => uRow M ℂ f ᵥ* M.wordMatrix ℂ (w.take i)
  let vec : Fin (L + 1) → DFA.zeroSum ℂ σ := fun i => ⟨x i, uRow_wordMatrix_mem_zeroSum f _⟩
  have hdep : ¬ LinearIndependent ℂ vec := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    have := finrank_zeroSum_le (σ := σ)
    simp only [Fintype.card_fin] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum0, p₀, hp₀⟩ := hdep
  let Pnz : Finset (Fin (L + 1)) := Finset.univ.filter fun p => c p ≠ 0
  obtain ⟨q, hqmem, hqmax⟩ :=
    Finset.exists_max_image Pnz (fun p => p.val) ⟨p₀, by simp [Pnz, hp₀]⟩
  have hcq : c q ≠ 0 := (Finset.mem_filter.mp hqmem).2
  have hsumP : ∑ p ∈ Pnz, c p • x p = 0 := by
    have hval := congrArg Subtype.val hsum0
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] at hval
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => c p ≠ 0)] at hval
    have hrest : ∑ p ∈ Finset.univ.filter (fun p => ¬ c p ≠ 0), c p • x p = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [not_not.mp (Finset.mem_filter.mp hp).2, zero_smul]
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
  · have h1 := ctrlD_take_le (D := D) w (le_of_lt hpq)
    have h2 := List.take_append_drop q.val w
    have h3 : ctrlD D w = ctrlD D (w.take q) + ctrlD D (w.drop q) := by
      rw [← ctrlD_append, h2]
    rw [ctrlD_append]
    omega
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

end Orth

/-! ### The extension method -/

section ExtensionMethod

variable {α σ : Type*} [Fintype σ]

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
            ≤ (Fintype.card σ - (M.wordPreimage v P).ncard) * L + L :=
              Nat.add_le_add hul hvl
          _ = (Fintype.card σ - (M.wordPreimage v P).ncard + 1) * L := by ring
          _ ≤ d * L := Nat.mul_le_mul_right _ h1

/-- **Extension method.** If every nonempty proper set of states extends within `L` letters,
a synchronizing DFA with `n` states has a reset word of length at most `1 + (n - 2) L`. -/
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

/-- Extension within `n` letters gives the Černý bound `(n − 1)²`. -/
theorem sq_reset_bound_of_extension (M : DFA α σ) (hM : M.IsSynchronizing)
    (hext : ∀ S : Set σ, S.Nonempty → S ≠ Set.univ →
      ∃ w : List α, w.length ≤ Fintype.card σ ∧ S.ncard < (M.wordPreimage w S).ncard) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := reset_bound_of_extension M hM (Fintype.card σ) hext
  by_cases hn : Fintype.card σ ≤ 1
  · obtain ⟨w0, p0, hp0⟩ := hM
    exact ⟨[], ⟨p0, fun q => Fintype.card_le_one_iff.1 hn q p0⟩, by simp⟩
  refine ⟨w, hw, hlen.trans (le_of_eq ?_)⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card σ = k + 2 := ⟨Fintype.card σ - 2, by omega⟩
  rw [hk, show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
  ring

end ExtensionMethod

/-- Sums over `Fin (n + 1) → J` split off the first coordinate. -/
theorem sum_pi_succ {J β : Type*} [Fintype J] [AddCommMonoid β] (n : ℕ)
    (F : (Fin (n + 1) → J) → β) :
    ∑ k, F k = ∑ a, ∑ k' : Fin n → J, F (Fin.cons a k') := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => J).sum_comp, Fintype.sum_prod_type]
  rfl

end Cerny.Core
