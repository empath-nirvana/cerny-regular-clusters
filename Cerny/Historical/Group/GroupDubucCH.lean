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

public import Cerny.Historical.Group.GroupDubuc

@[expose] public section

/-!
# Every finite group is a Černý group: the Cayley–Hamilton route

An alternate proof of `GroupDubuc.cerny_of_translations` (`cerny_of_translations_CH`, same
statement). The induction of `GroupDubuc.lean` is kept; only the short-word step changes
(`mu_eq_of_short_CH` in place of `GroupDubuc.mu_eq_of_short`). Nothing
here uses the filtered Cayley–Hamilton machinery there (`lemmaS_*`, `exists_flag`,
`exists_factor`, `charpoly_eq_mul_mapQ`, `Top`, `Ufl`, `chiZ`, `charpoly_Amat`, `K_cast`).

## Structure

* **Cayley–Hamilton on `Z` over a commutative ring.** For `P` with constant row sums, `red o P`
  is the matrix of `v ↦ v P` on the zero-sum rows in the basis `e_i − e_o`. Ordinary
  Cayley–Hamilton for `red o P` gives `Σ_j c_j u P^j = 0` for every zero-sum row `u`
  (`cayley_hamilton_Z`). A block-triangular change of basis gives
  `χ_P = (X − s) χ_{red o P}` (`charpoly_eq_mul_red`).
* **The pencil.** `M(t) = A + tB` over `ℂ[t]`, with `A = Σ_{a ∈ Dl} P_a` and `B` the sum of
  the controls' matrices. `cM m k = [t^k] M(t)^m` satisfies the obvious recursion. The `t^r`
  coefficient of Cayley–Hamilton for `red 1 M(t)` reads
  `Σ_j Σ_{a + b = r} [t^a] c_j · u [t^b] M(t)^j = 0` (`coeff_cayley_hamilton`), and
  `[t^0] c_j = κ_j`, the charpoly coefficients of `red 1 A` (`coeff_zero_charpoly_red`).
* **Levels.** Terms with `a ≥ 1` are rows with `< r` controls (`vecMul_cM_mem_genD`), which pair
  to `0` by the induction hypothesis. The `a = 0` part expands into the Cayley-walk kernel:
  `Σ_x K_r(x) · φ(u P_{x_0} B ⋯ B P_{x_r}) = 0` (`cM_expand`, `K_cast_red`), and each `B`
  expands over control sequences (`chainP_sum`). Every term is `≤ 0`, so all vanish
  (`mu_eq_of_short_CH`). The rest (`orth_level_CH`, `extension_CH`, `reset_bound_CH`) is
  `GroupDubuc.lean` verbatim.
-/

set_option linter.unusedSectionVars false

namespace Cerny.Multiscale.GroupDubucCH

open Polynomial Matrix


/-! ### The pencil `M(t) = A + t B` and its coefficient matrices -/

section Pencil

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (A B : Matrix σ σ ℂ)

/-- `M(t) = A + t B` over `ℂ[t]`. -/
noncomputable def Mt : Matrix σ σ ℂ[X] := Matrix.of fun i j => C (A i j) + X * C (B i j)

/-- `[t^k] M(t)^m`. -/
noncomputable def cM (m k : ℕ) : Matrix σ σ ℂ := Matrix.of fun i j => ((Mt A B ^ m) i j).coeff k

theorem cM_zero_zero : cM A B 0 0 = 1 := by
  ext i j
  simp [cM, Matrix.one_apply, apply_ite (fun p : ℂ[X] => p.coeff 0)]

theorem cM_zero_succ (k : ℕ) : cM A B 0 (k + 1) = 0 := by
  ext i j
  simp [cM, Matrix.one_apply, apply_ite (fun p : ℂ[X] => p.coeff (k + 1)), coeff_one]

theorem coeff_Mt_mul (Y : Matrix σ σ ℂ[X]) (i j : σ) (k : ℕ) :
    ((Mt A B * Y) i j).coeff k = (A * Matrix.of fun i j => (Y i j).coeff k) i j +
      if k = 0 then 0 else (B * Matrix.of fun i j => (Y i j).coeff (k - 1)) i j := by
  simp only [Matrix.mul_apply, Mt, Matrix.of_apply, add_mul, mul_assoc, finsetSum_coeff,
    coeff_add, coeff_C_mul, Finset.sum_add_distrib]
  congr 1
  rcases k with _ | k
  · simp
  · simp [coeff_X_mul, coeff_C_mul]

theorem cM_succ_zero (m : ℕ) : cM A B (m + 1) 0 = A * cM A B m 0 := by
  ext i j
  simp only [cM, Matrix.of_apply, pow_succ', coeff_Mt_mul, ↓reduceIte, add_zero]

theorem cM_succ_succ (m k : ℕ) :
    cM A B (m + 1) (k + 1) = A * cM A B m (k + 1) + B * cM A B m k := by
  ext i j
  simp only [cM, Matrix.of_apply, pow_succ', coeff_Mt_mul, Nat.succ_ne_zero, ite_false,
    Nat.add_sub_cancel, Matrix.add_apply]

theorem coeff_vecMul_Mt_pow (v : σ → ℂ) (m k : ℕ) (q : σ) :
    (((fun x => C (v x)) ᵥ* Mt A B ^ m) q).coeff k = (v ᵥ* cM A B m k) q := by
  simp [vecMul, dotProduct, coeff_C_mul, cM]

variable {A B}

theorem Mt_rowsum {a b : ℂ} (hA : ∀ x, ∑ y, A x y = a) (hB : ∀ x, ∑ y, B x y = b) (x : σ) :
    ∑ y, Mt A B x y = C a + X * C b := by
  simp only [Mt, Matrix.of_apply, Finset.sum_add_distrib, ← map_sum, ← Finset.mul_sum, hA, hB]

/-- **`[t^r]` of Cayley–Hamilton on `Z`.** With `κ_j = [t^0] c_j(t)` the coefficients of the
charpoly of `A` on `Z`: `Σ_j Σ_{a + b = r} [t^a] c_j(t) · v [t^b] M(t)^j = 0`. -/
theorem coeff_cayley_hamilton (o : σ) {a b : ℂ} (hA : ∀ x, ∑ y, A x y = a)
    (hB : ∀ x, ∑ y, B x y = b) {v : σ → ℂ} (hv : ∑ x, v x = 0) (r : ℕ) (q : σ) :
    ∑ j ∈ Finset.range (Fintype.card σ - 1 + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
      ((red o (Mt A B)).charpoly.coeff j).coeff p.1 * (v ᵥ* cM A B j p.2) q = 0 := by
  have hv' : ∑ x, C (v x) = 0 := by rw [← map_sum, hv, map_zero]
  have h := congrArg (fun y => (y q).coeff r) (cayley_hamilton_Z (o := o) (Mt_rowsum hA hB) hv')
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finsetSum_coeff, coeff_mul,
    Pi.zero_apply, coeff_zero, coeff_vecMul_Mt_pow] at h
  rw [charpoly_natDegree_eq_dim, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h
  exact h

theorem coeff_zero_charpoly_red (o : σ) (j : ℕ) :
    ((red o (Mt A B)).charpoly.coeff j).coeff 0 = (red o A).charpoly.coeff j := by
  have h : (red o (Mt A B)).map (Polynomial.evalRingHom 0) = red o A := by
    ext i k
    simp [red, Mt]
  rw [← h, charpoly_map, coeff_map, coe_evalRingHom, coeff_zero_eq_eval_zero]

end Pencil

/-! ### The group setting -/

section Group

open GroupDubuc CayleyWalk

variable {G α : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq α]
  {M : DFA α G} {Dl : Finset α} {φ : α → G}

/-- `v [t^j] M(t)^m = Σ_x cw_m(x) · v P_{x_0} B P_{x_1} ⋯ B P_{x_j}`. -/
theorem cM_expand (w : G → ℕ) {A : Matrix G G ℂ} (hA : A = ∑ g, (w g : ℂ) • tmat g)
    (B : Matrix G G ℂ) (m : ℕ) : ∀ (i j : ℕ) (v : G → ℂ),
    v ᵥ* cM A B m j = ∑ x : Fin (j + 1) → G, (cw w m j x : ℂ) • (v ᵥ* chainP (fun _ => B) i j x) := by
  induction m with
  | zero =>
    intro i j v
    cases j with
    | zero =>
      rw [cM_zero_zero, vecMul_one, Cerny.Circulant.TwoFree.sum_pi_succ (J := G) (β := G → ℂ) 0,
        Finset.sum_eq_single (1 : G)]
      · rw [Fintype.sum_unique]
        simp [cw, R, chainP, tmat_one]
      · intro a _ ha
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [cw, R, Ne.symm ha]
      · simp
    | succ j =>
      rw [cM_zero_succ, vecMul_zero]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [cw, PowerSeries.coeff_X_pow_mul']
  | succ m ih =>
    intro i j v
    cases j with
    | zero =>
      rw [cM_succ_zero, ← vecMul_vecMul, ih i 0 (v ᵥ* A), first_term w hA]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [cw_succ_zero]
      push_cast
      rfl
    | succ j =>
      rw [cM_succ_succ, vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul, ih i (j + 1) (v ᵥ* A),
        first_term w hA, ih (i + 1) j (v ᵥ* B), second_term w (fun _ => B),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← add_smul, cw_succ_succ]
      push_cast
      split_ifs <;> simp

/-- Rows of `[t^k] M(t)^m` stay in the span of rows with `< p + k` controls. -/
theorem vecMul_cM_mem_genD (Cs : Finset α) (m : ℕ) : ∀ (k p : ℕ) (v : G → ℂ),
    v ∈ genD M Dl p → v ᵥ* cM (Amat M Dl) (∑ b ∈ Cs, M.letterMatrix ℂ b) m k ∈ genD M Dl (p + k) := by
  induction m with
  | zero =>
    intro k p v hv
    cases k with
    | zero => rwa [cM_zero_zero, vecMul_one]
    | succ k => rw [cM_zero_succ, vecMul_zero]; exact Submodule.zero_mem _
  | succ m ih =>
    intro k p v hv
    cases k with
    | zero =>
      rw [cM_succ_zero, ← vecMul_vecMul]
      exact ih 0 p _ (vecMul_Amat_mem_genD hv)
    | succ k =>
      rw [cM_succ_succ, vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul]
      refine Submodule.add_mem _ (ih (k + 1) p _ (vecMul_Amat_mem_genD hv)) ?_
      rw [show p + (k + 1) = p + 1 + k by omega]
      refine ih k (p + 1) _ ?_
      rw [vecMul_sum]
      exact Submodule.sum_mem _ fun b _ => vecMul_letter_mem_genD b hv

/-- Extend a finite control sequence by a default letter. -/
def extSeq (d : α) {j : ℕ} (g : Fin j → α) (k : ℕ) : α := if h : k < j then g ⟨k, h⟩ else d

theorem chainP_congr {L L' : ℕ → Matrix G G ℂ} :
    ∀ (i j : ℕ) (x : Fin (j + 1) → G), (∀ k < j, L (i + k) = L' (i + k)) →
      chainP L i j x = chainP L' i j x
  | _, 0, _, _ => rfl
  | i, j + 1, x, h => by
    have h0 : L i = L' i := by simpa using h 0 (by omega)
    have ht := chainP_congr (L := L) (L' := L') (i + 1) j (Fin.tail x) fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show i + (k + 1) = i + 1 + k by omega] at this
    simp only [chainP, h0, ht]

/-- **Multilinear expansion.** `P_{x_0} B ⋯ B P_{x_j}` with `B = Σ_{b ∈ Cs} P_b` is the sum over
all control sequences in `Cs`. -/
theorem chainP_sum (Cs : Finset α) (d : α) : ∀ (j i : ℕ) (x : Fin (j + 1) → G),
    chainP (fun _ => ∑ b ∈ Cs, M.letterMatrix ℂ b) i j x =
      ∑ g : Fin j → Cs, chainP (fun k => M.letterMatrix ℂ (extSeq d (fun l => (g l : α)) (k - i)))
        i j x
  | 0, i, x => by simp [chainP]
  | j + 1, i, x => by
    rw [Cerny.Circulant.TwoFree.sum_pi_succ (J := Cs) (β := Matrix G G ℂ) j]
    simp only [chainP]
    rw [chainP_sum Cs d j (i + 1) (Fin.tail x), ← Finset.sum_coe_sort Cs]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => ?_
    congr 1
    · simp [extSeq]
    · refine chainP_congr _ _ _ fun k hk => ?_
      have e1 : i + 1 + k - (i + 1) = k := by omega
      have e2 : i + 1 + k - i = k + 1 := by omega
      simp only [extSeq, e1, e2, dite_eq_left hk, dite_eq_left (show k + 1 < j + 1 by omega)]
      rfl

theorem natDegree_charpoly_red (P : Matrix G G ℂ) :
    (red 1 P).charpoly.natDegree = Fintype.card G - 1 := by
  rw [charpoly_natDegree_eq_dim, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- **The bridge**, with `χ_Z` the charpoly of `red 1 A` (no quotient factorization):
`K_r(x) = Σ_k κ_k [t^k] t^r ∏_i R_{x_i}(t)`. -/
theorem K_cast_red (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) {r : ℕ}
    (hr : r ≤ Fintype.card G - 1) (x : Fin (r + 1) → G) :
    (K (wts Dl φ) r x : ℂ) = ∑ k ∈ Finset.range (Fintype.card G - 1 + 1),
      (red 1 (Amat M Dl)).charpoly.coeff k * (GroupDubuc.cw (wts Dl φ) k r x : ℂ) := by
  set w := wts Dl φ
  set n := Fintype.card G
  set χ := (red 1 (Amat M Dl)).charpoly
  set Pm : PowerSeries ℤ →+* PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ)
  have hmapcoe : ∀ p : ℤ[X], Pm (p : PowerSeries ℤ) =
      ((p.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) := by
    intro p
    ext j
    simp [Pm, PowerSeries.coeff_map, Polynomial.coeff_coe]
  have hdeg : χ.natDegree = n - 1 := natDegree_charpoly_red _
  have hrev : (charpolyRev (cayleyMat w)).map (Int.castRingHom ℂ) =
      (1 - C (Dl.card : ℂ) * X) * reflect (n - 1) χ := by
    rw [← Matrix.reverse_charpoly, Polynomial.reverse, Matrix.charpoly_natDegree_eq_dim,
      ← reflect_map, ← Matrix.charpoly_map, ← Amat_eq_map hφ,
      charpoly_eq_mul_red (o := (1 : G)) (Amat_row_sum (M := M) (Dl := Dl))]
    have hn : n = 1 + (n - 1) := by have := Fintype.card_pos (α := G); omega
    rw [show reflect n ((X - C (Dl.card : ℂ)) * χ) =
      reflect (1 + (n - 1)) ((X - C (Dl.card : ℂ)) * χ) from
      congrArg (fun N => reflect N _) hn, reflect_mul _ _ (natDegree_X_sub_C _).le hdeg.le]
    congr 1
    ext i
    rw [coeff_reflect]
    rcases i with _ | _ | i
    · rw [revAt_le (by norm_num)]; simp
    · rw [revAt_le le_rfl]; simp [coeff_one]
    · rw [revAt_eq_self_of_lt (by omega)]
      simp [coeff_X, coeff_one]
  have hgeom : ((1 - C (Dl.card : ℂ) * X : ℂ[X]) : PowerSeries ℂ) *
      Pm (geomSer (∑ a, (w a : ℤ))) = 1 := by
    rw [sum_wts, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, sub_mul, one_mul, mul_assoc]
    ext j
    rcases j with _ | j
    · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_map,
        geomSer, PowerSeries.coeff_mk]
      simp
    · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp [Pm, geomSer, PowerSeries.coeff_map, pow_succ]
      ring
  have e1 : (K w r x : ℂ) = PowerSeries.coeff (n - 1 - r) (Pm
      (((charpolyRev (cayleyMat w) : ℤ[X]) : PowerSeries ℤ) * geomSer (∑ a, (w a : ℤ)) *
        ∏ i, R w (x i))) := by
    rw [PowerSeries.coeff_map]
    rfl
  have e2 : ∀ k, (GroupDubuc.cw w k r x : ℂ) =
      PowerSeries.coeff k (PowerSeries.X ^ r * ∏ i, Pm (R w (x i))) := by
    intro k
    rw [GroupDubuc.cw, show PowerSeries.X ^ r * ∏ i, Pm (R w (x i)) =
      Pm (PowerSeries.X ^ r * ∏ i, R w (x i)) by
        rw [map_mul, map_pow, PowerSeries.map_X, map_prod], PowerSeries.coeff_map]
    rfl
  rw [e1, map_mul Pm, map_mul Pm, hmapcoe, hrev, Polynomial.coe_mul,
    mul_comm (((1 - C (Dl.card : ℂ) * X : ℂ[X]) : PowerSeries ℂ)), mul_assoc
    ((reflect (n - 1) χ : ℂ[X]) : PowerSeries ℂ), hgeom, mul_one, map_prod Pm]
  simp_rw [e2]
  rw [← coeff_reflect_mul χ (n - 1), mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_left hr]

end Group

/-! ### The induction -/

section Induction

open GroupDubuc CayleyWalk Cerny.Circulant

variable {G α : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq α]
  {M : DFA α G} {Dl : Finset α} {φ : α → G}

/-- **Short words, via Cayley–Hamilton for `A + tB` and Cayley-walk positivity.** -/
theorem mu_eq_of_short_CH (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a)
    (hgen : Subgroup.closure (φ '' (Dl : Set α)) = ⊤) {S : Set G}
    (hshort : ∀ w : List α, w.length ≤ Fintype.card G → (M.wordPreimage w S).ncard ≤ S.ncard)
    {r : ℕ} (hprev : ∀ r' < r, OrthD M Dl S r') (f : α) (w : List α) (hwr : ctrlD Dl w = r)
    (hwlen : w.length + 2 ≤ Fintype.card G) : mu M S (f :: w) = mu M S w := by
  obtain ⟨r', hr', gs, x, ls, hls, rfl⟩ := exists_asm hφ f w
  have hrr : r' = r := hr'.trans hwr
  subst hrr
  have hlenw := length_asm gs 0 r' ls
  have hr_le : r' ≤ Fintype.card G - 1 := by omega
  set Cs : Finset α := (Finset.range r').image gs
  set B : Matrix G G ℂ := ∑ b ∈ Cs, M.letterMatrix ℂ b
  set A := Amat M Dl
  set v := uRow M ℂ f
  set ind := S.indicator (fun _ => (1 : ℂ))
  set κ : ℕ → ℂ := fun j => (red 1 A).charpoly.coeff j
  -- Cayley–Hamilton for `A + tB` on `Z`, coefficient of `t^r`, paired with `[S]`.
  have hv : ∑ q, v q = 0 := (mem_Zsp).1 (genD_le_ker (M := M) (Dl := Dl) 1 (uRow_mem_genD f))
  have hrowB : ∀ x, ∑ y, B x y = (Cs.card : ℂ) := by
    intro x
    simp only [B, Matrix.sum_apply]
    rw [Finset.sum_comm]
    simp [DFA.letterMatrix_apply]
  have hvec : ∑ j ∈ Finset.range (Fintype.card G - 1 + 1),
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r',
        ((red 1 (Mt A B)).charpoly.coeff j).coeff p.1 • (v ᵥ* cM A B j p.2) = 0 := by
    funext q
    simpa [Finset.sum_apply] using coeff_cayley_hamilton (o := (1 : G))
      (Amat_row_sum (M := M) (Dl := Dl)) hrowB hv r' q
  have hpair := congrArg (· ⬝ᵥ ind) hvec
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at hpair
  have hlow : ∀ j, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r',
      ((red 1 (Mt A B)).charpoly.coeff j).coeff p.1 * ((v ᵥ* cM A B j p.2) ⬝ᵥ ind) =
        κ j * ((v ᵥ* cM A B j r') ⬝ᵥ ind) := by
    intro j
    rw [Finset.sum_eq_single (0, r'), coeff_zero_charpoly_red]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      simp only at hab ⊢
      have ha : a ≠ 0 := by
        rintro rfl
        exact hne (by rw [zero_add] at hab; rw [hab])
      have hmem := vecMul_cM_mem_genD (M := M) (Dl := Dl) Cs j b 1 v (uRow_mem_genD f)
      rw [genD_orth hprev _ (genD_mono (show 1 + b ≤ r' by omega) hmem), mul_zero]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
  simp only [hlow] at hpair
  set pr : (Fin (r' + 1) → G) → ℂ := fun x =>
    (v ᵥ* chainP (fun _ => B) 0 r' x) ⬝ᵥ ind
  have hpairK : ∑ x : Fin (r' + 1) → G, (K (wts Dl φ) r' x : ℂ) * pr x = 0 := by
    have hexp : ∀ j, κ j * ((v ᵥ* cM A B j r') ⬝ᵥ ind) =
        ∑ x : Fin (r' + 1) → G, (κ j * (GroupDubuc.cw (wts Dl φ) j r' x : ℂ)) * pr x := by
      intro j
      rw [cM_expand (wts Dl φ) (Amat_eq_sum_tmat hφ) B j 0 r' v, sum_dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_dotProduct, smul_eq_mul, mul_assoc]
    simp only [hexp] at hpair
    rw [Finset.sum_comm] at hpair
    rw [← hpair]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [K_cast_red hφ hr_le x, Finset.sum_mul]
  -- Expand `B` over control sequences.
  set prg : (Fin (r' + 1) → G) → (Fin r' → Cs) → ℂ := fun x g =>
    (v ᵥ* chainP (fun k => M.letterMatrix ℂ (extSeq f (fun l => (g l : α)) k)) 0 r' x) ⬝ᵥ ind
  have hprg : ∀ x, pr x = ∑ g, prg x g := by
    intro x
    have h := chainP_sum (M := M) Cs f r' 0 x
    simp only [Nat.sub_zero] at h
    show (v ᵥ* chainP (fun _ => ∑ b ∈ Cs, M.letterMatrix ℂ b) 0 r' x) ⬝ᵥ ind = _
    rw [h, Matrix.vecMul_sum, sum_dotProduct]
  have hterm : ∀ x', ∃ m : ℕ, (K (wts Dl φ) r' x' : ℂ) * pr x' = -(m : ℂ) ∧
      (0 < K (wts Dl φ) r' x' → m = 0 → ∀ g, prg x' g = 0) := by
    intro x'
    by_cases hK : K (wts Dl φ) r' x' = 0
    · exact ⟨0, by simp [hK], fun h => absurd hK (ne_of_gt h)⟩
    · obtain ⟨ls', hls', hlen'⟩ := exists_words_of_K_ne_zero hφ hr_le x' hK
      set W : (Fin r' → Cs) → List α := fun g => asm (extSeq f (fun l => (g l : α))) 0 r' ls'
      have hpr : ∀ g, prg x' g = (mu M S (f :: W g) : ℂ) - mu M S (W g) := by
        intro g
        simp only [prg, W]
        rw [← wordMatrix_asm _ 0 r' ls' x' (fun k => (hls' k).2), uRow_wordMatrix_dotProduct]
      have hmuW : ∀ g, mu M S (W g) = S.ncard := fun g =>
        mu_eq_ncard_of_prev hφ hprev _ (ctrlD_asm _ 0 r' ls' (fun k => (hls' k).1))
      have hmufW : ∀ g, mu M S (f :: W g) ≤ S.ncard := fun g =>
        hshort _ (by
          have := length_asm (extSeq f (fun l => (g l : α))) 0 r' ls'
          simp only [W, List.length_cons]; omega)
      have hKpos : 0 < K (wts Dl φ) r' x' := lt_of_le_of_ne (K_nonneg _ _ _) (Ne.symm hK)
      have hKc : (((K (wts Dl φ) r' x').toNat : ℕ) : ℂ) = (K (wts Dl φ) r' x' : ℂ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hKpos.le]
      refine ⟨(K (wts Dl φ) r' x').toNat * ∑ g, (S.ncard - mu M S (f :: W g)), ?_,
        fun _ hm g => ?_⟩
      · rw [hprg, Nat.cast_mul, Nat.cast_sum, hKc, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hpr, hmuW, Nat.cast_sub (hmufW g)]
        ring
      · have h0 : ∑ g, (S.ncard - mu M S (f :: W g)) = 0 := by
          rcases Nat.mul_eq_zero.1 hm with h | h
          · omega
          · exact h
        have h1 := (Finset.sum_eq_zero_iff.1 h0) g (Finset.mem_univ _)
        rw [hpr, hmuW, show mu M S (f :: W g) = S.ncard by have := hmufW g; omega, sub_self]
  choose m hm1 hm2 using hterm
  rw [Finset.sum_congr rfl (fun x' _ => hm1 x'), Finset.sum_neg_distrib, neg_eq_zero,
    ← Nat.cast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at hpairK
  have hKx : 0 < K (wts Dl φ) r' x := by
    refine K_pos _ (closure_wts hgen) r' x (fun k => (ls k).map φ) (fun k => ⟨?_, ?_⟩) ?_
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨(hls k).1 b hb, rfl⟩⟩
    · have h1 := (hls k).2 1
      rw [evalFrom_Dword hφ (hls k).1] at h1
      simpa using h1
    · simp only [List.length_map]
      omega
  let g₀ : Fin r' → Cs := fun k => ⟨gs k, Finset.mem_image_of_mem gs (Finset.mem_range.2 k.2)⟩
  have h0 := hm2 x hKx (hpairK x (Finset.mem_univ _)) g₀
  have hch : chainP (fun k => M.letterMatrix ℂ (extSeq f (fun l => (g₀ l : α)) k)) 0 r' x =
      chainP (fun k => M.letterMatrix ℂ (gs k)) 0 r' x :=
    chainP_congr 0 r' x fun k hk => by simp [extSeq, hk, g₀]
  have hwm := wordMatrix_asm (M := M) gs 0 r' ls x (fun k => (hls k).2)
  simp only [prg, hch] at h0
  rw [← hwm, uRow_wordMatrix_dotProduct, sub_eq_zero] at h0
  exact_mod_cast h0

/-- **One level of the induction.** -/
theorem orth_level_CH (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a)
    (hgen : Subgroup.closure (φ '' (Dl : Set α)) = ⊤) {S : Set G}
    (hshort : ∀ w : List α, w.length ≤ Fintype.card G → (M.wordPreimage w S).ncard ≤ S.ncard)
    {r : ℕ} (hprev : ∀ r' < r, OrthD M Dl S r') : OrthD M Dl S r := by
  have key : ∀ L f w, ctrlD Dl w ≤ r → w.length = L →
      (uRow M ℂ f ᵥ* M.wordMatrix ℂ w) ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) = 0 := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      intro f w hw hL
      by_cases hlt : ctrlD Dl w < r
      · rw [uRow_wordMatrix_dotProduct, hprev _ hlt f w le_rfl, sub_self]
      by_cases hsh : w.length + 2 ≤ Fintype.card G
      · rw [uRow_wordMatrix_dotProduct,
          mu_eq_of_short_CH hφ hgen hshort hprev f w (by omega) hsh, sub_self]
      · exact pair_zero_of_long f w (by omega) fun w' hc hl =>
          ih w'.length (hL ▸ hl) f w' (hc.trans hw) rfl
  intro f w hw
  have := key _ f w hw rfl
  rw [uRow_wordMatrix_dotProduct, sub_eq_zero] at this
  exact_mod_cast this

/-- **(4) Extension.** Let `G` be a finite group of order `n` and `M` a synchronizing automaton
on the states `G`. Suppose every letter of `Dl` acts as a right translation `x ↦ x φ(a)`, and the
elements `φ(Dl)` generate `G`. The other letters are arbitrary. Then every nonempty proper set
of states extends within `n` letters. -/
theorem extension_CH (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a)
    (hgen : Subgroup.closure (φ '' (Dl : Set α)) = ⊤) (hM : M.IsSynchronizing) {S : Set G}
    (hS0 : S.Nonempty) (hS1 : S ≠ Set.univ) :
    ∃ w : List α, w.length ≤ Fintype.card G ∧ S.ncard < (M.wordPreimage w S).ncard := by
  by_contra hcon
  have hcon' : ∀ w : List α, w.length ≤ Fintype.card G →
      (M.wordPreimage w S).ncard ≤ S.ncard :=
    fun w hw => not_lt.1 fun h => hcon ⟨w, hw, h⟩
  have horth : ∀ r, OrthD M Dl S r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih => exact orth_level_CH hφ hgen hcon' ih
  have hconst : ∀ w, mu M S w = S.ncard := by
    intro w
    induction w with
    | nil => simp [mu]
    | cons f w ih => rw [horth _ f w le_rfl, ih]
  have hlt : S.ncard < Fintype.card G := by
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

/-- **Every finite group is a Černý group (translation form).** Under the hypotheses of
`extension`, `M` has a reset word of length at most `(n − 1)²`. -/
theorem reset_bound_CH (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a)
    (hgen : Subgroup.closure (φ '' (Dl : Set α)) = ⊤) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := reset_bound_of_extension M hM (Fintype.card G) fun S h0 h1 =>
    extension_CH hφ hgen hM h0 h1
  by_cases hn : Fintype.card G ≤ 1
  · obtain ⟨w0, p0, hp0⟩ := hM
    exact ⟨[], ⟨p0, fun q => Fintype.card_le_one_iff.1 hn q p0⟩, by simp⟩
  refine ⟨w, hw, hlen.trans (le_of_eq ?_)⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card G = k + 2 := ⟨Fintype.card G - 2, by omega⟩
  rw [hk, show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
  ring

end Induction

/-- **Every finite group is a Černý group.** A synchronizing DFA whose states form a finite group
`G` of order `n`, and whose alphabet contains the right translations by a generating set `Γ` of
`G` (`HasTranslations M Γ`, `Subgroup.closure Γ = ⊤`), has a reset word of length at most
`(n − 1)²`. The other letters are arbitrary. -/
theorem cerny_of_translations_CH {G α : Type*} [Group G] [Fintype G] [DecidableEq G]
    [DecidableEq α] (M : DFA α G) (hM : M.IsSynchronizing) {Γ : Set G}
    (hΓ : Subgroup.closure Γ = ⊤) (hT : Cerny.PGroup.HasTranslations M Γ) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 := by
  classical
  let φ : α → G := fun a => if h : ∃ g, ∀ x, M.step x a = x * g then h.choose else 1
  have hφa : ∀ a g, (∀ x, M.step x a = x * g) → φ a = g ∧ ∀ x, M.step x a = x * φ a := by
    intro a g hg
    have h : ∃ g, ∀ x, M.step x a = x * g := ⟨g, hg⟩
    have hdef : φ a = h.choose := dite_eq_left h
    have heq : h.choose = g := by
      have := h.choose_spec 1
      rw [hg 1] at this
      simpa using this.symm
    exact ⟨hdef.trans heq, fun x => by rw [hdef]; exact h.choose_spec x⟩
  choose c hc using hT
  let Γf : Finset G := Finset.univ.filter (· ∈ Γ)
  let Dl : Finset α := Γf.attach.image fun g => c g.1 (Finset.mem_filter.1 g.2).2
  have hmem : ∀ g (hg : g ∈ Γ), c g hg ∈ Dl := fun g hg =>
    Finset.mem_image.2 ⟨⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩⟩, Finset.mem_attach _ _,
      rfl⟩
  have hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a := by
    intro a ha
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 ha
    exact (hφa _ _ (hc g.1 _)).2
  have hgen : Subgroup.closure (φ '' (Dl : Set α)) = ⊤ := by
    refine eq_top_iff.2 (hΓ ▸ Subgroup.closure_mono fun g hg => ?_)
    exact ⟨c g hg, hmem g hg, (hφa _ _ (hc g hg)).1⟩
  exact reset_bound_CH hφ hgen hM


end Cerny.Multiscale.GroupDubucCH

#print axioms Cerny.Multiscale.GroupDubucCH.cerny_of_translations_CH
