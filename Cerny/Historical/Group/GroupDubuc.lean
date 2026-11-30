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

public import Cerny.Historical.Group.UndirectedDubuc
public import Cerny.RegularClusters.Support.GroupCharpoly

@[expose] public section

/-!
# Every finite group is a Černý group

`G` is a finite group of order `n` and `M` a synchronizing automaton with state set `G`. A finite
set `Dl` of letters acts by right translations, `a : x ↦ x φ(a)`, and `φ(Dl)` generates `G`.
All other letters (the *controls*) are arbitrary. Then every nonempty proper `S ⊆ G` extends
within `n` letters (`extension`), so `M` has a reset word of length `≤ (n − 1)²` (`reset_bound`).
`cerny_of_translations` restates this with `HasTranslations M Γ` and `Subgroup.closure Γ = ⊤`.

## Structure

* **Lemma S, filtration form (1).** No eigenvalues, no diagonalizability. `genD r` is the span
  of `u_f P_w` with fewer than `r` controls in `w` (so `genD 0 = 0`, `genD (j + 1) = L_j`).
  `charpoly_eq_mul_mapQ` (the charpoly analogue of `LinearMap.det_eq_det_mul_det`) gives
  `exists_factor`: for invariant `W' ≤ W`, `χ_W = χ_{W'} · c` with `c(A) W ⊆ W'`. Iterating it
  along `0 = genD 0 ≤ genD 1 ≤ ⋯ ≤ genD (r + 1) ≤ Z` gives `χ_Z = c_0 ⋯ c_r · q` with
  `c_i(A) genD (i + 1) ⊆ genD i` (`exists_flag`). This replaces the divided-difference Leibniz
  rule. The `r`-th divided difference of `p` is the corner of `p(T)`, where `T` is the
  bidiagonal block operator `(T y)_0 = y_0 A`, `(T y)_{j+1} = y_{j+1} A + y_j G_{j+1}` on
  `ℕ → (G → ℂ)` (`Top`). The subspaces
  `𝒰_i = {y : y_j ∈ genD (j + [j ≥ i])}` are `T`-stable, and `c_i(T)` maps `𝒰_i` into `𝒰_{i+1}`
  (`Ufl_step`). So `χ_Z(T) (u_f, 0, 0, …)` has its `r`-th component in `genD r`
  (`lemmaS_abstract`, `lemmaS_group`). The level-0 case is the same statement with `r = 0`
  (`c_0(A) u_f = 0`), so no separate level-0 argument is needed.
* **Bridge to the Cayley form (2).** `A = Σ_g w(g) P_g` with `w(g) = #{a ∈ Dl : φ a = g}`
  (`Amat_eq_sum_tmat`). `T^m (u, 0, …)` has `r`-th component `Σ_x c_m(x) u P_{x_0} G_1 ⋯ G_r P_{x_r}`
  with `c_m(x) = [t^m] t^r ∏ R_{x_i}(t)` (`Top_pow_expand`). With `χ_A = (X − d) χ_Z`
  (`charpoly_Amat`) and `det(I − tA) = (1 − dt) · rev χ_Z`, the weights become the Cayley-walk
  kernel `K` of `CayleyWalkPositivity.lean` (`K_cast`, `lemmaS_cayley`). If `K_r(x) ≠ 0`, then
  `r + Σ_i dist(e, x_i) ≤ n − 1`, by an order count on power series
  (`exists_words_of_K_ne_zero`).
* **Induction (4).** `orth_level` follows `IsCycle.orth_level` in `UndirectedDubuc.lean`. A word
  with `r` controls and length `≤ n − 2` is handled by `mu_eq_of_short`: it pairs Lemma S with
  `[S]`, the weights are `K ≥ 0` (`K_nonneg`), the realizing words have length `≤ n` wherever
  `K ≠ 0`, and the target tuple has `K > 0` (`K_pos`). A longer word is handled by
  `pair_zero_of_long`.
-/

set_option linter.unusedSectionVars false

namespace Cerny.Multiscale.GroupDubuc

open Polynomial


section Top

open Matrix

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `(T y)_0 = y_0 A`, `(T y)_{j+1} = y_{j+1} A + y_j L_j`. -/
def Tfun (A : Matrix σ σ ℂ) (L : ℕ → Matrix σ σ ℂ) (y : ℕ → σ → ℂ) : ℕ → σ → ℂ
  | 0 => y 0 ᵥ* A
  | j + 1 => y (j + 1) ᵥ* A + y j ᵥ* L j

/-- The bidiagonal block operator. -/
noncomputable def Top (A : Matrix σ σ ℂ) (L : ℕ → Matrix σ σ ℂ) : Module.End ℂ (ℕ → σ → ℂ) where
  toFun := Tfun A L
  map_add' y z := by
    funext j
    cases j with
    | zero => simp only [Tfun, Pi.add_apply, Matrix.add_vecMul]
    | succ j => simp only [Tfun, Pi.add_apply, Matrix.add_vecMul]; abel
  map_smul' c y := by
    funext j
    cases j <;> simp [Tfun, Matrix.smul_vecMul, smul_add]

variable (A : Matrix σ σ ℂ) (L : ℕ → Matrix σ σ ℂ)

theorem Top_zero (y : ℕ → σ → ℂ) : Top A L y 0 = y 0 ᵥ* A := rfl

theorem Top_succ (y : ℕ → σ → ℂ) (j : ℕ) : Top A L y (j + 1) = y (j + 1) ᵥ* A + y j ᵥ* L j :=
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_mem_of_inv {E : Type*} [AddCommGroup E] [Module ℂ E] (T : Module.End ℂ E)
    (N : Submodule ℂ E) (hN : ∀ y ∈ N, T y ∈ N) (p : ℂ[X]) {y : E} (hy : y ∈ N) :
    aeval T p y ∈ N := by
  have hpow : ∀ k, ∀ y ∈ N, (T ^ k) y ∈ N := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [pow_succ', mul_apply_eq_comp]; exact hN _ (ih y hy)
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun k _ => by
    rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hpow k y hy)

theorem vecMul_aeval_eq_sum (v : σ → ℂ) (p : ℂ[X]) :
    v ᵥ* aeval A p = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (v ᵥ* A ^ k) := by
  rw [aeval_eq_sum_range, Matrix.vecMul_sum]
  simp only [Matrix.vecMul_smul]

theorem Top_pow_single (i : ℕ) (v : σ → ℂ) (m : ℕ) :
    (∀ j < i, (Top A L ^ m) (Pi.single i v) j = 0) ∧
      (Top A L ^ m) (Pi.single i v) i = v ᵥ* A ^ m := by
  induction m with
  | zero =>
    refine ⟨fun j hj => ?_, ?_⟩
    · simp [Nat.ne_of_lt hj]
    · simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero => rw [Top_zero, ih.1 0 hj, Matrix.zero_vecMul]
      | succ j =>
        rw [Top_succ, ih.1 (j + 1) hj, ih.1 j (by omega), Matrix.zero_vecMul, Matrix.zero_vecMul,
          add_zero]
    · cases i with
      | zero => rw [Top_zero, ih.2, pow_succ, Matrix.vecMul_vecMul]
      | succ i =>
        rw [Top_succ, ih.2, ih.1 i (by omega), Matrix.zero_vecMul, add_zero, pow_succ,
          Matrix.vecMul_vecMul]

theorem aeval_Top_single_self (i : ℕ) (v : σ → ℂ) (p : ℂ[X]) :
    aeval (Top A L) p (Pi.single i v) i = v ᵥ* aeval A p := by
  rw [aeval_eq_sum_range, vecMul_aeval_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, (Top_pow_single A L i v k).2]

variable (F : ℕ → Submodule ℂ (σ → ℂ))

/-- `𝒰_i = {y : y_j ∈ F (j + [j ≥ i])}`. -/
def Ufl (i : ℕ) : Submodule ℂ (ℕ → σ → ℂ) :=
  Submodule.pi Set.univ fun j => F (j + if j < i then 0 else 1)

omit [Fintype σ] [DecidableEq σ] in
theorem mem_Ufl {i : ℕ} {y : ℕ → σ → ℂ} :
    y ∈ Ufl F i ↔ ∀ j, y j ∈ F (j + if j < i then 0 else 1) := by
  simp [Ufl, Submodule.mem_pi]

variable {A L F}

theorem Ufl_inv (hmono : Monotone F) (hA : ∀ j, ∀ v ∈ F j, v ᵥ* A ∈ F j)
    (hL : ∀ i j, ∀ v ∈ F j, v ᵥ* L i ∈ F (j + 1)) (i : ℕ) :
    ∀ y ∈ Ufl F i, Top A L y ∈ Ufl F i := by
  intro y hy
  rw [mem_Ufl] at hy ⊢
  intro j
  cases j with
  | zero => rw [Top_zero]; exact hA _ _ (hy 0)
  | succ j =>
    rw [Top_succ]
    refine add_mem (hA _ _ (hy (j + 1))) (hmono ?_ (hL j _ _ (hy j)))
    split_ifs <;> omega

theorem Ufl_step (hmono : Monotone F) (hA : ∀ j, ∀ v ∈ F j, v ᵥ* A ∈ F j)
    (hL : ∀ i j, ∀ v ∈ F j, v ᵥ* L i ∈ F (j + 1)) {i : ℕ} {c : ℂ[X]}
    (hc : ∀ v ∈ F (i + 1), v ᵥ* aeval A c ∈ F i) {y : ℕ → σ → ℂ} (hy : y ∈ Ufl F i) :
    aeval (Top A L) c y ∈ Ufl F (i + 1) := by
  have hsplit : y = Function.update y i 0 + Pi.single i (y i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hy' := (mem_Ufl F).1 hy
  have h1 : Function.update y i 0 ∈ Ufl F (i + 1) := by
    rw [mem_Ufl]
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      have := hy' j
      rwa [show (if j < i then 0 else 1) = (if j < i + 1 then 0 else 1) by
        split_ifs <;> omega] at this
  have h2 : Pi.single i (y i) ∈ Ufl F i := by
    rw [mem_Ufl]
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hy' j
    · simp [hj]
  have e1 := aeval_mem_of_inv _ _ (Ufl_inv hmono hA hL (i + 1)) c h1
  have e2 := aeval_mem_of_inv _ _ (Ufl_inv hmono hA hL i) c h2
  rw [hsplit, map_add, mem_Ufl]
  rw [mem_Ufl] at e1 e2
  intro j
  refine add_mem (e1 j) ?_
  by_cases hj : j = i
  · subst hj
    rw [aeval_Top_single_self]
    simpa using hc _ (by simpa using hy' j)
  · have := e2 j
    rwa [show (if j < i then 0 else 1) = (if j < i + 1 then 0 else 1) by
      split_ifs <;> omega] at this

/-- **Lemma S, abstract form.** -/
theorem lemmaS_abstract (hmono : Monotone F) (hA : ∀ j, ∀ v ∈ F j, v ᵥ* A ∈ F j)
    (hL : ∀ i j, ∀ v ∈ F j, v ᵥ* L i ∈ F (j + 1)) (c : ℕ → ℂ[X])
    (hc : ∀ i, ∀ v ∈ F (i + 1), v ᵥ* aeval A (c i) ∈ F i) (r : ℕ) (q : ℂ[X]) {u : σ → ℂ}
    (hu : u ∈ F 1) :
    aeval (Top A L) ((∏ i ∈ Finset.range (r + 1), c i) * q) (Pi.single 0 u) r ∈ F r := by
  have key : ∀ k, aeval (Top A L) (∏ i ∈ Finset.range k, c i) (Pi.single 0 u) ∈ Ufl F k := by
    intro k
    induction k with
    | zero =>
      rw [Finset.prod_range_zero, map_one, one_apply_eq_self, mem_Ufl]
      intro j
      cases j with
      | zero => simpa using hu
      | succ j => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_comm, map_mul, mul_apply_eq_comp]
      exact Ufl_step hmono hA hL (hc k) ih
  have h := aeval_mem_of_inv _ _ (Ufl_inv hmono hA hL (r + 1)) q (key (r + 1))
  rw [mul_comm, map_mul, mul_apply_eq_comp]
  have := (mem_Ufl F).1 h r
  simpa using this

end Top

section Group

open Matrix Cerny.Multiscale.CayleyWalk

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The right translation matrix `x ↦ x g`. -/
def tmat (g : G) : Matrix G G ℂ := Matrix.of fun x y => if x * g = y then 1 else 0

theorem tmat_mul (a b : G) : tmat a * tmat b = tmat (a * b) := by
  ext x z
  simp only [tmat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (x * a)]
  · simp [mul_assoc]
  · intro y _ hy; rw [ite_eq_right (Ne.symm hy)]; simp
  · simp

theorem tmat_one : tmat (1 : G) = 1 := by
  ext x y
  simp [tmat, Matrix.one_apply]

variable (w : G → ℕ)

section Expansion

variable (L : ℕ → Matrix G G ℂ)

/-- `P_{x_0} L_i P_{x_1} L_{i+1} ⋯ L_{i+j−1} P_{x_j}`. -/
noncomputable def chainP : (i j : ℕ) → (Fin (j + 1) → G) → Matrix G G ℂ
  | _, 0, x => tmat (x 0)
  | i, j + 1, x => tmat (x 0) * L i * chainP (i + 1) j (Fin.tail x)

theorem tmat_mul_chainP (g : G) (i j : ℕ) (x : Fin (j + 1) → G) :
    tmat g * chainP L i j x = chainP L i j (Function.update x 0 (g * x 0)) := by
  cases j with
  | zero => simp [chainP, tmat_mul]
  | succ j =>
    simp only [chainP, Function.update_self, Fin.tail_update_zero, ← mul_assoc, tmat_mul]

theorem chainP_cons_one (i j : ℕ) (x : Fin (j + 1) → G) :
    chainP L i (j + 1) (Fin.cons 1 x) = L i * chainP L (i + 1) j x := by
  simp [chainP, tmat_one]


variable {L} in
theorem first_term {A : Matrix G G ℂ} (hA : A = ∑ g, (w g : ℂ) • tmat g) (m i j : ℕ)
    (v : G → ℂ) :
    ∑ x : Fin (j + 1) → G, (cw w m j x : ℂ) • ((v ᵥ* A) ᵥ* chainP L i j x) =
      ∑ x : Fin (j + 1) → G, (∑ g, (w g : ℂ) * cw w m j (Function.update x 0 (g⁻¹ * x 0))) •
        (v ᵥ* chainP L i j x) := by
  have h1 : ∀ x, (v ᵥ* A) ᵥ* chainP L i j x =
      ∑ g, (w g : ℂ) • (v ᵥ* chainP L i j (upd0 g j x)) := by
    intro x
    rw [Matrix.vecMul_vecMul, hA, Finset.sum_mul, Matrix.vecMul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.smul_mul, Matrix.vecMul_smul, tmat_mul_chainP]
    rfl
  calc ∑ x : Fin (j + 1) → G, (cw w m j x : ℂ) • ((v ᵥ* A) ᵥ* chainP L i j x)
      = ∑ x : Fin (j + 1) → G, ∑ g, ((cw w m j x : ℂ) * w g) •
          (v ᵥ* chainP L i j (upd0 g j x)) := by
        simp_rw [h1, Finset.smul_sum, smul_smul]
    _ = ∑ g, ∑ x : Fin (j + 1) → G, ((cw w m j x : ℂ) * w g) •
          (v ᵥ* chainP L i j (upd0 g j x)) := Finset.sum_comm
    _ = ∑ g, ∑ x : Fin (j + 1) → G, ((cw w m j ((upd0 g j).symm x) : ℂ) * w g) •
          (v ᵥ* chainP L i j x) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Equiv.sum_comp (upd0 g j) (fun x => ((cw w m j ((upd0 g j).symm x) : ℂ) * w g) •
          (v ᵥ* chainP L i j x))]
        simp only [Equiv.symm_apply_apply]
    _ = ∑ x : Fin (j + 1) → G, ∑ g, ((cw w m j ((upd0 g j).symm x) : ℂ) * w g) •
          (v ᵥ* chainP L i j x) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [mul_comm]
        rfl

theorem second_term (m i j : ℕ) (v : G → ℂ) :
    ∑ x : Fin (j + 1) → G, (cw w m j x : ℂ) • ((v ᵥ* L i) ᵥ* chainP L (i + 1) j x) =
      ∑ x : Fin (j + 2) → G, (if x 0 = 1 then (cw w m j (Fin.tail x) : ℂ) else 0) •
        (v ᵥ* chainP L i (j + 1) x) := by
  rw [Cerny.Circulant.TwoFree.sum_pi_succ (J := G) (β := G → ℂ) (j + 1)]
  rw [Finset.sum_eq_single (1 : G)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.cons_zero, ite_eq_left rfl, Fin.tail_cons, chainP_cons_one, Matrix.vecMul_vecMul]
  · intro a _ ha
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Fin.cons_zero, ite_eq_right ha, zero_smul]
  · simp

end Expansion

end Group

open Matrix Cerny.Multiscale.CayleyWalk Cerny.Circulant

section Expand

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem Top_single (A : Matrix G G ℂ) (L : ℕ → Matrix G G ℂ) (i : ℕ) (v : G → ℂ) :
    Top A L (Pi.single i v) = Pi.single i (v ᵥ* A) + Pi.single (i + 1) (v ᵥ* L i) := by
  funext j
  cases j with
  | zero =>
    rw [Top_zero, Pi.add_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [Ne.symm hi]
  | succ j =>
    rw [Top_succ, Pi.add_apply]
    by_cases h1 : j + 1 = i
    · subst h1; simp
    · by_cases h2 : j = i
      · subst h2; simp
      · simp [h1, h2]

theorem Top_pow_expand (w : G → ℕ) {A : Matrix G G ℂ} (hA : A = ∑ g, (w g : ℂ) • tmat g)
    (L : ℕ → Matrix G G ℂ) (m : ℕ) : ∀ (i j : ℕ) (v : G → ℂ),
    (Top A L ^ m) (Pi.single i v) (i + j) =
      ∑ x : Fin (j + 1) → G, (cw w m j x : ℂ) • (v ᵥ* chainP L i j x) := by
  induction m with
  | zero =>
    intro i j v
    cases j with
    | zero =>
      rw [pow_zero, one_apply_eq_self, add_zero, Pi.single_eq_same,
        Cerny.Circulant.TwoFree.sum_pi_succ (J := G) (β := G → ℂ) 0,
        Finset.sum_eq_single (1 : G)]
      · rw [Fintype.sum_unique]
        simp [cw, R, chainP, tmat_one]
      · intro a _ ha
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [cw, R, Ne.symm ha]
      · simp
    | succ j =>
      rw [pow_zero, one_apply_eq_self, Pi.single_apply, ite_eq_right (by omega)]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [cw, PowerSeries.coeff_X_pow_mul']
  | succ m ih =>
    intro i j v
    rw [pow_succ, mul_apply_eq_comp, Top_single, map_add, Pi.add_apply, ih i j (v ᵥ* A),
      first_term w hA]
    cases j with
    | zero =>
      rw [(Top_pow_single A L (i + 1) _ m).1 (i + 0) (by omega), add_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [cw_succ_zero]
      push_cast
      rfl
    | succ j =>
      rw [show i + (j + 1) = i + 1 + j by omega, ih (i + 1) j, second_term,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← add_smul, cw_succ_succ]
      push_cast
      split_ifs <;> simp

theorem aeval_Top_expand (w : G → ℕ) {A : Matrix G G ℂ} (hA : A = ∑ g, (w g : ℂ) • tmat g)
    (L : ℕ → Matrix G G ℂ) (p : ℂ[X]) (u : G → ℂ) (r : ℕ) :
    aeval (Top A L) p (Pi.single 0 u) r =
      ∑ x : Fin (r + 1) → G,
        (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (cw w k r x : ℂ)) •
          (u ᵥ* chainP L 0 r x) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  have h := fun k => Top_pow_expand w hA L k 0 r u
  simp only [zero_add] at h
  simp_rw [LinearMap.smul_apply, Pi.smul_apply, h, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end Expand

/-! ### Controls relative to a set of free letters -/

section Ctrl

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

/-- The number of controls (letters outside `Dl`) in a word. -/
def ctrlD (Dl : Finset α) : List α → ℕ
  | [] => 0
  | b :: w => (if b ∈ Dl then 0 else 1) + ctrlD Dl w

theorem ctrlD_append (Dl : Finset α) (u v : List α) :
    ctrlD Dl (u ++ v) = ctrlD Dl u + ctrlD Dl v := by
  induction u with
  | nil => simp [ctrlD]
  | cons b u ih => simp only [List.cons_append, ctrlD, ih]; omega

theorem ctrlD_le_length (Dl : Finset α) (w : List α) : ctrlD Dl w ≤ w.length := by
  induction w with
  | nil => simp [ctrlD]
  | cons b w ih => simp only [ctrlD, List.length_cons]; split_ifs <;> omega

/-- `genD r = span {u_f P_w : ctrlD w < r}`; `genD 0 = 0`. -/
def genD (M : DFA α σ) (Dl : Finset α) (r : ℕ) : Submodule ℂ (σ → ℂ) :=
  Submodule.span ℂ {v | ∃ f w, ctrlD Dl w < r ∧ v = uRow M ℂ f ᵥ* M.wordMatrix ℂ w}

variable {M : DFA α σ} {Dl : Finset α}

theorem genD_zero : genD M Dl 0 = ⊥ := by
  rw [genD, Submodule.span_eq_bot]
  rintro _ ⟨f, w, hw, rfl⟩
  omega

theorem genD_mono : Monotone (genD M Dl) := by
  intro r r' h
  apply Submodule.span_mono
  rintro _ ⟨f, w, hw, rfl⟩
  exact ⟨f, w, by omega, rfl⟩

theorem uRow_mem_genD (f : α) : uRow M ℂ f ∈ genD M Dl 1 :=
  Submodule.subset_span ⟨f, [], by simp [ctrlD], by simp⟩

theorem vecMul_letter_mem_genD' (b : α) {r : ℕ} {v : σ → ℂ} (hv : v ∈ genD M Dl r) :
    v ᵥ* M.letterMatrix ℂ b ∈ genD M Dl (r + if b ∈ Dl then 0 else 1) := by
  have hle : (genD M Dl r).map (Matrix.vecMulLinear (M.letterMatrix ℂ b)) ≤
      genD M Dl (r + if b ∈ Dl then 0 else 1) := by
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

theorem vecMul_letter_mem_genD (b : α) {r : ℕ} {v : σ → ℂ} (hv : v ∈ genD M Dl r) :
    v ᵥ* M.letterMatrix ℂ b ∈ genD M Dl (r + 1) :=
  genD_mono (by split_ifs <;> omega) (vecMul_letter_mem_genD' b hv)

theorem vecMul_free_mem_genD {b : α} (hb : b ∈ Dl) {r : ℕ} {v : σ → ℂ}
    (hv : v ∈ genD M Dl r) : v ᵥ* M.letterMatrix ℂ b ∈ genD M Dl r := by
  have := vecMul_letter_mem_genD' b hv
  rwa [ite_eq_left hb, add_zero] at this

/-- `genD r ⊆ Z`. -/
theorem genD_le_ker (r : ℕ) :
    genD M Dl r ≤ LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, w, -, rfl⟩
  have hrow : ∀ (P : Matrix σ σ ℂ) (v : σ → ℂ), (∀ x, ∑ y, P x y = 1) →
      ∑ y, (v ᵥ* P) y = ∑ x, v x := by
    intro P v hP
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hP]
  have hw : ∀ x, ∑ y, M.wordMatrix ℂ w x y = 1 := by
    intro x
    simp [DFA.wordMatrix_apply]
  have hf : ∀ x, ∑ y, M.letterMatrix ℂ f x y = 1 := by
    intro x
    simp [DFA.letterMatrix_apply]
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.proj_apply]
  rw [hrow _ _ hw]
  simp only [uRow, Pi.sub_apply, Finset.sum_sub_distrib]
  rw [hrow _ _ hf]
  simp

/-- `A = Σ_{a ∈ Dl} P_a`. -/
noncomputable def Amat (M : DFA α σ) (Dl : Finset α) : Matrix σ σ ℂ :=
  ∑ a ∈ Dl, M.letterMatrix ℂ a

theorem vecMul_Amat_mem_genD {r : ℕ} {v : σ → ℂ} (hv : v ∈ genD M Dl r) :
    v ᵥ* Amat M Dl ∈ genD M Dl r := by
  rw [Amat, Matrix.vecMul_sum]
  exact Submodule.sum_mem _ fun a ha => vecMul_free_mem_genD ha hv

theorem aeval_vecMulLinear (A : Matrix σ σ ℂ) (p : ℂ[X]) (v : σ → ℂ) :
    aeval (Matrix.vecMulLinear A) p v = v ᵥ* aeval A p := by
  have hpow : ∀ k, (Matrix.vecMulLinear A ^ k) v = v ᵥ* A ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, Matrix.vecMulLinear_apply, pow_succ,
        Matrix.vecMul_vecMul]
  rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, Matrix.vecMul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, hpow, Matrix.vecMul_smul]

end Ctrl

/-! ### The zero-sum space and the flag factorization of `χ_Z` -/

section Flag

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α] {M : DFA α σ} {Dl : Finset α}

variable (σ) in
/-- The zero-sum rows `Z`. -/
noncomputable abbrev Zsp : Submodule ℂ (σ → ℂ) :=
  LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q)

theorem mem_Zsp {v : σ → ℂ} : v ∈ Zsp σ ↔ ∑ q, v q = 0 := by
  show (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q) v = 0 ↔ _
  rw [LinearMap.sum_apply]
  simp only [LinearMap.proj_apply]

theorem Amat_row_sum (x : σ) : ∑ y, Amat M Dl x y = Dl.card := by
  rw [Amat]
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]
  simp [DFA.letterMatrix_apply]

theorem sum_vecMul_Amat (v : σ → ℂ) : ∑ y, (v ᵥ* Amat M Dl) y = Dl.card * ∑ x, v x := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, Amat_row_sum, mul_comm]

theorem Z_inv : Zsp σ ≤ (Zsp σ).comap (Matrix.vecMulLinear (Amat M Dl)) := by
  intro v hv
  rw [Submodule.mem_comap, Matrix.vecMulLinear_apply, mem_Zsp, sum_vecMul_Amat,
    (mem_Zsp).1 hv, mul_zero]

theorem genD_inv (r : ℕ) :
    genD M Dl r ≤ (genD M Dl r).comap (Matrix.vecMulLinear (Amat M Dl)) :=
  fun _ hv => vecMul_Amat_mem_genD hv

variable (M Dl) in
/-- `χ_Z`: the characteristic polynomial of `v ↦ v A` on the zero-sum space. -/
noncomputable def chiZ : ℂ[X] :=
  ((Matrix.vecMulLinear (Amat M Dl)).restrict (Z_inv (M := M) (Dl := Dl))).charpoly

/-- **The flag factorization.** `χ_Z = c_0 c_1 ⋯ c_r · q` with `c_i(A)` mapping
`genD (i + 1)` into `genD i`. -/
theorem exists_flag (r : ℕ) : ∃ (c : ℕ → ℂ[X]) (q : ℂ[X]),
    chiZ M Dl = (∏ i ∈ Finset.range (r + 1), c i) * q ∧
      ∀ i, ∀ v ∈ genD M Dl (i + 1), v ᵥ* aeval (Amat M Dl) (c i) ∈ genD M Dl i := by
  set e := Matrix.vecMulLinear (Amat M Dl)
  choose c hc1 hc2 using fun i => exists_factor e (genD_mono (M := M) (Dl := Dl)
    (Nat.le_succ i)) (genD_inv i) (genD_inv (i + 1))
  have hchi : ∀ k, (e.restrict (genD_inv (M := M) (Dl := Dl) k)).charpoly =
      ∏ i ∈ Finset.range k, c i := by
    intro k
    induction k with
    | zero => rw [Finset.prod_range_zero]; exact charpoly_restrict_eq_one e _ genD_zero
    | succ k ih => rw [hc1 k, ih, Finset.prod_range_succ]
  obtain ⟨q, hq1, -⟩ := exists_factor e (genD_le_ker (r + 1)) (genD_inv (M := M) (Dl := Dl) (r + 1))
    (Z_inv (M := M) (Dl := Dl))
  refine ⟨c, q, ?_, fun i v hv => ?_⟩
  · rw [chiZ, hq1, hchi]
  · rw [← aeval_vecMulLinear]
    exact hc2 i v hv

/-- **Lemma S (filtration form).** For any controls `gs`, the `r`-th component of
`χ_Z(T) (u_f, 0, 0, …)` lies in `genD r`. -/
theorem lemmaS_group (r : ℕ) (f : α) (gs : ℕ → α) :
    aeval (Top (Amat M Dl) (fun j => M.letterMatrix ℂ (gs j))) (chiZ M Dl)
      (Pi.single 0 (uRow M ℂ f)) r ∈ genD M Dl r := by
  obtain ⟨c, q, hchi, hc⟩ := exists_flag (M := M) (Dl := Dl) r
  rw [hchi]
  exact lemmaS_abstract genD_mono (fun j v hv => vecMul_Amat_mem_genD hv)
    (fun i j v hv => vecMul_letter_mem_genD _ hv) c hc r q (uRow_mem_genD f)

theorem finrank_Zsp [Nonempty σ] : Module.finrank ℂ (Zsp σ) = Fintype.card σ - 1 := by
  classical
  show Module.finrank ℂ (LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q))
    = _
  obtain ⟨p⟩ := ‹Nonempty σ›
  have hsurj : LinearMap.range (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨Pi.single p c, ?_⟩
    simp [LinearMap.sum_apply, Pi.single_apply]
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q)
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hrank
  omega

theorem natDegree_chiZ [Nonempty σ] : (chiZ M Dl).natDegree = Fintype.card σ - 1 := by
  rw [chiZ, LinearMap.charpoly_natDegree, finrank_Zsp]

theorem charpoly_vecMulLinear (A : Matrix σ σ ℂ) :
    (Matrix.vecMulLinear A).charpoly = A.charpoly := by
  have h : Matrix.vecMulLinear A = Aᵀ.mulVecLin := by
    refine LinearMap.ext fun v => ?_
    rw [Matrix.vecMulLinear_apply, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  rw [h, Matrix.charpoly_mulVecLin, Matrix.charpoly_transpose]

/-- `χ_A = (X − d) χ_Z`, `d = |Dl|`. -/
theorem charpoly_Amat [Nonempty σ] :
    (Amat M Dl).charpoly = (X - C (Dl.card : ℂ)) * chiZ M Dl := by
  set e := Matrix.vecMulLinear (Amat M Dl)
  rw [← charpoly_vecMulLinear, charpoly_eq_mul_mapQ (Zsp σ) e Z_inv, mul_comm]
  congr 1
  have hQ : (Zsp σ).mapQ (Zsp σ) e Z_inv = (Dl.card : ℂ) • 1 := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (Zsp σ) y
    rw [Submodule.mapQ_apply, LinearMap.smul_apply, one_apply_eq_self,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_Zsp]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, e, Matrix.vecMulLinear_apply,
      sum_vecMul_Amat, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sub_self]
  have hfin : Module.finrank ℂ (((σ → ℂ)) ⧸ Zsp σ) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank (Zsp σ)
    rw [finrank_Zsp, Module.finrank_fintype_fun_eq_card] at h
    have : 0 < Fintype.card σ := Fintype.card_pos
    omega
  have h2 := LinearMap.charpoly_sub_smul (0 : Module.End ℂ ((σ → ℂ) ⧸ Zsp σ)) (-(Dl.card : ℂ))
  rw [LinearMap.charpoly_zero, hfin, pow_one] at h2
  rw [hQ, show ((Dl.card : ℂ) • (1 : Module.End ℂ ((σ → ℂ) ⧸ Zsp σ))) =
    0 - (-(Dl.card : ℂ)) • 1 from LinearMap.ext fun y => by simp, h2]
  simp [sub_eq_add_neg]

end Flag

/-! ### The group setting: weights and the bridge to `K` -/

section Bridge

variable {G α : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq α]
  {M : DFA α G} {Dl : Finset α} {φ : α → G}


theorem letterMatrix_eq_tmat (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) {a : α} (ha : a ∈ Dl) :
    M.letterMatrix ℂ a = tmat (φ a) := by
  ext x y
  simp [DFA.letterMatrix_apply, tmat, hφ a ha]

theorem Amat_eq_sum_tmat (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) :
    Amat M Dl = ∑ g, (wts Dl φ g : ℂ) • tmat g := by
  rw [Amat, Finset.sum_congr rfl (fun a ha => letterMatrix_eq_tmat hφ ha),
    ← Finset.sum_fiberwise Dl φ (fun a => tmat (φ a))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.1 ha).2]), Finset.sum_const,
    Nat.cast_smul_eq_nsmul]
  rfl

theorem Amat_eq_map (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) :
    Amat M Dl = (cayleyMat (wts Dl φ)).map (Int.castRingHom ℂ) := by
  rw [Amat_eq_sum_tmat hφ]
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, tmat, Matrix.of_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Matrix.map_apply, cayleyMat, eq_intCast, Int.cast_natCast]
  rw [Finset.sum_eq_single (x⁻¹ * y)]
  · simp
  · intro g _ hg
    rw [ite_eq_right]
    intro h
    apply hg
    rw [← h]
    group
  · simp

theorem coeff_reflect_mul (p : ℂ[X]) (N : ℕ) (F : PowerSeries ℂ) :
    PowerSeries.coeff N ((reflect N p : PowerSeries ℂ) * F) =
      ∑ k ∈ Finset.range (N + 1), p.coeff k * PowerSeries.coeff k F := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i ((reflect N p : PowerSeries ℂ)) * PowerSeries.coeff j F),
    ← Finset.sum_range_reflect (fun k => p.coeff k * PowerSeries.coeff k F) (N + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [Polynomial.coeff_coe, coeff_reflect, revAt_le (by omega)]
  congr 2

/-- **The bridge (2).** The `κ`-weights of Lemma S, regrouped by group elements, are the
Cayley-walk kernel `K`: `K_r(x) = Σ_k κ_k [t^k] t^r ∏_i R_{x_i}(t)`. -/
theorem K_cast (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) {r : ℕ}
    (hr : r ≤ Fintype.card G - 1) (x : Fin (r + 1) → G) :
    (K (wts Dl φ) r x : ℂ) = ∑ k ∈ Finset.range (Fintype.card G - 1 + 1),
      (chiZ M Dl).coeff k * (cw (wts Dl φ) k r x : ℂ) := by
  set w := wts Dl φ
  set n := Fintype.card G
  set Pm : PowerSeries ℤ →+* PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ)
  have hmapcoe : ∀ p : ℤ[X], Pm (p : PowerSeries ℤ) =
      ((p.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) := by
    intro p
    ext j
    simp [Pm, PowerSeries.coeff_map, Polynomial.coeff_coe]
  have hdeg : (chiZ M Dl).natDegree = n - 1 := natDegree_chiZ
  have hrev : (charpolyRev (cayleyMat w)).map (Int.castRingHom ℂ) =
      (1 - C (Dl.card : ℂ) * X) * reflect (n - 1) (chiZ M Dl) := by
    rw [← Matrix.reverse_charpoly, Polynomial.reverse, Matrix.charpoly_natDegree_eq_dim,
      ← reflect_map, ← Matrix.charpoly_map, ← Amat_eq_map hφ, charpoly_Amat]
    have hn : n = 1 + (n - 1) := by have := Fintype.card_pos (α := G); omega
    rw [show reflect n ((X - C (Dl.card : ℂ)) * chiZ M Dl) =
      reflect (1 + (n - 1)) ((X - C (Dl.card : ℂ)) * chiZ M Dl) from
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
  have e2 : ∀ k, (cw w k r x : ℂ) =
      PowerSeries.coeff k (PowerSeries.X ^ r * ∏ i, Pm (R w (x i))) := by
    intro k
    rw [cw, show PowerSeries.X ^ r * ∏ i, Pm (R w (x i)) =
      Pm (PowerSeries.X ^ r * ∏ i, R w (x i)) by
        rw [map_mul, map_pow, PowerSeries.map_X, map_prod], PowerSeries.coeff_map]
    rfl
  rw [e1, map_mul Pm, map_mul Pm, hmapcoe, hrev, Polynomial.coe_mul,
    mul_comm (((1 - C (Dl.card : ℂ) * X : ℂ[X]) : PowerSeries ℂ)), mul_assoc
    ((reflect (n - 1) (chiZ M Dl) : ℂ[X]) : PowerSeries ℂ), hgeom, mul_one, map_prod Pm]
  simp_rw [e2]
  rw [← coeff_reflect_mul (chiZ M Dl) (n - 1), mul_left_comm, PowerSeries.coeff_X_pow_mul',
    ite_eq_left hr]

/-- **Lemma S, Cayley form.** `Σ_x K_r(x) u_f P_{x_0} G_1 P_{x_1} ⋯ G_r P_{x_r} ∈ genD r`. -/
theorem lemmaS_cayley (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) {r : ℕ}
    (hr : r ≤ Fintype.card G - 1) (f : α) (gs : ℕ → α) :
    ∑ x : Fin (r + 1) → G, (K (wts Dl φ) r x : ℂ) •
      (uRow M ℂ f ᵥ* chainP (fun j => M.letterMatrix ℂ (gs j)) 0 r x) ∈ genD M Dl r := by
  have h := lemmaS_group (M := M) (Dl := Dl) r f gs
  rw [aeval_Top_expand (wts Dl φ) (Amat_eq_sum_tmat hφ), natDegree_chiZ] at h
  convert h using 3 with x
  exact K_cast hφ hr x

end Bridge

/-! ### Words in the free letters -/

section Words

variable {G α : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq α]
  {M : DFA α G} {Dl : Finset α} {φ : α → G}

theorem exists_word_of_pow (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) (j : ℕ) (y : G)
    (h : (cayleyMat (wts Dl φ) ^ j) 1 y ≠ 0) :
    ∃ l : List α, l.length = j ∧ (∀ a ∈ l, a ∈ Dl) ∧ ∀ q, M.evalFrom q l = q * y := by
  induction j generalizing y with
  | zero =>
    have hy : y = 1 := by
      by_contra hy
      apply h
      simp [Ne.symm hy]
    subst hy
    exact ⟨[], rfl, by simp, fun q => by simp⟩
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨l, hl, hlD, hlev⟩ := ih z (left_ne_zero_of_mul hz)
    have h2 := right_ne_zero_of_mul hz
    have hne : (Dl.filter fun a => φ a = z⁻¹ * y).Nonempty := by
      rw [← Finset.card_pos]
      simp only [cayleyMat] at h2
      exact Nat.pos_of_ne_zero (by exact_mod_cast h2)
    obtain ⟨a, ha⟩ := hne
    rw [Finset.mem_filter] at ha
    refine ⟨l ++ [a], by simp [hl], ?_, fun q => ?_⟩
    · intro b hb
      rw [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hlD b hb
      · exact ha.1
    · rw [DFA.evalFrom_append_singleton, hlev, hφ a ha.1, ha.2]
      group

/-- **Support of `K` (2).** If `K_r(x) ≠ 0` then each `x_i` is the product of a word `l_i` in
the free letters, with `r + Σ |l_i| ≤ n − 1`. -/
theorem exists_words_of_K_ne_zero (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) {r : ℕ}
    (hr : r ≤ Fintype.card G - 1) (x : Fin (r + 1) → G) (hK : K (wts Dl φ) r x ≠ 0) :
    ∃ ls : Fin (r + 1) → List α,
      (∀ k, (∀ a ∈ ls k, a ∈ Dl) ∧ ∀ q, M.evalFrom q (ls k) = q * x k) ∧
        r + ∑ k, (ls k).length ≤ Fintype.card G - 1 := by
  set w := wts Dl φ
  have hord : ∑ i, (R w (x i)).order ≤ ((Fintype.card G - 1 - r : ℕ) : ℕ∞) := by
    have h1 := PowerSeries.order_le _ hK
    have h2 := PowerSeries.le_order_mul
      (((charpolyRev (cayleyMat w) : ℤ[X]) : PowerSeries ℤ) * geomSer (∑ a, (w a : ℤ)))
      (∏ i, R w (x i))
    have h3 := PowerSeries.le_order_prod (fun i => R w (x i)) Finset.univ
    exact h3.trans (le_add_self.trans (h2.trans h1))
  have hfin : ∀ i, (R w (x i)).order ≠ ⊤ := by
    intro i h
    have := (Finset.single_le_sum (f := fun i => (R w (x i)).order)
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans hord
    rw [h] at this
    exact absurd this (by simp)
  have hword : ∀ i, ∃ l : List α, l.length = (R w (x i)).order.toNat ∧ (∀ a ∈ l, a ∈ Dl) ∧
      ∀ q, M.evalFrom q l = q * x i := by
    intro i
    have hne : R w (x i) ≠ 0 := fun h0 => hfin i (PowerSeries.order_eq_top.2 h0)
    have hc := PowerSeries.coeff_order hne
    simp only [R, PowerSeries.coeff_mk] at hc
    exact exists_word_of_pow hφ _ _ hc
  choose ls hlen hD hev using hword
  refine ⟨ls, fun k => ⟨hD k, hev k⟩, ?_⟩
  have hsum : ((∑ k, (ls k).length : ℕ) : ℕ∞) = ∑ i, (R w (x i)).order := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlen, ENat.natCast_toNat (hfin i)]
  have := hsum ▸ hord
  have h' : ∑ k, (ls k).length ≤ Fintype.card G - 1 - r := by exact_mod_cast this
  omega

theorem evalFrom_Dword (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) {l : List α}
    (hl : ∀ a ∈ l, a ∈ Dl) (q : G) : M.evalFrom q l = q * (l.map φ).prod := by
  induction l generalizing q with
  | nil => simp
  | cons b l ih =>
    rw [DFA.evalFrom_cons, ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)),
      hφ b (hl b (List.mem_cons_self ..))]
    simp [mul_assoc]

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

theorem ctrlD_of_Dword {l : List α} (hl : ∀ a ∈ l, a ∈ Dl) : ctrlD Dl l = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [ctrlD, ite_eq_left (hl b (List.mem_cons_self ..)),
      ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))]

theorem ctrlD_asm (gs : ℕ → α) :
    ∀ (i j : ℕ) (ls : Fin (j + 1) → List α), (∀ k, ∀ a ∈ ls k, a ∈ Dl) →
      ctrlD Dl (asm gs i j ls) ≤ j
  | _, 0, ls, h => by simp [asm, ctrlD_of_Dword (h 0)]
  | i, j + 1, ls, h => by
    have := ctrlD_asm gs (i + 1) j (Fin.tail ls) (fun k => h k.succ)
    simp only [asm, ctrlD_append, ctrlD, ctrlD_of_Dword (h 0)]
    split_ifs <;> omega

theorem wordMatrix_asm (gs : ℕ → α) :
    ∀ (i j : ℕ) (ls : Fin (j + 1) → List α) (x : Fin (j + 1) → G),
      (∀ k, ∀ q, M.evalFrom q (ls k) = q * x k) →
        M.wordMatrix ℂ (asm gs i j ls) = chainP (fun j => M.letterMatrix ℂ (gs j)) i j x
  | _, 0, ls, x, h => by
    ext a b
    simp [asm, chainP, tmat, DFA.wordMatrix_apply, h 0 a]
  | i, j + 1, ls, x, h => by
    simp only [asm, chainP, DFA.wordMatrix_append, DFA.wordMatrix_cons]
    have h0 : M.wordMatrix ℂ (ls 0) = tmat (x 0) := by
      ext a b
      simp [tmat, DFA.wordMatrix_apply, h 0 a]
    rw [wordMatrix_asm gs (i + 1) j (Fin.tail ls) (Fin.tail x) (fun k => h k.succ), h0,
      mul_assoc]

/-- Every word is `l_0 g_1 l_1 ⋯ g_r l_r` with free-letter segments `l_i` and controls `g_i`. -/
theorem exists_asm (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) (d : α) (w : List α) :
    ∃ r, r = ctrlD Dl w ∧ ∃ (gs : ℕ → α) (x : Fin (r + 1) → G) (ls : Fin (r + 1) → List α),
      (∀ k, (∀ a ∈ ls k, a ∈ Dl) ∧ ∀ q, M.evalFrom q (ls k) = q * x k) ∧ asm gs 0 r ls = w := by
  induction w with
  | nil =>
    exact ⟨0, rfl, fun _ => d, fun _ => 1, fun _ => [], fun k => ⟨by simp, fun q => by simp⟩,
      rfl⟩
  | cons b w ih =>
    obtain ⟨r, hr, gs, x, ls, hls, hw⟩ := ih
    by_cases hb : b ∈ Dl
    · refine ⟨r, by simp [ctrlD, hb, hr], gs, Function.update x 0 (φ b * x 0),
        Function.update ls 0 (b :: ls 0), fun k => ?_, by rw [asm_update_zero, hw]⟩
      by_cases hk : k = 0
      · subst hk
        simp only [Function.update_self]
        refine ⟨fun a ha => ?_, fun q => ?_⟩
        · rcases List.mem_cons.1 ha with rfl | ha
          · exact hb
          · exact (hls 0).1 a ha
        · rw [DFA.evalFrom_cons, (hls 0).2, hφ b hb, mul_assoc]
      · simp only [Function.update_of_ne hk]
        exact hls k
    · refine ⟨r + 1, by simp [ctrlD, hb, hr]; omega, consN b gs, Fin.cons 1 x, Fin.cons [] ls,
        fun k => ?_, ?_⟩
      · refine Fin.cases ?_ (fun k => ?_) k
        · exact ⟨by simp, fun q => by simp⟩
        · simpa using hls k
      · simp only [asm, Fin.cons_zero, Fin.tail_cons, List.nil_append]
        rw [show (1 : ℕ) = 0 + 1 from rfl, asm_consN, hw]
        rfl

end Words

/-! ### The induction -/

section Induction

variable {G α : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq α]
  {M : DFA α G} {Dl : Finset α} {φ : α → G}

/-- `genD (r + 1) ⊥ [S]` in pairing form. -/
def OrthD (M : DFA α G) (Dl : Finset α) (S : Set G) (r : ℕ) : Prop :=
  ∀ f w, ctrlD Dl w ≤ r → mu M S (f :: w) = mu M S w

theorem isPermutationLetter_of_mem (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) {b : α}
    (hb : b ∈ Dl) : M.IsPermutationLetter b := by
  constructor
  · intro x y h
    simp only [hφ b hb] at h
    exact mul_right_cancel h
  · intro y
    exact ⟨y * (φ b)⁻¹, by simp [hφ b hb]⟩

/-- Leftmost-control deletion. -/
theorem mu_eq_ncard_of_prev (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a) {S : Set G} {r : ℕ}
    (hprev : ∀ r' < r, OrthD M Dl S r') (x : List α) (hx : ctrlD Dl x ≤ r) :
    mu M S x = S.ncard := by
  induction x with
  | nil => simp [mu]
  | cons b x ih =>
    simp only [ctrlD] at hx
    by_cases hb : b ∈ Dl
    · rw [mu_cons_of_isPermutationLetter S (isPermutationLetter_of_mem hφ hb)]
      exact ih (by rw [ite_eq_left hb] at hx; omega)
    · rw [ite_eq_right hb] at hx
      rw [hprev (ctrlD Dl x) (by omega) b x le_rfl]
      exact ih (by omega)

theorem genD_orth {S : Set G} {r : ℕ} (hprev : ∀ r' < r, OrthD M Dl S r') :
    ∀ v ∈ genD M Dl r, v ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, w, hw, rfl⟩ := hx
    rw [uRow_wordMatrix_dotProduct, hprev (ctrlD Dl w) hw f w le_rfl, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

theorem ctrlD_take_le (w : List α) {p q : ℕ} (h : p ≤ q) :
    ctrlD Dl (w.take p) ≤ ctrlD Dl (w.take q) := by
  have := List.take_append_drop p (w.take q)
  rw [List.take_take, min_eq_left h] at this
  conv_rhs => rw [← this]
  rw [ctrlD_append]
  omega

/-- **Long words.** A word of length `L ≥ n − 1` pairs to zero if all shorter words with no more
controls do: its `L + 1` prefix rows are dependent in the `(n − 1)`-dimensional zero-sum space. -/
theorem pair_zero_of_long {S : Set G} (f : α) (w : List α)
    (hL : Fintype.card G - 1 ≤ w.length)
    (ih : ∀ w' : List α, ctrlD Dl w' ≤ ctrlD Dl w → w'.length < w.length →
      (uRow M ℂ f ᵥ* M.wordMatrix ℂ w') ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) = 0) :
    (uRow M ℂ f ᵥ* M.wordMatrix ℂ w) ⬝ᵥ S.indicator (fun _ => (1 : ℂ)) = 0 := by
  classical
  set L := w.length with hLdef
  set Z := LinearMap.ker (∑ q : G, LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) q)
  let x : Fin (L + 1) → G → ℂ := fun i => uRow M ℂ f ᵥ* M.wordMatrix ℂ (w.take i)
  have hxZ : ∀ i, x i ∈ Z := fun i =>
    genD_le_ker (M := M) (Dl := Dl) (L + 1)
      (Submodule.subset_span ⟨f, w.take i, by
        have := ctrlD_le_length Dl (w.take i)
        have := List.length_take_le i w
        omega, rfl⟩)
  let vec : Fin (L + 1) → Z := fun i => ⟨x i, hxZ i⟩
  have hdep : ¬ LinearIndependent ℂ vec := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    have : Module.finrank ℂ Z ≤ Fintype.card G - 1 := Undirected.finrank_Z_le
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
  · have h1 := ctrlD_take_le (Dl := Dl) w (le_of_lt hpq)
    have h2 := List.take_append_drop q.val w
    have h3 : ctrlD Dl w = ctrlD Dl (w.take q) + ctrlD Dl (w.drop q) := by
      rw [← ctrlD_append, h2]
    rw [ctrlD_append]
    omega
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

theorem closure_wts (hgen : Subgroup.closure (φ '' (Dl : Set α)) = ⊤) :
    Subgroup.closure {a | 0 < wts Dl φ a} = ⊤ := by
  have h : {a | 0 < wts Dl φ a} = φ '' (Dl : Set α) := by
    ext g
    simp only [Set.mem_ofPred_eq, wts, Finset.card_pos, Finset.filter_nonempty_iff,
      Set.mem_image, Finset.mem_coe]
  rw [h, hgen]

/-- **Short words, via Lemma S and Cayley-walk positivity.** -/
theorem mu_eq_of_short (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a)
    (hgen : Subgroup.closure (φ '' (Dl : Set α)) = ⊤) {S : Set G}
    (hshort : ∀ w : List α, w.length ≤ Fintype.card G → (M.wordPreimage w S).ncard ≤ S.ncard)
    {r : ℕ} (hprev : ∀ r' < r, OrthD M Dl S r') (f : α) (w : List α) (hwr : ctrlD Dl w = r)
    (hwlen : w.length + 2 ≤ Fintype.card G) : mu M S (f :: w) = mu M S w := by
  obtain ⟨r', hr', gs, x, ls, hls, rfl⟩ := exists_asm hφ f w
  have hrr : r' = r := hr'.trans hwr
  subst hrr
  have hlenw := length_asm gs 0 r' ls
  have hr_le : r' ≤ Fintype.card G - 1 := by omega
  set L : ℕ → Matrix G G ℂ := fun j => M.letterMatrix ℂ (gs j)
  set pr : (Fin (r' + 1) → G) → ℂ := fun x =>
    (uRow M ℂ f ᵥ* chainP L 0 r' x) ⬝ᵥ S.indicator (fun _ => (1 : ℂ))
  have hpair := genD_orth hprev _ (lemmaS_cayley hφ hr_le f gs)
  rw [sum_dotProduct] at hpair
  simp_rw [smul_dotProduct, smul_eq_mul] at hpair
  have hterm : ∀ x', ∃ m : ℕ, (K (wts Dl φ) r' x' : ℂ) * pr x' = -(m : ℂ) ∧
      (0 < K (wts Dl φ) r' x' → m = 0 → pr x' = 0) := by
    intro x'
    by_cases hK : K (wts Dl φ) r' x' = 0
    · exact ⟨0, by simp [hK], fun h => absurd hK (ne_of_gt h)⟩
    · obtain ⟨ls', hls', hlen'⟩ := exists_words_of_K_ne_zero hφ hr_le x' hK
      have hWm := wordMatrix_asm (M := M) gs 0 r' ls' x' (fun k => (hls' k).2)
      have hWlen := length_asm gs 0 r' ls'
      have hWc := ctrlD_asm (Dl := Dl) gs 0 r' ls' (fun k => (hls' k).1)
      have hpr : pr x' = (mu M S (f :: asm gs 0 r' ls') : ℂ) - mu M S (asm gs 0 r' ls') := by
        simp only [pr]
        rw [← hWm, uRow_wordMatrix_dotProduct]
      have hmuW := mu_eq_ncard_of_prev hφ hprev _ hWc
      have hmufW : mu M S (f :: asm gs 0 r' ls') ≤ S.ncard :=
        hshort _ (by simp only [List.length_cons]; omega)
      have hKpos : 0 < K (wts Dl φ) r' x' := lt_of_le_of_ne (K_nonneg _ _ _) (Ne.symm hK)
      have hKc : (((K (wts Dl φ) r' x').toNat : ℕ) : ℂ) = (K (wts Dl φ) r' x' : ℂ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hKpos.le]
      refine ⟨(K (wts Dl φ) r' x').toNat * (S.ncard - mu M S (f :: asm gs 0 r' ls')), ?_,
        fun _ hm => ?_⟩
      · rw [hpr, hmuW, Nat.cast_mul, Nat.cast_sub hmufW, hKc]
        ring
      · have h0 : S.ncard - mu M S (f :: asm gs 0 r' ls') = 0 := by
          rcases Nat.mul_eq_zero.1 hm with h | h
          · omega
          · exact h
        rw [hpr, hmuW, show mu M S (f :: asm gs 0 r' ls') = S.ncard by omega, sub_self]
  choose m hm1 hm2 using hterm
  rw [Finset.sum_congr rfl (fun x' _ => hm1 x'), Finset.sum_neg_distrib, neg_eq_zero,
    ← Nat.cast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at hpair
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
  have h0 := hm2 x hKx (hpair x (Finset.mem_univ _))
  have hwm := wordMatrix_asm (M := M) gs 0 r' ls x (fun k => (hls k).2)
  simp only [pr] at h0
  rw [← hwm, uRow_wordMatrix_dotProduct, sub_eq_zero] at h0
  exact_mod_cast h0

/-- **One level of the induction.** -/
theorem orth_level (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a)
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
          mu_eq_of_short hφ hgen hshort hprev f w (by omega) hsh, sub_self]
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
theorem extension (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a)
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
    | _ r ih => exact orth_level hφ hgen hcon' ih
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
theorem reset_bound (hφ : ∀ a ∈ Dl, ∀ x, M.step x a = x * φ a)
    (hgen : Subgroup.closure (φ '' (Dl : Set α)) = ⊤) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := reset_bound_of_extension M hM (Fintype.card G) fun S h0 h1 =>
    extension hφ hgen hM h0 h1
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
theorem cerny_of_translations {G α : Type*} [Group G] [Fintype G] [DecidableEq G]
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
  exact reset_bound hφ hgen hM

end Cerny.Multiscale.GroupDubuc
