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

public import Cerny.RegularClusters.Support.CayleyWalkHigher
public import Cerny.RegularClusters.Support.GroupCharpoly
public import Cerny.Core

@[expose] public section

/-!
# Regular clusters, part 5a: filtered Cayley–Hamilton for a fixed sequence of maps

The abstract linear algebra behind the bundled identity of the cluster-supported bridge. This is
the filtration form `GroupDubuc.lemmaS_abstract` (the group case of Steinberg's question, after
Dubuc's argument), rewritten over an arbitrary field `K` and an arbitrary `K`-module `V`, with
an operator `A` and an arbitrary sequence of maps `D_0, D_1, …` in place of the letter matrices.

## Contents

* `Tg A D`: the bidiagonal block operator on `ℕ → V`,
  `(T y)_0 = A y_0`, `(T y)_{j+1} = A y_{j+1} + D_j y_j`.
* `lemmaS_gen` (**filtered Cayley–Hamilton**): let `F_0 ≤ F_1 ≤ ⋯` be `A`-invariant, with
  `D_j F_j ⊆ F_{j+1}` and `D_j F_{j+1} ⊆ F_{j+2}`, and let `c_i(A)` map `F_{i+1}` into `F_i`
  for `i ≤ r`. Then for `u ∈ F_1`, the `r`-th component of `(c_0 ⋯ c_r Q)(T) (u, 0, 0, …)` lies
  in `F_r`. Compared with `GroupDubuc.lemmaS_abstract`, the off-diagonal maps need only move
  `F_j` and `F_{j+1}` up by one step (they may kill `F_j`).
* `flag_factor`: for an `A`-invariant `W` containing an `A`-invariant flag `F`,
  `χ(A|W) = c_0 ⋯ c_r · Q` with `c_i(A) F_{i+1} ⊆ F_i` (via `GroupDubuc.exists_factor`).
* `aeval_Tg_expand`: if `A = Σ_g w(g) P_g` for a right action `P` of a finite group `G`, then
  `p(T)(u, 0, …)_r = Σ_x (Σ_k p_k [t^k] t^r ∏_i R_{x_i}(t)) · u P_{x_0} D_0 P_{x_1} ⋯ D_{r−1} P_{x_r}`.
* `KN_cast_gen`: for `p = X^e P` with `(1 − dX) · rev P = rev χ(Cay)` and `e = N + r + 1 − m`,
  those weights are the higher-index Cayley kernel `K_{r,N}` (`CayleyWalk.KN`).
* `bundled_identity`: the combination, `Σ_x K_{r,N}(x) · u P_{x_0} D_0 ⋯ D_{r−1} P_{x_r} ∈ F_r`.

The one-cluster case of this circle of ideas is Zhu's theorem (arXiv:2607.19675); the question
for regular clusters is Steinberg's.
-/

set_option linter.unusedSectionVars false

namespace Cerny.Multiscale.RegularCluster.Bundle

open Polynomial Cerny.Multiscale.CayleyWalk

/-! ### The block operator -/

section TopGen

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `(T y)_0 = A y_0`, `(T y)_{j+1} = A y_{j+1} + D_j y_j`. -/
def TgFun (A : V →ₗ[K] V) (D : ℕ → V →ₗ[K] V) (y : ℕ → V) : ℕ → V
  | 0 => A (y 0)
  | j + 1 => A (y (j + 1)) + D j (y j)

/-- The bidiagonal block operator. -/
def Tg (A : V →ₗ[K] V) (D : ℕ → V →ₗ[K] V) : Module.End K (ℕ → V) where
  toFun := TgFun A D
  map_add' y z := by
    funext j
    cases j with
    | zero => simp [TgFun]
    | succ j => simp only [TgFun, Pi.add_apply, map_add]; abel
  map_smul' c y := by
    funext j
    cases j <;> simp [TgFun, smul_add]

variable (A : V →ₗ[K] V) (D : ℕ → V →ₗ[K] V)

theorem Tg_zero (y : ℕ → V) : Tg A D y 0 = A (y 0) := rfl

theorem Tg_succ (y : ℕ → V) (j : ℕ) : Tg A D y (j + 1) = A (y (j + 1)) + D j (y j) := rfl

theorem aeval_mem_of_inv' {E : Type*} [AddCommGroup E] [Module K E] (T : Module.End K E)
    (N : Submodule K E) (hN : ∀ y ∈ N, T y ∈ N) (p : K[X]) {y : E} (hy : y ∈ N) :
    aeval T p y ∈ N := by
  have hpow : ∀ k, ∀ y ∈ N, (T ^ k) y ∈ N := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [pow_succ', mul_apply_eq_comp]; exact hN _ (ih y hy)
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun k _ => by
    rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hpow k y hy)

theorem Tg_pow_single (i : ℕ) (v : V) (m : ℕ) :
    (∀ j < i, (Tg A D ^ m) (Pi.single i v) j = 0) ∧
      (Tg A D ^ m) (Pi.single i v) i = (A ^ m) v := by
  induction m with
  | zero =>
    refine ⟨fun j hj => ?_, ?_⟩
    · simp [Nat.ne_of_lt hj]
    · simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero => rw [Tg_zero, ih.1 0 hj, map_zero]
      | succ j =>
        rw [Tg_succ, ih.1 (j + 1) hj, ih.1 j (by omega), map_zero, map_zero, add_zero]
    · rw [pow_succ', mul_apply_eq_comp]
      cases i with
      | zero => rw [Tg_zero, ih.2]
      | succ i => rw [Tg_succ, ih.2, ih.1 i (by omega), map_zero, add_zero]

theorem aeval_Tg_single_self (i : ℕ) (v : V) (p : K[X]) :
    aeval (Tg A D) p (Pi.single i v) i = aeval A p v := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, (Tg_pow_single A D i v k).2]

variable (F : ℕ → Submodule K V)

/-- `𝒰_i = {y : y_j ∈ F (j + [j ≥ i])}`. -/
def Ufl (i : ℕ) : Submodule K (ℕ → V) :=
  Submodule.pi Set.univ fun j => F (j + if j < i then 0 else 1)

theorem mem_Ufl {i : ℕ} {y : ℕ → V} :
    y ∈ Ufl F i ↔ ∀ j, y j ∈ F (j + if j < i then 0 else 1) := by
  simp [Ufl, Submodule.mem_pi]

variable {A D F}

theorem Ufl_inv (hmono : Monotone F) (hA : ∀ j, ∀ v ∈ F j, A v ∈ F j)
    (hD1 : ∀ j, ∀ v ∈ F j, D j v ∈ F (j + 1)) (hD2 : ∀ j, ∀ v ∈ F (j + 1), D j v ∈ F (j + 2))
    (i : ℕ) : ∀ y ∈ Ufl F i, Tg A D y ∈ Ufl F i := by
  intro y hy
  rw [mem_Ufl] at hy ⊢
  intro j
  cases j with
  | zero => rw [Tg_zero]; exact hA _ _ (hy 0)
  | succ j =>
    rw [Tg_succ]
    refine add_mem (hA _ _ (hy (j + 1))) ?_
    have hyj := hy j
    by_cases hji : j < i
    · rw [ite_eq_left hji, add_zero] at hyj
      exact hmono (by split_ifs <;> omega) (hD1 j _ hyj)
    · rw [ite_eq_right hji] at hyj
      have := hD2 j _ hyj
      rwa [ite_eq_right (by omega)]

theorem Ufl_step (hmono : Monotone F) (hA : ∀ j, ∀ v ∈ F j, A v ∈ F j)
    (hD1 : ∀ j, ∀ v ∈ F j, D j v ∈ F (j + 1)) (hD2 : ∀ j, ∀ v ∈ F (j + 1), D j v ∈ F (j + 2))
    {i : ℕ} {c : K[X]} (hc : ∀ v ∈ F (i + 1), aeval A c v ∈ F i) {y : ℕ → V}
    (hy : y ∈ Ufl F i) : aeval (Tg A D) c y ∈ Ufl F (i + 1) := by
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
  have e1 := aeval_mem_of_inv' _ _ (Ufl_inv hmono hA hD1 hD2 (i + 1)) c h1
  have e2 := aeval_mem_of_inv' _ _ (Ufl_inv hmono hA hD1 hD2 i) c h2
  rw [hsplit, map_add, mem_Ufl]
  rw [mem_Ufl] at e1 e2
  intro j
  refine add_mem (e1 j) ?_
  by_cases hj : j = i
  · subst hj
    rw [aeval_Tg_single_self]
    simpa using hc _ (by simpa using hy' j)
  · have := e2 j
    rwa [show (if j < i then 0 else 1) = (if j < i + 1 then 0 else 1) by
      split_ifs <;> omega] at this

/-- **Filtered Cayley–Hamilton (Lemma S, abstract form).** -/
theorem lemmaS_gen (hmono : Monotone F) (hA : ∀ j, ∀ v ∈ F j, A v ∈ F j)
    (hD1 : ∀ j, ∀ v ∈ F j, D j v ∈ F (j + 1)) (hD2 : ∀ j, ∀ v ∈ F (j + 1), D j v ∈ F (j + 2))
    (c : ℕ → K[X]) (r : ℕ) (hc : ∀ i < r + 1, ∀ v ∈ F (i + 1), aeval A (c i) v ∈ F i)
    (Q : K[X]) {u : V} (hu : u ∈ F 1) :
    aeval (Tg A D) ((∏ i ∈ Finset.range (r + 1), c i) * Q) (Pi.single 0 u) r ∈ F r := by
  have key : ∀ k ≤ r + 1,
      aeval (Tg A D) (∏ i ∈ Finset.range k, c i) (Pi.single 0 u) ∈ Ufl F k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Finset.prod_range_zero, map_one, one_apply_eq_self, mem_Ufl]
      intro j
      cases j with
      | zero => simpa using hu
      | succ j => simp
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, mul_comm, map_mul, mul_apply_eq_comp]
      exact Ufl_step hmono hA hD1 hD2 (hc k (by omega)) (ih (by omega))
  have h := aeval_mem_of_inv' _ _ (Ufl_inv hmono hA hD1 hD2 (r + 1)) Q (key (r + 1) le_rfl)
  rw [mul_comm, map_mul, mul_apply_eq_comp]
  have := (mem_Ufl F).1 h r
  simpa using this

end TopGen

/-! ### The flag factorization -/

section Flag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Flag factorization.** For an `A`-invariant `W` containing an `A`-invariant flag `F`,
`χ(A|W) = c_0 ⋯ c_r · Q` with `c_i(A) F_{i+1} ⊆ F_i`. -/
theorem flag_factor (A : V →ₗ[K] V) (W : Submodule K V) (hW : W ≤ W.comap A)
    (F : ℕ → Submodule K V) (hmono : Monotone F) (hFW : ∀ i, F i ≤ W)
    (hF : ∀ i, F i ≤ (F i).comap A) (r : ℕ) :
    ∃ (c : ℕ → K[X]) (Q : K[X]), (A.restrict hW).charpoly =
      (∏ i ∈ Finset.range (r + 1), c i) * Q ∧ ∀ i, ∀ v ∈ F (i + 1), aeval A (c i) v ∈ F i := by
  choose c hc1 hc2 using fun i => GroupDubuc.exists_factor A (hmono (Nat.le_succ i)) (hF i)
    (hF (i + 1))
  have hchi : ∀ k, (A.restrict (hF k)).charpoly =
      (A.restrict (hF 0)).charpoly * ∏ i ∈ Finset.range k, c i := by
    intro k
    induction k with
    | zero => rw [Finset.prod_range_zero, mul_one]
    | succ k ih => rw [hc1 k, ih, Finset.prod_range_succ, mul_assoc]
  obtain ⟨q, hq1, -⟩ := GroupDubuc.exists_factor A (hFW (r + 1)) (hF (r + 1)) hW
  refine ⟨c, (A.restrict (hF 0)).charpoly * q, ?_, hc2⟩
  rw [hq1, hchi]
  ring

end Flag

/-! ### Expansion along a right action of a finite group -/

section Expand

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable (P : G → V →ₗ[K] V) (D : ℕ → V →ₗ[K] V)

/-- `u ↦ u P_{x_0} D_i P_{x_1} D_{i+1} ⋯ D_{i+j−1} P_{x_j}`. -/
def chainV : (i j : ℕ) → (Fin (j + 1) → G) → V →ₗ[K] V
  | _, 0, x => P (x 0)
  | i, j + 1, x => (chainV (i + 1) j (Fin.tail x)).comp ((D i).comp (P (x 0)))

theorem chainV_zero (i : ℕ) (x : Fin 1 → G) (v : V) : chainV P D i 0 x v = P (x 0) v := rfl

theorem chainV_succ (i j : ℕ) (x : Fin (j + 2) → G) (v : V) :
    chainV P D i (j + 1) x v = chainV P D (i + 1) j (Fin.tail x) (D i (P (x 0) v)) := rfl

variable {P}

theorem chainV_P (hP : ∀ g h v, P h (P g v) = P (g * h) v) (g : G) (i j : ℕ)
    (x : Fin (j + 1) → G) (v : V) :
    chainV P D i j x (P g v) = chainV P D i j (Function.update x 0 (g * x 0)) v := by
  cases j with
  | zero => simp [chainV_zero, hP]
  | succ j =>
    simp only [chainV_succ, Function.update_self, Fin.tail_update_zero, hP]

theorem chainV_cons_one (hP1 : ∀ v, P 1 v = v) (i j : ℕ) (x : Fin (j + 1) → G) (v : V) :
    chainV P D i (j + 1) (Fin.cons 1 x) v = chainV P D (i + 1) j x (D i v) := by
  simp [chainV_succ, hP1]

variable (w : G → ℕ)

theorem first_term' (hP : ∀ g h v, P h (P g v) = P (g * h) v) {A : V →ₗ[K] V}
    (hA : A = ∑ g, (w g : K) • P g) (m i j : ℕ) (v : V) :
    ∑ x : Fin (j + 1) → G, (GroupDubuc.cw w m j x : K) • chainV P D i j x (A v) =
      ∑ x : Fin (j + 1) → G, (∑ g, (w g : K) *
        GroupDubuc.cw w m j (Function.update x 0 (g⁻¹ * x 0))) • chainV P D i j x v := by
  have h1 : ∀ x, chainV P D i j x (A v) =
      ∑ g, (w g : K) • chainV P D i j (GroupDubuc.upd0 g j x) v := by
    intro x
    rw [hA, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [LinearMap.smul_apply, map_smul, chainV_P D hP]
    rfl
  calc ∑ x : Fin (j + 1) → G, (GroupDubuc.cw w m j x : K) • chainV P D i j x (A v)
      = ∑ x : Fin (j + 1) → G, ∑ g, ((GroupDubuc.cw w m j x : K) * w g) •
          chainV P D i j (GroupDubuc.upd0 g j x) v := by
        simp_rw [h1, Finset.smul_sum, smul_smul]
    _ = ∑ g, ∑ x : Fin (j + 1) → G, ((GroupDubuc.cw w m j x : K) * w g) •
          chainV P D i j (GroupDubuc.upd0 g j x) v := Finset.sum_comm
    _ = ∑ g, ∑ x : Fin (j + 1) → G,
          ((GroupDubuc.cw w m j ((GroupDubuc.upd0 g j).symm x) : K) * w g) •
            chainV P D i j x v := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Equiv.sum_comp (GroupDubuc.upd0 g j)
          (fun x => ((GroupDubuc.cw w m j ((GroupDubuc.upd0 g j).symm x) : K) * w g) •
            chainV P D i j x v)]
        simp only [Equiv.symm_apply_apply]
    _ = ∑ x : Fin (j + 1) → G, ∑ g,
          ((GroupDubuc.cw w m j ((GroupDubuc.upd0 g j).symm x) : K) * w g) •
            chainV P D i j x v := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [mul_comm]
        rfl

theorem second_term' (hP1 : ∀ v, P 1 v = v) (m i j : ℕ) (v : V) :
    ∑ x : Fin (j + 1) → G, (GroupDubuc.cw w m j x : K) • chainV P D (i + 1) j x (D i v) =
      ∑ x : Fin (j + 2) → G, (if x 0 = 1 then (GroupDubuc.cw w m j (Fin.tail x) : K) else 0) •
        chainV P D i (j + 1) x v := by
  rw [Cerny.Core.sum_pi_succ (J := G) (β := V) (j + 1)]
  rw [Finset.sum_eq_single (1 : G)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.cons_zero, ite_eq_left rfl, Fin.tail_cons, chainV_cons_one D hP1]
  · intro a _ ha
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Fin.cons_zero, ite_eq_right ha, zero_smul]
  · simp

theorem Tg_single (A : V →ₗ[K] V) (i : ℕ) (v : V) :
    Tg A D (Pi.single i v) = Pi.single i (A v) + Pi.single (i + 1) (D i v) := by
  funext j
  cases j with
  | zero =>
    rw [Tg_zero, Pi.add_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [Ne.symm hi]
  | succ j =>
    rw [Tg_succ, Pi.add_apply]
    by_cases h1 : j + 1 = i
    · subst h1; simp
    · by_cases h2 : j = i
      · subst h2; simp
      · simp [h1, h2]

theorem Tg_pow_expand (hP : ∀ g h v, P h (P g v) = P (g * h) v) (hP1 : ∀ v, P 1 v = v)
    {A : V →ₗ[K] V} (hA : A = ∑ g, (w g : K) • P g) (m : ℕ) : ∀ (i j : ℕ) (v : V),
    (Tg A D ^ m) (Pi.single i v) (i + j) =
      ∑ x : Fin (j + 1) → G, (GroupDubuc.cw w m j x : K) • chainV P D i j x v := by
  induction m with
  | zero =>
    intro i j v
    cases j with
    | zero =>
      rw [pow_zero, one_apply_eq_self, add_zero, Pi.single_eq_same,
        Cerny.Core.sum_pi_succ (J := G) (β := V) 0,
        Finset.sum_eq_single (1 : G)]
      · rw [Fintype.sum_unique]
        simp [GroupDubuc.cw, CayleyWalk.R, chainV_zero, hP1]
      · intro a _ ha
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [GroupDubuc.cw, CayleyWalk.R, Ne.symm ha]
      · simp
    | succ j =>
      rw [pow_zero, one_apply_eq_self, Pi.single_apply, ite_eq_right (by omega)]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [GroupDubuc.cw, PowerSeries.coeff_X_pow_mul']
  | succ m ih =>
    intro i j v
    rw [pow_succ, mul_apply_eq_comp, Tg_single, map_add, Pi.add_apply, ih i j (A v),
      first_term' D w hP hA]
    cases j with
    | zero =>
      rw [(Tg_pow_single A D (i + 1) _ m).1 (i + 0) (by omega), add_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [GroupDubuc.cw_succ_zero]
      push_cast
      rfl
    | succ j =>
      rw [show i + (j + 1) = i + 1 + j by omega, ih (i + 1) j, second_term' D w hP1,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← add_smul, GroupDubuc.cw_succ_succ]
      push_cast
      split_ifs <;> simp

theorem aeval_Tg_expand (hP : ∀ g h v, P h (P g v) = P (g * h) v) (hP1 : ∀ v, P 1 v = v)
    {A : V →ₗ[K] V} (hA : A = ∑ g, (w g : K) • P g) (p : K[X]) (u : V) (r : ℕ) :
    aeval (Tg A D) p (Pi.single 0 u) r =
      ∑ x : Fin (r + 1) → G,
        (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (GroupDubuc.cw w k r x : K)) •
          chainV P D 0 r x u := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  have h := fun k => Tg_pow_expand D w hP hP1 hA k 0 r u
  simp only [zero_add] at h
  simp_rw [LinearMap.smul_apply, Pi.smul_apply, h, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end Expand

/-! ### The weights are the Cayley kernel `K_{r,N}` -/

section KNcast

variable {K : Type*} [Field K]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem coeff_reflect_mul' (p : K[X]) (N : ℕ) (F : PowerSeries K) :
    PowerSeries.coeff N ((reflect N p : PowerSeries K) * F) =
      ∑ k ∈ Finset.range (N + 1), p.coeff k * PowerSeries.coeff k F := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i ((reflect N p : PowerSeries K)) * PowerSeries.coeff j F),
    ← Finset.sum_range_reflect (fun k => p.coeff k * PowerSeries.coeff k F) (N + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [Polynomial.coeff_coe, coeff_reflect, revAt_le (by omega)]
  congr 2

theorem reflect_X_pow_mul (P : K[X]) {e M : ℕ} (hP : P.natDegree ≤ M) :
    reflect (e + M) (X ^ e * P) = reflect M P := by
  rw [reflect_mul _ _ (natDegree_X_pow_le e) hP, reflect_monomial, revAt_le le_rfl,
    Nat.sub_self, pow_zero, one_mul]

variable (w : G → ℕ)

/-- **The weights are the Cayley kernel.** If `(1 − dX) · rev_{m−1} P = rev χ(Cay_w)` (over
`K`) and `N + r + 1 ≥ m`, then for `p = X^{N+r+1−m} P`,
`Σ_k p_k [t^k] t^r ∏_i R_{x_i}(t) = K_{r,N}(x)`. -/
theorem KN_cast_gen {P : K[X]} (hdeg : P.natDegree ≤ Fintype.card G - 1)
    (hrev : (Matrix.charpolyRev (cayleyMat w)).map (Int.castRingHom K) =
      (1 - C ((∑ a, (w a : ℤ) : ℤ) : K) * X) * reflect (Fintype.card G - 1) P)
    (r N : ℕ) (hN : Fintype.card G ≤ N + r + 1) (x : Fin (r + 1) → G) :
    ∑ k ∈ Finset.range ((X ^ (N + r + 1 - Fintype.card G) * P).natDegree + 1),
        (X ^ (N + r + 1 - Fintype.card G) * P).coeff k * (GroupDubuc.cw w k r x : K) =
      (KN w r N x : K) := by
  set m := Fintype.card G
  set e := N + r + 1 - m
  set p : K[X] := X ^ e * P
  set Pm : PowerSeries ℤ →+* PowerSeries K := PowerSeries.map (Int.castRingHom K)
  have hm : 0 < m := Fintype.card_pos
  have hNr : N + r = e + (m - 1) := by omega
  have hpdeg : p.natDegree ≤ N + r := by
    rw [hNr]
    exact (natDegree_mul_le).trans (add_le_add (natDegree_X_pow_le e) hdeg)
  have hmapcoe : ∀ q : ℤ[X], Pm (q : PowerSeries ℤ) =
      ((q.map (Int.castRingHom K) : K[X]) : PowerSeries K) := by
    intro q
    ext j
    simp [Pm, PowerSeries.coeff_map, Polynomial.coeff_coe]
  set d : ℤ := ∑ a, (w a : ℤ)
  have hgeom : ((1 - C (d : K) * X : K[X]) : PowerSeries K) * Pm (geomSer d) = 1 := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, sub_mul, one_mul, mul_assoc]
    ext j
    rcases j with _ | j
    · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_map,
        geomSer, PowerSeries.coeff_mk]
      simp
    · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp [Pm, geomSer, PowerSeries.coeff_map, pow_succ]
      ring
  have e1 : (KN w r N x : K) = PowerSeries.coeff N (Pm
      (((Matrix.charpolyRev (cayleyMat w) : ℤ[X]) : PowerSeries ℤ) * geomSer d *
        ∏ i, CayleyWalk.R w (x i))) := by
    rw [PowerSeries.coeff_map]
    rfl
  have e2 : ∀ k, (GroupDubuc.cw w k r x : K) =
      PowerSeries.coeff k (PowerSeries.X ^ r * ∏ i, Pm (CayleyWalk.R w (x i))) := by
    intro k
    rw [GroupDubuc.cw, show PowerSeries.X ^ r * ∏ i, Pm (CayleyWalk.R w (x i)) =
      Pm (PowerSeries.X ^ r * ∏ i, CayleyWalk.R w (x i)) by
        rw [map_mul, map_pow, PowerSeries.map_X, map_prod], PowerSeries.coeff_map]
    rfl
  have hsum : ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (GroupDubuc.cw w k r x : K) =
      ∑ k ∈ Finset.range (N + r + 1), p.coeff k * (GroupDubuc.cw w k r x : K) := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k hk hk' => ?_
    rw [coeff_eq_zero_of_natDegree_lt (by simp at hk'; omega), zero_mul]
  rw [hsum, e1, map_mul Pm, map_mul Pm, hmapcoe, hrev, Polynomial.coe_mul,
    mul_comm (((1 - C (d : K) * X : K[X]) : PowerSeries K)), mul_assoc
    ((reflect (m - 1) P : K[X]) : PowerSeries K), hgeom, mul_one, map_prod Pm]
  simp_rw [e2]
  rw [← coeff_reflect_mul' p (N + r), mul_left_comm, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by omega), Nat.add_sub_cancel, hNr, reflect_X_pow_mul P hdeg]

end KNcast

/-! ### The bundled identity -/

section Bundled

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **The bundled identity (abstract form).** Let `P` be a right action of `G` on `V`,
`A = Σ_g w(g) P_g`, `F` an `A`-invariant flag with `D_j F_j ⊆ F_{j+1}`, `D_j F_{j+1} ⊆ F_{j+2}`,
and `P_χ = c_0 ⋯ c_r Q` with `c_i(A) F_{i+1} ⊆ F_i`, where
`(1 − dX) rev_{m−1} P_χ = rev χ(Cay_w)`. Then for `u ∈ F_1` and `N + r + 1 ≥ m`:
`Σ_x K_{r,N}(x) · u P_{x_0} D_0 P_{x_1} ⋯ D_{r−1} P_{x_r} ∈ F_r`. -/
theorem bundled_identity (P : G → V →ₗ[K] V) (hP : ∀ g h v, P h (P g v) = P (g * h) v)
    (hP1 : ∀ v, P 1 v = v) (w : G → ℕ) {A : V →ₗ[K] V} (hA : A = ∑ g, (w g : K) • P g)
    (D : ℕ → V →ₗ[K] V) (F : ℕ → Submodule K V) (hmono : Monotone F)
    (hAF : ∀ j, ∀ v ∈ F j, A v ∈ F j)
    (hD1 : ∀ j, ∀ v ∈ F j, D j v ∈ F (j + 1)) (hD2 : ∀ j, ∀ v ∈ F (j + 1), D j v ∈ F (j + 2))
    (r : ℕ) (c : ℕ → K[X]) (hc : ∀ i < r + 1, ∀ v ∈ F (i + 1), aeval A (c i) v ∈ F i)
    {Pχ Q : K[X]} (hχ : Pχ = (∏ i ∈ Finset.range (r + 1), c i) * Q)
    (hdeg : Pχ.natDegree ≤ Fintype.card G - 1)
    (hrev : (Matrix.charpolyRev (cayleyMat w)).map (Int.castRingHom K) =
      (1 - C ((∑ a, (w a : ℤ) : ℤ) : K) * X) * reflect (Fintype.card G - 1) Pχ)
    (N : ℕ) (hN : Fintype.card G ≤ N + r + 1) {u : V} (hu : u ∈ F 1) :
    ∑ x : Fin (r + 1) → G, (KN w r N x : K) • chainV P D 0 r x u ∈ F r := by
  have h := lemmaS_gen hmono hAF hD1 hD2 c r hc (X ^ (N + r + 1 - Fintype.card G) * Q) hu
  rw [show (∏ i ∈ Finset.range (r + 1), c i) * (X ^ (N + r + 1 - Fintype.card G) * Q) =
      X ^ (N + r + 1 - Fintype.card G) * Pχ by rw [hχ]; ring,
    aeval_Tg_expand D w hP hP1 hA] at h
  rwa [Finset.sum_congr rfl fun x _ => by rw [KN_cast_gen w hdeg hrev r N hN x]] at h

end Bundled

end Cerny.Multiscale.RegularCluster.Bundle
