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

public import Cerny.Core
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# One-cluster automata: relative extension by filtered Cayley–Hamilton
-/

set_option linter.unusedSectionVars false

namespace Cerny.Multiscale.OneCluster

open Polynomial

section Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A submodule stable under `f` is stable under every polynomial in `f`. -/
theorem aeval_mem_of_stable (f : Module.End K V) (N : Submodule K V)
    (hN : ∀ y ∈ N, f y ∈ N) (p : K[X]) : ∀ y ∈ N, aeval f p y ∈ N := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro y hy
    rw [aeval_C, Module.algebraMap_end_apply]
    exact N.smul_mem a hy
  | add p q hp hq =>
    intro y hy
    rw [map_add, LinearMap.add_apply]
    exact N.add_mem (hp y hy) (hq y hy)
  | monomial k a ih =>
    intro y hy
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp]
    exact ih _ (hN y hy)

/-- Intertwining maps commute with polynomials. -/
theorem aeval_intertwine {W : Type*} [AddCommGroup W] [Module K W] (φ : V →ₗ[K] W)
    (g : Module.End K V) (h : Module.End K W) (hc : ∀ x, φ (g x) = h (φ x)) (p : K[X]) :
    ∀ x, φ (aeval g p x) = aeval h p (φ x) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro x
    simp [aeval_C, Module.algebraMap_end_apply]
  | add p q hp hq =>
    intro x
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k a ih =>
    intro x
    have e1 : aeval g (C a * X ^ (k + 1)) x = aeval g (C a * X ^ k) (g x) := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp]
    have e2 : aeval h (C a * X ^ (k + 1)) (φ x) = aeval h (C a * X ^ k) (h (φ x)) := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp]
    rw [e1, e2, ih, hc]

end Linear

/-! ### Characteristic polynomials along an invariant flag -/

section Charpoly

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `T` restricted to an invariant subspace `B`. -/
def res (T : Module.End K V) (B : Submodule K V) (hB : B ≤ B.comap T) : Module.End K B :=
  T.restrict (p := B) (q := B) hB

/-- Multiplicativity of the characteristic polynomial: `χ_V = χ_W · χ_{V/W}` for an invariant
subspace `W`. -/
theorem charpoly_mul_quot [Infinite K] (f : Module.End K V) (W : Submodule K V)
    (hW : W ≤ W.comap f) :
    f.charpoly = (res f W hW).charpoly * (W.mapQ W f hW).charpoly := by
  apply Polynomial.funext
  intro c
  rw [eval_mul, LinearMap.eval_charpoly, LinearMap.eval_charpoly, LinearMap.eval_charpoly]
  set g : Module.End K V := algebraMap K _ c - f with hgdef
  have hg : W ≤ W.comap g := by
    intro x hx
    simp only [Submodule.mem_comap, g, LinearMap.sub_apply, Module.algebraMap_end_apply]
    exact W.sub_mem (W.smul_mem c hx) (hW hx)
  rw [LinearMap.det_eq_det_mul_det W g hg]
  congr 2
  · ext x
    simp [g, Module.algebraMap_end_apply]

/-- `A ∩ B`, seen inside `B`, is stable under `T|_B`. -/
theorem comap_subtype_stable (T : Module.End K V) {A B : Submodule K V} (hA : A ≤ A.comap T)
    (hB : B ≤ B.comap T) :
    A.comap B.subtype ≤ (A.comap B.subtype).comap (res T B hB) := by
  intro x hx
  simp only [Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
  exact hA hx

/-- The characteristic polynomial of `T` on the subquotient `B / A`. -/
noncomputable def sqPoly (T : Module.End K V) (A B : Submodule K V) (hA : A ≤ A.comap T)
    (hB : B ≤ B.comap T) : K[X] :=
  ((A.comap B.subtype).mapQ (A.comap B.subtype) (res T B hB)
    (comap_subtype_stable T hA hB)).charpoly

/-- Cayley–Hamilton on a subquotient: `χ_{B/A}(T)` maps `B` into `A`. -/
theorem aeval_sqPoly_mem (T : Module.End K V) {A B : Submodule K V} (hA : A ≤ A.comap T)
    (hB : B ≤ B.comap T) {v : V} (hv : v ∈ B) : aeval T (sqPoly T A B hA hB) v ∈ A := by
  set N := A.comap B.subtype
  set g := res T B hB
  set Q := N.mapQ N g (comap_subtype_stable T hA hB)
  let x : B := ⟨v, hv⟩
  have h1 : aeval Q (sqPoly T A B hA hB) = 0 := LinearMap.aeval_self_charpoly Q
  have h2 := aeval_intertwine N.mkQ g Q (fun y => (Submodule.mapQ_apply _ _ _ y).symm)
    (sqPoly T A B hA hB) x
  rw [h1, LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
  have h3 := aeval_intertwine B.subtype g T (fun y => rfl) (sqPoly T A B hA hB) x
  have : aeval T (sqPoly T A B hA hB) v = B.subtype (aeval g (sqPoly T A B hA hB) x) := h3.symm
  rw [this]
  exact h2

/-- `χ_B = χ_A · χ_{B/A}` for invariant `A ≤ B`. -/
theorem charpoly_restrict_mul [Infinite K] (T : Module.End K V) {A B : Submodule K V}
    (hAB : A ≤ B) (hA : A ≤ A.comap T) (hB : B ≤ B.comap T) :
    (res T B hB).charpoly = (res T A hA).charpoly * sqPoly T A B hA hB := by
  rw [charpoly_mul_quot (res T B hB) (A.comap B.subtype) (comap_subtype_stable T hA hB)]
  congr 1
  rw [← LinearEquiv.charpoly_conj (Submodule.comapSubtypeEquivOfLe hAB)]
  congr 1

end Charpoly

/-! ### Filtered Cayley–Hamilton -/

section FCH

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The term `y_{i−1} ↦ y_{i−1} B_i` of the block operator. -/
def prevTerm (B : ℕ → Module.End K V) : ℕ → ((ℕ → V) →ₗ[K] V)
  | 0 => 0
  | j + 1 => B (j + 1) ∘ₗ LinearMap.proj j

/-- The block bidiagonal operator `(y_i) ↦ (y_i T + y_{i−1} B_i)`. Its powers applied to
`(v, 0, 0, …)` are the interleaved words `v T^{h_0} B_1 T^{h_1} ⋯`. -/
def blockOp (T : Module.End K V) (B : ℕ → Module.End K V) : Module.End K (ℕ → V) :=
  LinearMap.pi fun i => T ∘ₗ LinearMap.proj i + prevTerm B i

@[simp] theorem blockOp_zero (T : Module.End K V) (B : ℕ → Module.End K V) (y : ℕ → V) :
    blockOp T B y 0 = T (y 0) := by
  simp [blockOp, prevTerm]

@[simp] theorem blockOp_succ (T : Module.End K V) (B : ℕ → Module.End K V) (y : ℕ → V) (i : ℕ) :
    blockOp T B y (i + 1) = T (y (i + 1)) + B (i + 1) (y i) := by
  simp [blockOp, prevTerm]

/-- `L_{i−1}`, with `L_{−1} = 0`. -/
def Lm (L : ℕ → Submodule K V) : ℕ → Submodule K V
  | 0 => ⊥
  | j + 1 => L j

/-- Slot spaces: `L_{i−1}` before `k`, `L_i` from `k` on. -/
def Ws (L : ℕ → Submodule K V) (k i : ℕ) : Submodule K V := if i < k then Lm L i else L i

/-- `W_k = Π_i Ws k i`. -/
def Wk (L : ℕ → Submodule K V) (k : ℕ) : Submodule K (ℕ → V) := Submodule.pi Set.univ (Ws L k)

variable {T : Module.End K V} {B : ℕ → Module.End K V} {L : ℕ → Submodule K V}

theorem Lm_le (hmono : ∀ j, L j ≤ L (j + 1)) (i : ℕ) : Lm L i ≤ L i := by
  cases i with
  | zero => exact bot_le
  | succ j => exact hmono j

theorem Ws_le (hmono : ∀ j, L j ≤ L (j + 1)) (k i : ℕ) : Ws L k i ≤ L i := by
  unfold Ws
  split_ifs
  · exact Lm_le hmono i
  · exact le_rfl

theorem T_Lm (hT : ∀ j, ∀ v ∈ L j, T v ∈ L j) {i : ℕ} {v : V} (hv : v ∈ Lm L i) :
    T v ∈ Lm L i := by
  cases i with
  | zero =>
    rw [Lm, Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  | succ j => exact hT j v hv

theorem B_Lm (hB : ∀ i j, ∀ v ∈ L j, B i v ∈ L (j + 1)) (b : ℕ) {i : ℕ} {v : V}
    (hv : v ∈ Lm L i) : B b v ∈ Lm L (i + 1) := by
  cases i with
  | zero =>
    rw [Lm, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact Submodule.zero_mem _
  | succ j => exact hB b j v hv

theorem T_Ws (hT : ∀ j, ∀ v ∈ L j, T v ∈ L j) {k i : ℕ} {v : V} (hv : v ∈ Ws L k i) :
    T v ∈ Ws L k i := by
  unfold Ws at hv ⊢
  split_ifs at hv ⊢
  · exact T_Lm hT hv
  · exact hT i v hv

theorem B_Ws (hB : ∀ i j, ∀ v ∈ L j, B i v ∈ L (j + 1)) (hmono : ∀ j, L j ≤ L (j + 1))
    (b : ℕ) {k i : ℕ} {v : V} (hv : v ∈ Ws L k i) : B b v ∈ Ws L k (i + 1) := by
  by_cases hik : i + 1 < k
  · have hv' : v ∈ Lm L i := by
      unfold Ws at hv
      rwa [ite_eq_left (by omega)] at hv
    unfold Ws
    rw [ite_eq_left hik]
    exact B_Lm hB b hv'
  · unfold Ws
    rw [ite_eq_right hik]
    exact hB b i v (Ws_le hmono k i hv)

theorem mem_Wk {k : ℕ} {y : ℕ → V} : y ∈ Wk L k ↔ ∀ i, y i ∈ Ws L k i := by
  simp [Wk, Submodule.mem_pi]

theorem blockOp_Wk (hT : ∀ j, ∀ v ∈ L j, T v ∈ L j) (hB : ∀ i j, ∀ v ∈ L j, B i v ∈ L (j + 1))
    (hmono : ∀ j, L j ≤ L (j + 1)) {k : ℕ} : ∀ y ∈ Wk L k, blockOp T B y ∈ Wk L k := by
  intro y hy
  rw [mem_Wk] at hy ⊢
  intro i
  cases i with
  | zero => rw [blockOp_zero]; exact T_Ws hT (hy 0)
  | succ i =>
    rw [blockOp_succ]
    exact add_mem (T_Ws hT (hy (i + 1))) (B_Ws hB hmono (i + 1) (hy i))

theorem blockOp_comp (hB : ∀ i j, ∀ v ∈ L j, B i v ∈ L (j + 1)) {k : ℕ} {y : ℕ → V}
    (hy : y ∈ Wk L k) : blockOp T B y k - T (y k) ∈ Lm L k := by
  rw [mem_Wk] at hy
  cases k with
  | zero =>
    rw [blockOp_zero, sub_self]
    exact Submodule.zero_mem _
  | succ j =>
    rw [blockOp_succ, add_sub_cancel_left]
    have : y j ∈ Lm L j := by
      have := hy j
      unfold Ws at this
      rwa [ite_eq_left (by omega)] at this
    exact B_Lm hB (j + 1) this

theorem aeval_blockOp_comp (hT : ∀ j, ∀ v ∈ L j, T v ∈ L j)
    (hB : ∀ i j, ∀ v ∈ L j, B i v ∈ L (j + 1)) (hmono : ∀ j, L j ≤ L (j + 1)) {k : ℕ}
    (p : K[X]) : ∀ y ∈ Wk L k, aeval (blockOp T B) p y k - aeval T p (y k) ∈ Lm L k := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro y _
    simp [aeval_C, Module.algebraMap_end_apply]
  | add p q hp hq =>
    intro y hy
    have := add_mem (hp y hy) (hq y hy)
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    convert this using 1
    abel
  | monomial n a ih =>
    intro y hy
    have e1 : aeval (blockOp T B) (C a * X ^ (n + 1)) y =
        aeval (blockOp T B) (C a * X ^ n) (blockOp T B y) := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp]
    have e2 : aeval T (C a * X ^ (n + 1)) (y k) = aeval T (C a * X ^ n) (T (y k)) := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp]
    rw [e1, e2]
    have h1 := ih _ (blockOp_Wk hT hB hmono _ hy)
    have h2 := aeval_mem_of_stable T (Lm L k) (fun v hv => T_Lm hT hv) (C a * X ^ n) _
      (blockOp_comp (T := T) hB hy)
    rw [map_sub] at h2
    convert add_mem h1 h2 using 1
    abel

theorem aeval_blockOp_step (hT : ∀ j, ∀ v ∈ L j, T v ∈ L j)
    (hB : ∀ i j, ∀ v ∈ L j, B i v ∈ L (j + 1)) (hmono : ∀ j, L j ≤ L (j + 1)) {k : ℕ}
    {p : K[X]} (hp : ∀ v ∈ L k, aeval T p v ∈ Lm L k) {y : ℕ → V} (hy : y ∈ Wk L k) :
    aeval (blockOp T B) p y ∈ Wk L (k + 1) := by
  have hz := aeval_mem_of_stable _ _ (blockOp_Wk hT hB hmono) p y hy
  rw [mem_Wk] at hz ⊢
  intro i
  rcases lt_trichotomy i k with hik | rfl | hik
  · have := hz i
    unfold Ws at this ⊢
    rw [ite_eq_left hik] at this
    rwa [ite_eq_left (by omega)]
  · unfold Ws
    rw [ite_eq_left (by omega)]
    have h1 := aeval_blockOp_comp hT hB hmono p y hy
    have hyk : y i ∈ L i := by
      have := (mem_Wk.mp hy) i
      unfold Ws at this
      rwa [ite_eq_right (lt_irrefl i)] at this
    have h2 := hp _ hyk
    convert add_mem h1 h2 using 1
    abel
  · have := hz i
    unfold Ws at this ⊢
    rw [ite_eq_right (by omega)] at this
    rwa [ite_eq_right (by omega)]

/-- **Filtered Cayley–Hamilton.** Let `L_0 ≤ L_1 ≤ ⋯` be `T`-stable, with every `B_i` mapping
`L_j` into `L_{j+1}`, and let `p_j(T)` map `L_j` into `L_{j−1}` (`L_{−1} = 0`). Then for
`v ∈ L_0` and any `q`, the `r`-th component of `(q · p_0 ⋯ p_r)(𝒯) (v, 0, 0, …)` lies in
`L_{r−1}`. -/
theorem filtered_cayley_hamilton (hT : ∀ j, ∀ v ∈ L j, T v ∈ L j)
    (hB : ∀ i j, ∀ v ∈ L j, B i v ∈ L (j + 1)) (hmono : ∀ j, L j ≤ L (j + 1)) (p : ℕ → K[X])
    (hp : ∀ j, ∀ v ∈ L j, aeval T (p j) v ∈ Lm L j) {v : V} (hv : v ∈ L 0) (q : K[X])
    (r : ℕ) :
    aeval (blockOp T B) (q * ∏ j ∈ Finset.range (r + 1), p j) (Pi.single 0 v) r ∈ Lm L r := by
  have hk : ∀ k, aeval (blockOp T B) (∏ j ∈ Finset.range k, p j) (Pi.single 0 v) ∈ Wk L k := by
    intro k
    induction k with
    | zero =>
      rw [Finset.prod_range_zero, map_one, one_apply_eq_self, mem_Wk]
      intro i
      unfold Ws
      rw [ite_eq_right (Nat.not_lt_zero i)]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simpa using hv
      · rw [Pi.single_eq_of_ne (by omega)]
        exact Submodule.zero_mem _
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_comm, map_mul, mul_apply_eq_comp]
      exact aeval_blockOp_step hT hB hmono (hp k) ih
  have h := aeval_mem_of_stable _ _ (blockOp_Wk hT hB hmono) q _ (hk (r + 1))
  rw [map_mul, mul_apply_eq_comp]
  have := (mem_Wk.mp h) r
  unfold Ws at this
  rwa [ite_eq_left (by omega)] at this

end FCH

/-! ### Counting controls -/

section Controls

variable {α : Type*} [DecidableEq α]

/-- The number of controls (letters other than `a`) in a word. -/
def ctrlCount (a : α) (w : List α) : ℕ := (w.filter (· ≠ a)).length

theorem ctrlCount_nil (a : α) : ctrlCount a ([] : List α) = 0 := rfl

theorem ctrlCount_cons (a b : α) (w : List α) :
    ctrlCount a (b :: w) = (if b = a then 0 else 1) + ctrlCount a w := by
  by_cases hb : b = a <;> simp [ctrlCount, hb]
  omega

theorem ctrlCount_append (a : α) (u v : List α) :
    ctrlCount a (u ++ v) = ctrlCount a u + ctrlCount a v := by
  simp [ctrlCount, List.filter_append]

theorem ctrlCount_replicate (a : α) (k : ℕ) : ctrlCount a (List.replicate k a) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, ctrlCount_cons, ite_eq_left rfl, ih]

end Controls

/-! ### One-cluster letters -/

section Cluster

open Finset Matrix

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

/-- `q · a^k`. -/
def apow (M : DFA α σ) (a : α) (q : σ) (k : ℕ) : σ := M.evalFrom q (List.replicate k a)

theorem apow_add (M : DFA α σ) (a : α) (q : σ) (i j : ℕ) :
    apow M a q (i + j) = apow M a (apow M a q i) j := by
  rw [apow, apow, apow, List.replicate_add, DFA.evalFrom_of_append]

theorem apow_one (M : DFA α σ) (a : α) (q : σ) : apow M a q 1 = M.step q a := by
  simp [apow]

/-- **One-cluster letter.** The functional graph of `a` has the single cycle
`c, c a, …, c a^{m−1}` of length `m`, and every state reaches it within `ℓ` steps. -/
structure IsOneCluster (M : DFA α σ) (a : α) (c : σ) (m ℓ : ℕ) : Prop where
  pos : 0 < m
  per : apow M a c m = c
  inj : ∀ i < m, ∀ j < m, apow M a c i = apow M a c j → i = j
  reach : ∀ q, ∃ j, apow M a q ℓ = apow M a c j

/-- The cycle `C = {c a^j : j < m}`. -/
def cyc (M : DFA α σ) (a : α) (c : σ) (m : ℕ) : Finset σ := (range m).image (apow M a c)

variable {M : DFA α σ} {a : α} {c : σ} {m ℓ : ℕ}

theorem IsOneCluster.apow_mul (hC : IsOneCluster M a c m ℓ) (k : ℕ) : apow M a c (m * k) = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, apow_add, ih, hC.per]

theorem IsOneCluster.apow_mod (hC : IsOneCluster M a c m ℓ) (j : ℕ) :
    apow M a c j = apow M a c (j % m) := by
  conv_lhs => rw [← Nat.div_add_mod j m, apow_add, hC.apow_mul]

theorem IsOneCluster.apow_mem (hC : IsOneCluster M a c m ℓ) (j : ℕ) :
    apow M a c j ∈ cyc M a c m := by
  rw [hC.apow_mod]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt _ hC.pos))

theorem mem_cyc {x : σ} (hx : x ∈ cyc M a c m) : ∃ j, x = apow M a c j := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨j, rfl⟩

theorem IsOneCluster.cyc_apow (hC : IsOneCluster M a c m ℓ) {x : σ} (hx : x ∈ cyc M a c m)
    (k : ℕ) : apow M a x k ∈ cyc M a c m := by
  obtain ⟨j, rfl⟩ := mem_cyc hx
  rw [← apow_add]
  exact hC.apow_mem _

theorem IsOneCluster.cyc_per (hC : IsOneCluster M a c m ℓ) {x : σ} (hx : x ∈ cyc M a c m) :
    apow M a x m = x := by
  obtain ⟨j, rfl⟩ := mem_cyc hx
  rw [← apow_add, add_comm, apow_add, hC.per]

theorem IsOneCluster.card_cyc (hC : IsOneCluster M a c m ℓ) : (cyc M a c m).card = m := by
  rw [cyc, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact hC.inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h

theorem IsOneCluster.reach_mem (hC : IsOneCluster M a c m ℓ) (q : σ) :
    apow M a q ℓ ∈ cyc M a c m := by
  obtain ⟨j, hj⟩ := hC.reach q
  rw [hj]
  exact hC.apow_mem j

/-- `a` permutes `C`. -/
theorem IsOneCluster.card_filter_step (hC : IsOneCluster M a c m ℓ) (X : σ → Prop)
    [DecidablePred X] :
    ((cyc M a c m).filter fun q => X (M.step q a)).card = ((cyc M a c m).filter X).card := by
  refine Finset.card_nbij' (fun q => M.step q a) (fun q => apow M a q (m - 1)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter] at hq ⊢
    refine ⟨?_, hq.2⟩
    rw [← apow_one]
    exact hC.cyc_apow hq.1 1
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter] at hq ⊢
    refine ⟨hC.cyc_apow hq.1 _, ?_⟩
    rw [← apow_one, ← apow_add, show m - 1 + 1 = m by have := hC.pos; omega, hC.cyc_per hq.1]
    exact hq.2
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter] at hq
    dsimp only
    rw [← apow_one, ← apow_add, show 1 + (m - 1) = m by have := hC.pos; omega, hC.cyc_per hq.1]
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter] at hq
    dsimp only
    rw [← apow_one, ← apow_add, show m - 1 + 1 = m by have := hC.pos; omega, hC.cyc_per hq.1]

theorem IsOneCluster.card_filter_apow (hC : IsOneCluster M a c m ℓ) (X : σ → Prop)
    [DecidablePred X] (k : ℕ) :
    ((cyc M a c m).filter fun q => X (apow M a q k)).card = ((cyc M a c m).filter X).card := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    have e : ∀ q, apow M a q (k + 1) = apow M a (M.step q a) k := fun q => by
      rw [add_comm, apow_add, apow_one]
    simp only [e]
    rw [hC.card_filter_step (fun q => X (apow M a q k)), ih]

/-- `ν(w) = |{q ∈ C : q · w a^ℓ ∈ S}|`. -/
def nu (M : DFA α σ) (a : α) (c : σ) (m ℓ : ℕ) (S : Finset σ) (w : List α) : ℕ :=
  ((cyc M a c m).filter fun q => M.evalFrom q (w ++ List.replicate ℓ a) ∈ S).card

theorem IsOneCluster.nu_nil (hC : IsOneCluster M a c m ℓ) {S : Finset σ}
    (hS : S ⊆ cyc M a c m) : nu M a c m ℓ S [] = S.card := by
  unfold nu
  have := hC.card_filter_apow (· ∈ S) ℓ
  simp only [List.nil_append]
  exact this.trans (by rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS])

theorem IsOneCluster.nu_cons_a (hC : IsOneCluster M a c m ℓ) (S : Finset σ) (w : List α) :
    nu M a c m ℓ S (a :: w) = nu M a c m ℓ S w := by
  unfold nu
  simp only [List.cons_append, DFA.evalFrom_cons]
  exact hC.card_filter_step (fun q => M.evalFrom q (w ++ List.replicate ℓ a) ∈ S)

theorem IsOneCluster.evalFrom_pad (hC : IsOneCluster M a c m ℓ) (q : σ) (x : List α) :
    M.evalFrom q (x ++ List.replicate m a ++ List.replicate ℓ a) =
      M.evalFrom q (x ++ List.replicate ℓ a) := by
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
  change apow M a (apow M a (M.evalFrom q x) m) ℓ = apow M a (M.evalFrom q x) ℓ
  rw [← apow_add, add_comm, apow_add, hC.cyc_per (hC.reach_mem _)]

theorem IsOneCluster.nu_pad (hC : IsOneCluster M a c m ℓ) (S : Finset σ) (x : List α) :
    nu M a c m ℓ S (x ++ List.replicate m a) = nu M a c m ℓ S x := by
  unfold nu
  simp only [hC.evalFrom_pad]

/-! ### Rows and pairing -/

/-- `𝟙_C`. -/
def indC (M : DFA α σ) (a : α) (c : σ) (m : ℕ) : σ → ℚ :=
  fun q => if q ∈ cyc M a c m then 1 else 0

/-- `u_f = 𝟙_C (P_f − I)`. -/
def uC (M : DFA α σ) (a : α) (c : σ) (m : ℕ) (f : α) : σ → ℚ :=
  indC M a c m ᵥ* M.wordMatrix ℚ [f] - indC M a c m

/-- `P_{a^ℓ} [S]`. -/
def zS (M : DFA α σ) (a : α) (ℓ : ℕ) (S : Finset σ) : σ → ℚ :=
  M.wordMatrix ℚ (List.replicate ℓ a) *ᵥ fun q => if q ∈ S then 1 else 0

theorem pair_indC (S : Finset σ) (x : List α) :
    (indC M a c m ᵥ* M.wordMatrix ℚ x) ⬝ᵥ zS M a ℓ S = (nu M a c m ℓ S x : ℚ) := by
  rw [← Matrix.dotProduct_mulVec, zS, Matrix.mulVec_mulVec, ← DFA.wordMatrix_append]
  simp only [dotProduct, DFA.wordMatrix_mulVec, indC, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.sum_boole, nu]
  congr 2
  ext q
  simp

theorem pair_uC (S : Finset σ) (f : α) (w : List α) :
    (uC M a c m f ᵥ* M.wordMatrix ℚ w) ⬝ᵥ zS M a ℓ S =
      (nu M a c m ℓ S (f :: w) : ℚ) - nu M a c m ℓ S w := by
  rw [uC, Matrix.sub_vecMul, sub_dotProduct, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append,
    pair_indC, pair_indC]
  rfl

theorem uC_mem_zeroSum (f : α) : uC M a c m f ∈ DFA.zeroSum ℚ σ := by
  rw [DFA.mem_zeroSum, uC]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, DFA.sum_vecMul_wordMatrix, sub_self]

/-! ### The filtration -/

/-- `L_j = span {u_f P_w : ctrl(w) ≤ j}`. -/
def Lf (M : DFA α σ) (a : α) (c : σ) (m : ℕ) (j : ℕ) : Submodule ℚ (σ → ℚ) :=
  Submodule.span ℚ {v | ∃ f w, ctrlCount a w ≤ j ∧ v = uC M a c m f ᵥ* M.wordMatrix ℚ w}

/-- The row action of a letter. -/
def Tb (M : DFA α σ) (b : α) : Module.End ℚ (σ → ℚ) := Matrix.vecMulLinear (M.wordMatrix ℚ [b])

theorem Lf_Tb (b : α) {j j' : ℕ} (hj : j + (if b = a then 0 else 1) ≤ j') :
    ∀ v ∈ Lf M a c m j, Tb M b v ∈ Lf M a c m j' := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, w, hw, rfl⟩ := hx
    refine Submodule.subset_span ⟨f, w ++ [b], ?_, ?_⟩
    · rw [ctrlCount_append, ctrlCount_cons, ctrlCount_nil]
      omega
    · rw [Tb, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul t x _ hx => rw [map_smul]; exact Submodule.smul_mem _ t hx

theorem Lf_T (j : ℕ) : ∀ v ∈ Lf M a c m j, Tb M a v ∈ Lf M a c m j :=
  Lf_Tb a (by simp)

theorem Lf_B (b : α) (j : ℕ) : ∀ v ∈ Lf M a c m j, Tb M b v ∈ Lf M a c m (j + 1) :=
  Lf_Tb b (by split_ifs <;> omega)

theorem Lf_mono (j : ℕ) : Lf M a c m j ≤ Lf M a c m (j + 1) := by
  apply Submodule.span_mono
  rintro _ ⟨f, w, hw, rfl⟩
  exact ⟨f, w, by omega, rfl⟩

theorem Lf_le_zeroSum (j : ℕ) : Lf M a c m j ≤ DFA.zeroSum ℚ σ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, w, -, rfl⟩
  exact DFA.zeroSum_le_comap_vecMulLinear (M := M) w (uC_mem_zeroSum f)

theorem uC_mem_Lf (f : α) : uC M a c m f ∈ Lf M a c m 0 :=
  Submodule.subset_span ⟨f, [], le_rfl, by simp⟩

/-! ### Interleaved words -/

/-- The words `a^{h_0} g_1 a^{h_1} ⋯ g_i a^{h_i}` of length `k`, `g_j = gs j`. -/
def Wd (a : α) (gs : ℕ → α) : ℕ → ℕ → List (List α)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | k + 1, 0 => (Wd a gs k 0).map (· ++ [a])
  | k + 1, i + 1 => (Wd a gs k (i + 1)).map (· ++ [a]) ++ (Wd a gs k i).map (· ++ [gs (i + 1)])

theorem mem_Wd {gs : ℕ → α} {k i : ℕ} {w : List α} (h : w ∈ Wd a gs k i) :
    w.length = k ∧ ctrlCount a w ≤ i := by
  induction k generalizing i w with
  | zero =>
    cases i with
    | zero =>
      simp only [Wd, List.mem_singleton] at h
      subst h
      simp [ctrlCount_nil]
    | succ i => simp [Wd] at h
  | succ k ih =>
    cases i with
    | zero =>
      simp only [Wd, List.mem_map] at h
      obtain ⟨w', hw', rfl⟩ := h
      have := ih hw'
      rw [ctrlCount_append, ctrlCount_cons, ctrlCount_nil, ite_eq_left rfl]
      simp only [List.length_append, List.length_singleton]
      omega
    | succ i =>
      simp only [Wd, List.mem_append, List.mem_map] at h
      rcases h with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · have := ih hw'
        rw [ctrlCount_append, ctrlCount_cons, ctrlCount_nil, ite_eq_left rfl]
        simp only [List.length_append, List.length_singleton]
        omega
      · have := ih hw'
        rw [ctrlCount_append, ctrlCount_cons, ctrlCount_nil]
        simp only [List.length_append, List.length_singleton]
        split_ifs <;> omega

theorem Wd_congr {gs gs' : ℕ → α} (k : ℕ) :
    ∀ i, (∀ j, 1 ≤ j → j ≤ i → gs j = gs' j) → Wd a gs k i = Wd a gs' k i := by
  induction k with
  | zero => intro i _; cases i <;> rfl
  | succ k ih =>
    intro i h
    cases i with
    | zero => simp only [Wd, ih 0 (fun j h1 h2 => by omega)]
    | succ i =>
      simp only [Wd]
      rw [ih (i + 1) h, ih i (fun j h1 h2 => h j h1 (by omega)), h (i + 1) (by omega) le_rfl]

/-- The control letters of `w`, indexed from `1`. -/
def ctrlFun (a : α) (w : List α) : ℕ → α := fun j => (w.filter (· ≠ a)).getD (j - 1) a

theorem mem_Wd_self (w : List α) : w ∈ Wd a (ctrlFun a w) w.length (ctrlCount a w) := by
  induction w using List.reverseRecOn with
  | nil => simp [Wd, ctrlCount_nil]
  | append_singleton w b ih =>
    rw [List.length_append, List.length_singleton]
    by_cases hb : b = a
    · subst hb
      have hf : ctrlFun b (w ++ [b]) = ctrlFun b w := by
        funext j
        simp [ctrlFun, List.filter_append]
      have hc : ctrlCount b (w ++ [b]) = ctrlCount b w := by
        rw [ctrlCount_append, ctrlCount_cons, ctrlCount_nil, ite_eq_left rfl]
        rfl
      rw [hf, hc]
      cases hcw : ctrlCount b w with
      | zero =>
        rw [hcw] at ih
        exact List.mem_map.mpr ⟨w, ih, rfl⟩
      | succ i =>
        rw [hcw] at ih
        exact List.mem_append_left _ (List.mem_map.mpr ⟨w, ih, rfl⟩)
    · have hc : ctrlCount a (w ++ [b]) = ctrlCount a w + 1 := by
        rw [ctrlCount_append, ctrlCount_cons, ctrlCount_nil, ite_eq_right hb]
      rw [hc]
      have hlen : (w.filter (· ≠ a)).length = ctrlCount a w := rfl
      have hfil : (w ++ [b]).filter (· ≠ a) = w.filter (· ≠ a) ++ [b] := by
        simp [List.filter_append, hb]
      have hcongr : Wd a (ctrlFun a (w ++ [b])) w.length (ctrlCount a w) =
          Wd a (ctrlFun a w) w.length (ctrlCount a w) := by
        apply Wd_congr
        intro j h1 h2
        simp only [ctrlFun, hfil]
        rw [List.getD_append _ _ _ _ (by omega)]
      have hlast : ctrlFun a (w ++ [b]) (ctrlCount a w + 1) = b := by
        simp only [ctrlFun, hfil, Nat.add_sub_cancel]
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        rfl
      simp only [Wd]
      apply List.mem_append_right
      rw [hlast, hcongr]
      exact List.mem_map.mpr ⟨w, ih, rfl⟩

/-- The block operator of the filtration, with controls `gs`. -/
noncomputable def blk (M : DFA α σ) (a : α) (gs : ℕ → α) : Module.End ℚ (ℕ → σ → ℚ) :=
  blockOp (Tb M a) fun i => Tb M (gs i)

theorem blk_pow_single (gs : ℕ → α) (v : σ → ℚ) (k : ℕ) :
    ∀ i, ((blk M a gs) ^ k) (Pi.single 0 v) i =
      ((Wd a gs k i).map fun w => v ᵥ* M.wordMatrix ℚ w).sum := by
  have hTw : ∀ (b : α) (l : List (List α)),
      Tb M b ((l.map fun w => v ᵥ* M.wordMatrix ℚ w).sum) =
        ((l.map (· ++ [b])).map fun w => v ᵥ* M.wordMatrix ℚ w).sum := by
    intro b l
    rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro w _
    simp [Tb, Matrix.vecMul_vecMul, DFA.wordMatrix_append]
  induction k with
  | zero =>
    intro i
    cases i with
    | zero => simp [Wd]
    | succ i => simp [Wd]
  | succ k ih =>
    intro i
    rw [pow_succ', mul_apply_eq_comp]
    cases i with
    | zero => rw [blk, blockOp_zero, ← blk, ih, hTw]; rfl
    | succ i =>
      rw [blk, blockOp_succ, ← blk, ih, ih, hTw, hTw]
      simp only [Wd, List.map_append, List.sum_append]

end Cluster

/-! ### The characteristic polynomial of a one-cluster letter on the zero-sum space -/

section Spectrum

open Finset Matrix

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {a : α} {c : σ} {m ℓ : ℕ}

theorem single_vecMul_wordMatrix (x : σ) (w : List α) :
    Pi.single x (1 : ℚ) ᵥ* M.wordMatrix ℚ w = Pi.single (M.evalFrom x w) 1 := by
  funext y
  simp only [Matrix.vecMul, dotProduct, Pi.single_apply, DFA.wordMatrix_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_ite_eq']
  simp [eq_comm]

theorem Tb_pow_apply (b : α) (k : ℕ) (v : σ → ℚ) :
    (Tb M b ^ k) v = v ᵥ* M.wordMatrix ℚ (List.replicate k b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Tb, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
      ← DFA.wordMatrix_append, ← List.replicate_succ']

/-- `Y = span {e_x : x ∈ C}`. -/
def Yc (M : DFA α σ) (a : α) (c : σ) (m : ℕ) : Submodule ℚ (σ → ℚ) :=
  Submodule.span ℚ (Set.range fun x : cyc M a c m => Pi.single (x : σ) (1 : ℚ))

theorem Yc_stable (hC : IsOneCluster M a c m ℓ) : Yc M a c m ≤ (Yc M a c m).comap (Tb M a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, Tb, Matrix.vecMulLinear_apply,
    single_vecMul_wordMatrix]
  have hx : M.evalFrom (x : σ) [a] ∈ cyc M a c m := by
    have := hC.cyc_apow x.2 1
    simpa [apow] using this
  exact Submodule.subset_span ⟨⟨_, hx⟩, rfl⟩

theorem Yc_stable' (hC : IsOneCluster M a c m ℓ) :
    ∀ x ∈ Yc M a c m, Tb M a x ∈ Yc M a c m := fun _ hx => Yc_stable hC hx

theorem finrank_Yc : Module.finrank ℚ (Yc M a c m) = (cyc M a c m).card := by
  rw [Yc, finrank_span_eq_card, Fintype.card_coe]
  have := (Pi.basisFun ℚ σ).linearIndependent.comp (fun x : cyc M a c m => (x : σ))
    Subtype.val_injective
  convert this using 1
  funext x
  simp

theorem pow_ell_mem_Yc (hC : IsOneCluster M a c m ℓ) (v : σ → ℚ) :
    (Tb M a ^ ℓ) v ∈ Yc M a c m := by
  rw [← Finset.univ_sum_single v, map_sum]
  refine Submodule.sum_mem _ fun x _ => ?_
  have : Pi.single x (v x) = v x • Pi.single x (1 : ℚ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Tb_pow_apply, single_vecMul_wordMatrix]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hC.reach_mem x⟩, rfl⟩)

theorem mapQ_pow_mk {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (N : Submodule K V)
    (f : Module.End K V) (h : N ≤ N.comap f) (k : ℕ) (v : V) :
    ((N.mapQ N f h) ^ k) (N.mkQ v) = N.mkQ ((f ^ k) v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp,
      Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply]

theorem charpoly_quot_Yc (hC : IsOneCluster M a c m ℓ) :
    ((Yc M a c m).mapQ (Yc M a c m) (Tb M a) (Yc_stable hC)).charpoly =
      X ^ (Fintype.card σ - m) := by
  have hnil : IsNilpotent ((Yc M a c m).mapQ (Yc M a c m) (Tb M a) (Yc_stable hC)) := by
    refine ⟨ℓ, ?_⟩
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply]
    rw [mapQ_pow_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact pow_ell_mem_Yc hC v
  rw [hnil.charpoly_eq_X_pow_finrank]
  congr 1
  have h1 := Submodule.finrank_quotient_add_finrank (Yc M a c m)
  rw [finrank_Yc, hC.card_cyc, Module.finrank_fintype_fun_eq_card] at h1
  omega

theorem charpoly_Yc (hC : IsOneCluster M a c m ℓ) :
    (res (Tb M a) (Yc M a c m) (Yc_stable hC)).charpoly = X ^ m - 1 := by
  set g := res (Tb M a) (Yc M a c m) (Yc_stable hC)
  have hm := hC.pos
  have hmon : g.charpoly.Monic := LinearMap.charpoly_monic g
  have hdeg : g.charpoly.natDegree = m := by
    rw [LinearMap.charpoly_natDegree, finrank_Yc, hC.card_cyc]
  have hX1 : (X ^ m - 1 : ℚ[X]) = X ^ m - C 1 := by rw [map_one]
  have hmon2 : (X ^ m - 1 : ℚ[X]).Monic := hX1 ▸ monic_X_pow_sub_C 1 (by omega)
  have hdeg2 : (X ^ m - 1 : ℚ[X]).natDegree = m := hX1 ▸ natDegree_X_pow_sub_C (1 : ℚ)
  have hper : ∀ y ∈ Yc M a c m, (Tb M a ^ m) y = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, rfl⟩ := hx
      rw [Tb_pow_apply, single_vecMul_wordMatrix]
      exact congrArg (fun q => Pi.single q (1 : ℚ)) (hC.cyc_per x.2)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul t x _ hx => rw [map_smul, hx]
  have hc : Pi.single c (1 : ℚ) ∈ Yc M a c m :=
    Submodule.subset_span ⟨⟨c, hC.apow_mem 0⟩, rfl⟩
  have h1 : aeval (Tb M a) (X ^ m - 1 : ℚ[X]) (Pi.single c (1 : ℚ)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, one_apply_eq_self]
    rw [hper _ hc, sub_self]
  have h2 : aeval (Tb M a) g.charpoly (Pi.single c (1 : ℚ)) = 0 := by
    have := aeval_intertwine (Yc M a c m).subtype g (Tb M a) (fun y => rfl) g.charpoly ⟨_, hc⟩
    rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero] at this
    exact this.symm
  set d := g.charpoly - (X ^ m - 1) with hd
  have h3 : aeval (Tb M a) d (Pi.single c (1 : ℚ)) = 0 := by
    rw [hd, map_sub, LinearMap.sub_apply, h2, h1, sub_zero]
  by_contra hne
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have hdlt : d.natDegree < m := by
    have := degree_sub_lt_left (p := g.charpoly) (q := X ^ m - 1)
      (by rw [degree_eq_natDegree hmon.ne_zero, degree_eq_natDegree hmon2.ne_zero, hdeg, hdeg2])
      hmon.ne_zero (by rw [hmon.leadingCoeff, hmon2.leadingCoeff])
    rw [degree_eq_natDegree hmon.ne_zero, hdeg] at this
    exact (natDegree_lt_iff_degree_lt hd0).mpr this
  have e : ∀ j, M.evalFrom c (List.replicate j a) = apow M a c j := fun j => rfl
  have hcoef : ∀ i < m, d.coeff i = 0 := by
    intro i hi
    have := congrFun h3 (apow M a c i)
    rw [aeval_eq_sum_range' hdlt, LinearMap.sum_apply, Finset.sum_apply] at this
    simp only [LinearMap.smul_apply, Pi.smul_apply,
      Tb_pow_apply, single_vecMul_wordMatrix, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Pi.zero_apply, e] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j hj hji
      rw [ite_eq_right]
      intro h
      exact hji (hC.inj j (Finset.mem_range.mp hj) i hi h.symm)
    · intro hi'
      exact absurd (Finset.mem_range.mpr hi) hi'
  apply hd0
  ext n
  rw [coeff_zero]
  by_cases hn : n < m
  · exact hcoef n hn
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem zeroSum_stable : DFA.zeroSum ℚ σ ≤ (DFA.zeroSum ℚ σ).comap (Tb M a) :=
  DFA.zeroSum_le_comap_vecMulLinear (M := M) [a]

theorem charpoly_T (hC : IsOneCluster M a c m ℓ) :
    (Tb M a).charpoly = (X ^ m - 1) * X ^ (Fintype.card σ - m) := by
  rw [charpoly_mul_quot (Tb M a) (Yc M a c m) (Yc_stable hC), charpoly_quot_Yc hC]
  exact congrArg (· * _) (charpoly_Yc hC)

theorem finrank_quot_zeroSum [Nonempty σ] :
    Module.finrank ℚ ((σ → ℚ) ⧸ DFA.zeroSum ℚ σ) = 1 := by
  obtain ⟨p⟩ := ‹Nonempty σ›
  set φ := ∑ q : σ, LinearMap.proj (R := ℚ) (φ := fun _ : σ => ℚ) q
  have hsurj : Function.Surjective φ := fun x =>
    ⟨Pi.single p x, by simp [φ, LinearMap.sum_apply, Pi.single_apply]⟩
  exact (LinearMap.quotKerEquivOfSurjective φ hsurj).finrank_eq.trans (Module.finrank_self ℚ)

theorem mapQ_zeroSum_eq_one :
    (DFA.zeroSum ℚ σ).mapQ (DFA.zeroSum ℚ σ) (Tb M a) zeroSum_stable = 1 := by
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
    one_apply_eq_self]
  rw [Submodule.Quotient.eq, DFA.mem_zeroSum]
  simp [Tb, Finset.sum_sub_distrib, DFA.sum_vecMul_wordMatrix]

theorem charpoly_eq_one_of_finrank {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (f : Module.End K U) (h : Module.finrank K U = 0) : f.charpoly = 1 :=
  (Polynomial.Monic.natDegree_eq_zero (LinearMap.charpoly_monic f)).mp
    (by rw [LinearMap.charpoly_natDegree, h])

/-- **Charpoly on the zero-sum space.** `χ_Z(X) = X^t (1 + X + ⋯ + X^{m−1})`, `t = n − m`. -/
theorem charpoly_Z (hC : IsOneCluster M a c m ℓ) :
    (res (Tb M a) (DFA.zeroSum ℚ σ) zeroSum_stable).charpoly =
      X ^ (Fintype.card σ - m) * ∑ i ∈ range m, (X : ℚ[X]) ^ i := by
  have : Nonempty σ := ⟨c⟩
  have h1 := charpoly_mul_quot (Tb M a) (DFA.zeroSum ℚ σ) zeroSum_stable
  rw [mapQ_zeroSum_eq_one, LinearMap.charpoly_one, finrank_quot_zeroSum, pow_one,
    charpoly_T hC] at h1
  have hX1 : (X - 1 : ℚ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℚ)
  apply mul_right_cancel₀ hX1
  have h2 : (X ^ m - 1 : ℚ[X]) * X ^ (Fintype.card σ - m) =
      X ^ (Fintype.card σ - m) * (∑ i ∈ range m, (X : ℚ[X]) ^ i) * (X - 1) := by
    rw [mul_assoc, geom_sum_mul, mul_comm]
  exact h1.symm.trans h2

/-! ### The annulus identity -/

theorem Lf_stable (j : ℕ) : Lf M a c m j ≤ (Lf M a c m j).comap (Tb M a) :=
  fun v hv => Lf_T j v hv

theorem Lm_stable (j : ℕ) : Lm (Lf M a c m) j ≤ (Lm (Lf M a c m) j).comap (Tb M a) :=
  fun _ hv => T_Lm (fun j => Lf_T j) hv

/-- `p_j`, the characteristic polynomial of `T` on `L_j / L_{j−1}`. -/
noncomputable def pj (M : DFA α σ) (a : α) (c : σ) (m : ℕ) (j : ℕ) : ℚ[X] :=
  sqPoly (Tb M a) (Lm (Lf M a c m) j) (Lf M a c m j) (Lm_stable j) (Lf_stable j)

theorem charpoly_Lf (r : ℕ) :
    (res (Tb M a) (Lf M a c m r) (Lf_stable r)).charpoly =
      ∏ j ∈ range (r + 1), pj M a c m j := by
  induction r with
  | zero =>
    have h := charpoly_restrict_mul (Tb M a) (A := Lm (Lf M a c m) 0) (B := Lf M a c m 0)
      (Lm_le (L := Lf M a c m) (fun j => Lf_mono j) 0) (Lm_stable 0) (Lf_stable 0)
    have h0 : (res (Tb M a) (Lm (Lf M a c m) 0) (Lm_stable 0)).charpoly = 1 :=
      charpoly_eq_one_of_finrank _ (Submodule.finrank_eq_zero.mpr rfl)
    rw [h0, one_mul] at h
    rw [Finset.prod_range_one]
    exact h
  | succ r ih =>
    have h := charpoly_restrict_mul (Tb M a) (A := Lm (Lf M a c m) (r + 1))
      (B := Lf M a c m (r + 1)) (Lm_le (L := Lf M a c m) (fun j => Lf_mono j) (r + 1))
      (Lm_stable (r + 1)) (Lf_stable (r + 1))
    rw [Finset.prod_range_succ, ← ih]
    exact h

/-- **The annulus identity.** For every letter `f`, controls `gs` and level `r`,
`Σ_{t ≤ |h| + r ≤ n−1} u_f T^{h_0} P_{g_1} T^{h_1} ⋯ P_{g_r} T^{h_r} ∈ L_{r−1}`
(with `L_{−1} = 0`), in block-operator form. -/
theorem annulus (hC : IsOneCluster M a c m ℓ) (gs : ℕ → α) (f : α) (r : ℕ) :
    (∑ i ∈ range m, ((blk M a gs) ^ (Fintype.card σ - m + i)) (Pi.single 0 (uC M a c m f))) r ∈
      Lm (Lf M a c m) r := by
  have hfch := filtered_cayley_hamilton (T := Tb M a) (B := fun i => Tb M (gs i))
    (L := Lf M a c m) (fun j => Lf_T j) (fun i j => Lf_B (gs i) j) (fun j => Lf_mono j)
    (pj M a c m) (fun j _ hv => aeval_sqPoly_mem _ _ _ hv) (uC_mem_Lf f)
    (sqPoly (Tb M a) (Lf M a c m r) (DFA.zeroSum ℚ σ) (Lf_stable r) zeroSum_stable) r
  have hpoly : sqPoly (Tb M a) (Lf M a c m r) (DFA.zeroSum ℚ σ) (Lf_stable r) zeroSum_stable *
      ∏ j ∈ range (r + 1), pj M a c m j =
      X ^ (Fintype.card σ - m) * ∑ i ∈ range m, (X : ℚ[X]) ^ i := by
    have e2 := charpoly_restrict_mul (Tb M a) (Lf_le_zeroSum (M := M) (c := c) (m := m) r)
      (Lf_stable r) (zeroSum_stable (M := M) (a := a))
    rw [charpoly_Lf] at e2
    rw [mul_comm]
    exact e2.symm.trans (charpoly_Z hC)
  rw [hpoly] at hfch
  have haeval : aeval (blk M a gs) (X ^ (Fintype.card σ - m) * ∑ i ∈ range m, (X : ℚ[X]) ^ i) =
      ∑ i ∈ range m, (blk M a gs) ^ (Fintype.card σ - m + i) := by
    simp [Finset.mul_sum, pow_add]
  change aeval (blk M a gs) _ _ r ∈ _ at hfch
  rw [haeval, LinearMap.sum_apply] at hfch
  exact hfch

end Spectrum

/-! ### The induction -/

section Induction

open Finset Matrix

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {a : α} {c : σ} {m ℓ : ℕ}

/-- `L_r T^ℓ ⊥ [S]`, in pairing form: `ν(f w) = ν(w)` whenever `w` has at most `r` controls. -/
def OrthC (M : DFA α σ) (a : α) (c : σ) (m ℓ : ℕ) (S : Finset σ) (r : ℕ) : Prop :=
  ∀ f w, ctrlCount a w ≤ r → nu M a c m ℓ S (f :: w) = nu M a c m ℓ S w

theorem pair_Lf_zero {S : Finset σ} {j : ℕ} (h : OrthC M a c m ℓ S j) :
    ∀ v ∈ Lf M a c m j, v ⬝ᵥ zS M a ℓ S = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, w, hw, rfl⟩ := hx
    rw [pair_uC, h f w hw, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul t x _ hx => rw [smul_dotProduct, hx, smul_zero]

theorem pair_Lm_zero {S : Finset σ} {r : ℕ} (hprev : ∀ r' < r, OrthC M a c m ℓ S r') :
    ∀ v ∈ Lm (Lf M a c m) r, v ⬝ᵥ zS M a ℓ S = 0 := by
  intro v hv
  cases r with
  | zero =>
    rw [Lm, Submodule.mem_bot] at hv
    rw [hv, zero_dotProduct]
  | succ j => exact pair_Lf_zero (hprev j (by omega)) v hv

/-- Leftmost-control deletion. -/
theorem IsOneCluster.nu_eq_card (hC : IsOneCluster M a c m ℓ) {S : Finset σ}
    (hS : S ⊆ cyc M a c m) {r : ℕ} (hprev : ∀ r' < r, OrthC M a c m ℓ S r') (x : List α)
    (hx : ctrlCount a x ≤ r) : nu M a c m ℓ S x = S.card := by
  induction x with
  | nil => exact hC.nu_nil hS
  | cons b x ih =>
    rw [ctrlCount_cons] at hx
    by_cases hb : b = a
    · subst hb
      rw [hC.nu_cons_a]
      exact ih (by rw [ite_eq_left rfl] at hx; omega)
    · rw [ite_eq_right hb] at hx
      rw [hprev (ctrlCount a x) (by omega) b x le_rfl]
      exact ih (by omega)

theorem list_sum_dotProduct (l : List (List α)) (g : List α → σ → ℚ) (z : σ → ℚ) :
    (l.map g).sum ⬝ᵥ z = (l.map fun w => g w ⬝ᵥ z).sum := by
  induction l with
  | nil => simp
  | cons w l ih => simp [add_dotProduct, ih]

theorem list_deficit (l : List (List α)) (F G : List α → ℕ) (s : ℕ)
    (h : ∀ w ∈ l, F w ≤ s ∧ G w = s) :
    (l.map fun w => ((F w : ℚ) - G w)).sum = -(((l.map fun w => s - F w).sum : ℕ) : ℚ) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have hu := h u (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, ih fun v hv => h v (List.mem_cons_of_mem _ hv),
      List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_sub hu.1, hu.2]
    ring

theorem IsOneCluster.card_le (hC : IsOneCluster M a c m ℓ) : m ≤ Fintype.card σ := by
  rw [← hC.card_cyc]
  exact Finset.card_le_univ _

/-- **Level `r`, words in the annulus.** -/
theorem IsOneCluster.level_short (hC : IsOneCluster M a c m ℓ) {S : Finset σ}
    (hS : S ⊆ cyc M a c m)
    (hshort : ∀ w : List α, w.length ≤ Fintype.card σ → nu M a c m ℓ S w ≤ S.card)
    {r : ℕ} (hprev : ∀ r' < r, OrthC M a c m ℓ S r') (f : α) (w0 : List α)
    (hc : ctrlCount a w0 = r) (hlo : Fintype.card σ - m ≤ w0.length)
    (hhi : w0.length + 1 ≤ Fintype.card σ) : nu M a c m ℓ S (f :: w0) = S.card := by
  have hmn := hC.card_le
  set gs := ctrlFun a w0
  set t := Fintype.card σ - m with htdef
  have hann := pair_Lm_zero hprev _ (annulus hC gs f r)
  rw [Finset.sum_apply, sum_dotProduct] at hann
  simp only [blk_pow_single, list_sum_dotProduct, pair_uC] at hann
  have hgood : ∀ i ∈ range m, ∀ w ∈ Wd a gs (t + i) r,
      nu M a c m ℓ S (f :: w) ≤ S.card ∧ nu M a c m ℓ S w = S.card := by
    intro i hi w hw
    have hw' := mem_Wd hw
    refine ⟨hshort _ ?_, hC.nu_eq_card hS hprev w hw'.2⟩
    have := Finset.mem_range.mp hi
    simp only [List.length_cons, hw'.1]
    omega
  rw [Finset.sum_congr rfl fun i hi => list_deficit _ (fun w => nu M a c m ℓ S (f :: w))
    (nu M a c m ℓ S) S.card (hgood i hi), Finset.sum_neg_distrib, neg_eq_zero,
    ← Nat.cast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at hann
  have hi0 : w0.length - t < m := by omega
  have h0 := hann _ (Finset.mem_range.mpr hi0)
  have hmem : w0 ∈ Wd a gs (t + (w0.length - t)) r := by
    rw [show t + (w0.length - t) = w0.length by omega, ← hc]
    exact mem_Wd_self w0
  have hz := List.sum_eq_zero_iff.mp h0 _ (List.mem_map_of_mem hmem)
  have hle := (hgood _ (Finset.mem_range.mpr hi0) w0 hmem).1
  omega

/-- **Level `r`, all words of length at most `n − 1`** (padding by `a^m`). -/
theorem IsOneCluster.level_short' (hC : IsOneCluster M a c m ℓ) {S : Finset σ}
    (hS : S ⊆ cyc M a c m)
    (hshort : ∀ w : List α, w.length ≤ Fintype.card σ → nu M a c m ℓ S w ≤ S.card)
    {r : ℕ} (hprev : ∀ r' < r, OrthC M a c m ℓ S r') (f : α) (w0 : List α)
    (hc : ctrlCount a w0 = r) (hhi : w0.length + 1 ≤ Fintype.card σ) :
    nu M a c m ℓ S (f :: w0) = S.card := by
  have hmn := hC.card_le
  have hm := hC.pos
  have key : ∀ d, ∀ w0 : List α, Fintype.card σ - m - w0.length = d → ctrlCount a w0 = r →
      w0.length + 1 ≤ Fintype.card σ → nu M a c m ℓ S (f :: w0) = S.card := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w0 hd hc hhi
      by_cases hlo : Fintype.card σ - m ≤ w0.length
      · exact hC.level_short hS hshort hprev f w0 hc hlo hhi
      · have hlen : (w0 ++ List.replicate m a).length = w0.length + m := by simp
        have h1 := ih _ (by omega) (w0 ++ List.replicate m a) rfl
          (by rw [ctrlCount_append, ctrlCount_replicate, hc, add_zero]) (by omega)
        rw [show f :: (w0 ++ List.replicate m a) = (f :: w0) ++ List.replicate m a from rfl,
          hC.nu_pad] at h1
        exact h1
  exact key _ w0 rfl hc hhi

/-! ### Long words -/

theorem finrank_zeroSum_le :
    Module.finrank ℚ (DFA.zeroSum ℚ σ) ≤ Fintype.card σ - 1 := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨p⟩⟩
  · have h0 : Module.finrank ℚ (σ → ℚ) = 0 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]
    have := Submodule.finrank_le (DFA.zeroSum ℚ σ)
    omega
  have hsurj : LinearMap.range (∑ q : σ, LinearMap.proj (R := ℚ) (φ := fun _ : σ => ℚ) q) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    refine ⟨Pi.single p x, ?_⟩
    simp [LinearMap.sum_apply, Pi.single_apply]
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (∑ q : σ, LinearMap.proj (R := ℚ) (φ := fun _ : σ => ℚ) q)
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hrank
  have : Module.finrank ℚ (DFA.zeroSum ℚ σ) =
      Module.finrank ℚ (LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℚ) (φ := fun _ : σ => ℚ) q)) :=
    rfl
  omega

omit [Fintype σ] [DecidableEq σ] in
theorem ctrlCount_take_le (w : List α) {p q : ℕ} (h : p ≤ q) :
    ctrlCount a (w.take p) ≤ ctrlCount a (w.take q) := by
  have := List.take_append_drop p (w.take q)
  rw [List.take_take, min_eq_left h] at this
  conv_rhs => rw [← this]
  rw [ctrlCount_append]
  omega

/-- **Long words.** A word of length `L ≥ n − 1` pairs to zero against any `z` if all shorter
words with no more controls do: its `L + 1` prefix rows are dependent in the zero-sum space. -/
theorem pair_zero_of_long (u : σ → ℚ) (hu : u ∈ DFA.zeroSum ℚ σ) (z : σ → ℚ) (w : List α)
    (hL : Fintype.card σ - 1 ≤ w.length)
    (ih : ∀ w' : List α, ctrlCount a w' ≤ ctrlCount a w → w'.length < w.length →
      (u ᵥ* M.wordMatrix ℚ w') ⬝ᵥ z = 0) :
    (u ᵥ* M.wordMatrix ℚ w) ⬝ᵥ z = 0 := by
  classical
  set L := w.length with hLdef
  set Z := DFA.zeroSum ℚ σ
  let x : Fin (L + 1) → σ → ℚ := fun i => u ᵥ* M.wordMatrix ℚ (w.take i)
  have hxZ : ∀ i, x i ∈ Z := fun i => DFA.zeroSum_le_comap_vecMulLinear (M := M) _ hu
  let vec : Fin (L + 1) → Z := fun i => ⟨x i, hxZ i⟩
  have hdep : ¬ LinearIndependent ℚ vec := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    have : Module.finrank ℚ Z ≤ Fintype.card σ - 1 := finrank_zeroSum_le
    simp only [Fintype.card_fin] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨cf, hsum0, p₀, hp₀⟩ := hdep
  let Pnz : Finset (Fin (L + 1)) := univ.filter fun p => cf p ≠ 0
  obtain ⟨q, hqmem, hqmax⟩ :=
    Finset.exists_max_image Pnz (fun p => p.val) ⟨p₀, by simp [Pnz, hp₀]⟩
  have hcq : cf q ≠ 0 := (mem_filter.mp hqmem).2
  have hsumP : ∑ p ∈ Pnz, cf p • x p = 0 := by
    have hval := congrArg Subtype.val hsum0
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] at hval
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun p => cf p ≠ 0)] at hval
    have hrest : ∑ p ∈ univ.filter (fun p => ¬ cf p ≠ 0), cf p • x p = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [not_not.mp (mem_filter.mp hp).2, zero_smul]
    rw [hrest, add_zero] at hval
    exact hval
  have hxq : x q = ∑ p ∈ Pnz.erase q, (-(cf p / cf q)) • x p := by
    have hadd := Finset.add_sum_erase Pnz (fun p => cf p • x p) hqmem
    rw [hsumP] at hadd
    have hcqx : cf q • x q = - ∑ p ∈ Pnz.erase q, cf p • x p := eq_neg_of_add_eq_zero_left hadd
    calc x q = (cf q)⁻¹ • (cf q • x q) := by rw [smul_smul, inv_mul_cancel₀ hcq, one_smul]
      _ = (cf q)⁻¹ • (- ∑ p ∈ Pnz.erase q, cf p • x p) := by rw [hcqx]
      _ = ∑ p ∈ Pnz.erase q, (-(cf p / cf q)) • x p := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, ← neg_smul, div_eq_inv_mul]
  have hlt : ∀ p ∈ Pnz.erase q, p.val < q.val := by
    intro p hp
    refine lt_of_le_of_ne (hqmax p (Finset.mem_of_mem_erase hp)) fun h => ?_
    exact Finset.ne_of_mem_erase hp (Fin.ext h)
  have hw : u ᵥ* M.wordMatrix ℚ w = x q ᵥ* M.wordMatrix ℚ (w.drop q) := by
    simp only [x, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append, List.take_append_drop]
  rw [hw, hxq, Matrix.sum_vecMul, sum_dotProduct]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Matrix.smul_vecMul, smul_dotProduct]
  have hpq := hlt p hp
  have hq := q.isLt
  simp only [x, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append]
  rw [ih _ ?_ ?_, smul_zero]
  · have h1 := ctrlCount_take_le (a := a) w (le_of_lt hpq)
    have h2 := List.take_append_drop q.val w
    have h3 : ctrlCount a w = ctrlCount a (w.take q) + ctrlCount a (w.drop q) := by
      rw [← ctrlCount_append, h2]
    rw [ctrlCount_append]
    omega
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

/-- **One level of the induction.** -/
theorem IsOneCluster.orth_level (hC : IsOneCluster M a c m ℓ) {S : Finset σ}
    (hS : S ⊆ cyc M a c m)
    (hshort : ∀ w : List α, w.length ≤ Fintype.card σ → nu M a c m ℓ S w ≤ S.card)
    {r : ℕ} (hprev : ∀ r' < r, OrthC M a c m ℓ S r') : OrthC M a c m ℓ S r := by
  have key : ∀ L f w, ctrlCount a w ≤ r → w.length = L →
      (uC M a c m f ᵥ* M.wordMatrix ℚ w) ⬝ᵥ zS M a ℓ S = 0 := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      intro f w hw hL
      by_cases hlt : ctrlCount a w < r
      · rw [pair_uC, hprev _ hlt f w le_rfl, sub_self]
      by_cases hsh : w.length + 1 ≤ Fintype.card σ
      · rw [pair_uC, hC.level_short' hS hshort hprev f w (by omega) hsh,
          hC.nu_eq_card hS hprev w hw, sub_self]
      · exact pair_zero_of_long _ (uC_mem_zeroSum f) _ w (by omega) fun w' hc hl =>
          ih w'.length (hL ▸ hl) f w' (hc.trans hw) rfl
  intro f w hw
  have := key _ f w hw rfl
  rw [pair_uC, sub_eq_zero] at this
  exact_mod_cast this

/-- **Relative extension for one-cluster automata** (Zhu's theorem; Béal–Berlinkov–Perrin,
Steinberg). Let `a` be a letter whose functional graph has the single cycle `C` of length `m`
(`C = {c a^j : j < m}`), every state reaching `C` within `ℓ` steps. In a synchronizing automaton,
every nonempty `S ⊊ C` has a word `w` of length at most `n` with
`|{q ∈ C : q · w a^ℓ ∈ S}| > |S|`. -/
theorem IsOneCluster.relative_extension (hC : IsOneCluster M a c m ℓ) (hM : M.IsSynchronizing)
    {S : Finset σ} (hS : S ⊆ cyc M a c m) (hS0 : S.Nonempty) (hS1 : S ≠ cyc M a c m) :
    ∃ w : List α, w.length ≤ Fintype.card σ ∧
      S.card < ((cyc M a c m).filter fun q => M.evalFrom q (w ++ List.replicate ℓ a) ∈ S).card := by
  by_contra hcon
  push Not at hcon
  have hshort : ∀ w : List α, w.length ≤ Fintype.card σ → nu M a c m ℓ S w ≤ S.card :=
    fun w hw => hcon w hw
  have horth : ∀ r, OrthC M a c m ℓ S r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih => exact hC.orth_level hS hshort ih
  have hconst : ∀ w, nu M a c m ℓ S w = S.card := by
    intro w
    induction w with
    | nil => exact hC.nu_nil hS
    | cons f w ih => rw [horth _ f w le_rfl, ih]
  obtain ⟨z, p0, hz⟩ := hM
  have h1 := hconst z
  unfold nu at h1
  simp only [DFA.evalFrom_of_append, hz] at h1
  have hlt : S.card < (cyc M a c m).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS, hS1⟩)
  have hpos : 0 < S.card := hS0.card_pos
  by_cases hq : M.evalFrom p0 (List.replicate ℓ a) ∈ S
  · simp only [hq, Finset.filter_true] at h1
    omega
  · simp [hq] at h1
    omega

end Induction

/-! ### Initialization and the reset bound (Zhu, Thm 2.4) -/

section Reset

open Finset Matrix

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {a : α} {c : σ} {m ℓ : ℕ}

/-- `(𝟙_C P_x)(y) = |{q ∈ C : q · x = y}|`. -/
theorem indC_vecMul_apply (x : List α) (y : σ) :
    (indC M a c m ᵥ* M.wordMatrix ℚ x) y =
      (((cyc M a c m).filter fun q => M.evalFrom q x = y).card : ℚ) := by
  simp only [Matrix.vecMul, dotProduct, indC, DFA.wordMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.sum_boole]
  congr 2
  ext q
  simp

theorem IsOneCluster.cyc_mul (hC : IsOneCluster M a c m ℓ) {x : σ} (hx : x ∈ cyc M a c m)
    (k : ℕ) : apow M a x (m * k) = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, apow_add, ih, hC.cyc_per hx]

theorem IsOneCluster.evalFrom_mem (hC : IsOneCluster M a c m ℓ) (q : σ) (w : List α) :
    M.evalFrom q (w ++ List.replicate ℓ a) ∈ cyc M a c m := by
  rw [DFA.evalFrom_of_append]
  exact hC.reach_mem _

/-- If `w a^ℓ` is injective on `C`, then `𝟙_C P_{w a^ℓ} = 𝟙_C`. -/
theorem IsOneCluster.indC_of_injOn (hC : IsOneCluster M a c m ℓ) (w : List α)
    (hinj : ∀ q1 ∈ cyc M a c m, ∀ q2 ∈ cyc M a c m,
      M.evalFrom q1 (w ++ List.replicate ℓ a) = M.evalFrom q2 (w ++ List.replicate ℓ a) →
        q1 = q2) :
    indC M a c m ᵥ* M.wordMatrix ℚ (w ++ List.replicate ℓ a) = indC M a c m := by
  funext y
  rw [indC_vecMul_apply]
  set g := fun q => M.evalFrom q (w ++ List.replicate ℓ a)
  by_cases hy : y ∈ cyc M a c m
  · have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := cyc M a c m) (t := cyc M a c m)
      (fun q _ => g q) (fun q _ => hC.evalFrom_mem q w)
      (fun q1 q2 h1 h2 h => hinj q1 h1 q2 h2 h) le_rfl y hy
    obtain ⟨q0, hq0, hq0y⟩ := hsurj
    have : (cyc M a c m).filter (fun q => g q = y) = {q0} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hqy⟩
        exact hinj q hq q0 hq0 (hqy.trans hq0y)
      · rintro rfl
        exact ⟨hq0, hq0y.symm⟩
    rw [this, Finset.card_singleton]
    simp [indC, hy]
  · have : (cyc M a c m).filter (fun q => g q = y) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hqy
      exact hy (hqy ▸ hC.evalFrom_mem q w)
    rw [this, Finset.card_empty]
    simp [indC, hy]

/-- The left kernel of `T^ℓ` has dimension at most `n − m`. -/
theorem IsOneCluster.finrank_ker_le (hC : IsOneCluster M a c m ℓ) :
    Module.finrank ℚ (LinearMap.ker (Matrix.vecMulLinear (M.wordMatrix ℚ (List.replicate ℓ a)))) ≤
      Fintype.card σ - m := by
  set φ := Matrix.vecMulLinear (M.wordMatrix ℚ (List.replicate ℓ a))
  have hY : Yc M a c m ≤ LinearMap.range φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    refine ⟨Pi.single (apow M a x (m * ℓ - ℓ)) 1, ?_⟩
    simp only [φ, Matrix.vecMulLinear_apply, single_vecMul_wordMatrix]
    change (Pi.single (apow M a (apow M a x (m * ℓ - ℓ)) ℓ) (1 : ℚ) : σ → ℚ) = _
    have hle : ℓ ≤ m * ℓ := Nat.le_mul_of_pos_left ℓ hC.pos
    rw [← apow_add, Nat.sub_add_cancel hle, hC.cyc_mul x.2]
  have h1 := Submodule.finrank_mono hY
  rw [finrank_Yc, hC.card_cyc] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

/-- **Long words for the initialization.** If `𝟙_C P_{w a^ℓ} = 𝟙_C` for every `w` of length at
most `n − m + 1`, then it holds for every word. -/
theorem IsOneCluster.indC_all (hC : IsOneCluster M a c m ℓ)
    (hshort : ∀ w : List α, w.length ≤ Fintype.card σ - m + 1 →
      indC M a c m ᵥ* M.wordMatrix ℚ (w ++ List.replicate ℓ a) = indC M a c m) :
    ∀ w : List α, indC M a c m ᵥ* M.wordMatrix ℚ (w ++ List.replicate ℓ a) = indC M a c m := by
  classical
  have hm := hC.pos
  set P := M.wordMatrix ℚ (List.replicate ℓ a)
  set N := LinearMap.ker (Matrix.vecMulLinear P)
  set E := Submodule.span ℚ {indC M a c m} ⊔ N
  have hE : Module.finrank ℚ E ≤ Fintype.card σ - m + 1 := by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℚ {indC M a c m}) N
    have h2 : Module.finrank ℚ (Submodule.span ℚ ({indC M a c m} : Set (σ → ℚ))) ≤ 1 :=
      (finrank_span_le_card ({indC M a c m} : Set (σ → ℚ))).trans (by simp)
    have h3 : Module.finrank ℚ N ≤ Fintype.card σ - m := hC.finrank_ker_le
    have h1' : Module.finrank ℚ E ≤ Module.finrank ℚ (Submodule.span ℚ ({indC M a c m} : Set _)) +
      Module.finrank ℚ N := h1
    omega
  have hG : ∀ x : List α, indC M a c m ᵥ* M.wordMatrix ℚ (x ++ List.replicate ℓ a) =
      (indC M a c m ᵥ* M.wordMatrix ℚ x) ᵥ* P := fun x => by
    rw [DFA.wordMatrix_append, Matrix.vecMul_vecMul]
  have h0 : indC M a c m ᵥ* P = indC M a c m := by
    have := hshort [] (by simp)
    simpa using this
  have hsumC : ∀ x : List α, ∑ y, (indC M a c m ᵥ* M.wordMatrix ℚ x) y = m := by
    intro x
    rw [DFA.sum_vecMul_wordMatrix]
    simp only [indC]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hC.card_cyc]
  have key : ∀ L, ∀ w : List α, w.length = L →
      indC M a c m ᵥ* M.wordMatrix ℚ (w ++ List.replicate ℓ a) = indC M a c m := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      intro w hL
      by_cases hsh : L ≤ Fintype.card σ - m + 1
      · exact hshort w (by omega)
      let x : Fin L → σ → ℚ := fun i => indC M a c m ᵥ* M.wordMatrix ℚ (w.take i)
      have hxE : ∀ i, x i ∈ E := by
        intro i
        have hxi : x i ᵥ* P = indC M a c m := by
          rw [← hG]
          exact ih _ (by rw [List.length_take]; omega) _ rfl
        have : x i = indC M a c m + (x i - indC M a c m) := by abel
        rw [this]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
          (Submodule.mem_sup_right ?_)
        rw [LinearMap.mem_ker, map_sub, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
          hxi, h0, sub_self]
      let vec : Fin L → E := fun i => ⟨x i, hxE i⟩
      have hdep : ¬ LinearIndependent ℚ vec := by
        intro hli
        have hle := hli.fintype_card_le_finrank
        simp only [Fintype.card_fin] at hle
        omega
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨cf, hsum0, p₀, hp₀⟩ := hdep
      have hsum : ∑ i, cf i • x i = 0 := by
        have hval := congrArg Subtype.val hsum0
        simpa using hval
      let Pnz : Finset (Fin L) := univ.filter fun p => cf p ≠ 0
      obtain ⟨q, hqmem, hqmax⟩ :=
        Finset.exists_max_image Pnz (fun p => p.val) ⟨p₀, by simp [Pnz, hp₀]⟩
      have hcq : cf q ≠ 0 := (mem_filter.mp hqmem).2
      have hzero : ∀ p : Fin L, q.val < p.val → cf p = 0 := by
        intro p hp
        by_contra h
        have := hqmax p (by simp [Pnz, h])
        omega
      -- coordinate sums: Σ cf = 0
      have hcsum : ∑ i, cf i = 0 := by
        have := congrArg (fun v : σ → ℚ => ∑ y, v y) hsum
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Finset.sum_const_zero] at this
        rw [Finset.sum_comm] at this
        simp only [← Finset.mul_sum, x, hsumC] at this
        rw [← Finset.sum_mul] at this
        exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast hm.ne')
      -- apply `P_{drop q w} P`
      set D := M.wordMatrix ℚ (w.drop q ++ List.replicate ℓ a)
      have happ := congrArg (fun v => v ᵥ* D) hsum
      simp only [Matrix.sum_vecMul, Matrix.smul_vecMul, Matrix.zero_vecMul] at happ
      have hterm : ∀ p : Fin L, cf p • (x p ᵥ* D) = cf p • (if p = q then
          indC M a c m ᵥ* M.wordMatrix ℚ (w ++ List.replicate ℓ a) else indC M a c m) := by
        intro p
        rcases lt_trichotomy p.val q.val with hpq | hpq | hpq
        · rw [ite_eq_right (fun h => by subst h; omega)]
          congr 1
          simp only [x, D, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append, ← List.append_assoc]
          exact ih _ (by
            simp only [List.length_append, List.length_take, List.length_drop]
            have := q.isLt
            omega) _ rfl
        · have hpq' : p = q := Fin.ext hpq
          subst hpq'
          rw [ite_eq_left rfl]
          congr 1
          simp only [x, D, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append, ← List.append_assoc,
            List.take_append_drop]
        · rw [hzero p hpq, zero_smul, zero_smul]
      simp only [hterm] at happ
      have hsplit : ∑ p : Fin L, cf p • (if p = q then
          indC M a c m ᵥ* M.wordMatrix ℚ (w ++ List.replicate ℓ a) else indC M a c m) =
          (∑ p, cf p) • indC M a c m + cf q •
            (indC M a c m ᵥ* M.wordMatrix ℚ (w ++ List.replicate ℓ a) - indC M a c m) := by
        rw [Finset.sum_smul, smul_sub, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ (fun p => cf p • indC M a c m) (Finset.mem_univ q), ite_eq_left rfl]
        rw [Finset.sum_congr rfl fun p hp => by rw [ite_eq_right (Finset.ne_of_mem_erase hp)]]
        abel
      rw [hsplit, hcsum, zero_smul, zero_add, smul_eq_zero] at happ
      rcases happ with h | h
      · exact absurd h hcq
      · exact sub_eq_zero.mp h
  exact fun w => key _ w rfl

/-- **Initialization** (Zhu). If `m ≥ 2` and `M` is synchronizing, some word `w` with
`|w| ≤ n − m + 1` makes `w a^ℓ` non-injective on `C`. -/
theorem IsOneCluster.init (hC : IsOneCluster M a c m ℓ) (hm2 : 2 ≤ m) (hM : M.IsSynchronizing) :
    ∃ w : List α, w.length ≤ Fintype.card σ - m + 1 ∧ ∃ q1 ∈ cyc M a c m, ∃ q2 ∈ cyc M a c m,
      q1 ≠ q2 ∧ M.evalFrom q1 (w ++ List.replicate ℓ a) = M.evalFrom q2 (w ++ List.replicate ℓ a) := by
  by_contra hcon
  push Not at hcon
  have hall := hC.indC_all fun w hw => hC.indC_of_injOn w fun q1 h1 q2 h2 h => by
    by_contra hne
    exact hcon w hw q1 h1 q2 h2 hne h
  obtain ⟨z, p0, hz⟩ := hM
  set y0 := M.evalFrom p0 (List.replicate ℓ a)
  have h1 := congrFun (hall z) y0
  rw [indC_vecMul_apply] at h1
  have hfil : (cyc M a c m).filter (fun q => M.evalFrom q (z ++ List.replicate ℓ a) = y0) =
      cyc M a c m := by
    apply Finset.filter_true_of_mem
    intro q _
    rw [DFA.evalFrom_of_append, hz]
  have hy0 : y0 ∈ cyc M a c m := hC.reach_mem p0
  rw [hfil, hC.card_cyc] at h1
  simp only [indC, hy0, ite_true] at h1
  have : (m : ℚ) = 1 := h1
  have : m = 1 := by exact_mod_cast this
  omega

/-- Growing a subset of `C` backwards: for nonempty `S ⊆ C`, some word of length at most
`(m − |S|)(n + ℓ)` maps all of `C` into `S`. -/
theorem IsOneCluster.grow (hC : IsOneCluster M a c m ℓ) (hM : M.IsSynchronizing) :
    ∀ d, ∀ S : Finset σ, S ⊆ cyc M a c m → S.Nonempty → m - S.card = d →
      ∃ u : List α, u.length ≤ d * (Fintype.card σ + ℓ) ∧
        ∀ q ∈ cyc M a c m, M.evalFrom q u ∈ S := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro S hS hS0 hd
    by_cases hSC : S = cyc M a c m
    · exact ⟨[], by simp, fun q hq => by simpa [hSC] using hq⟩
    obtain ⟨w, hw, hlt⟩ := hC.relative_extension hM hS hS0 hSC
    set S' := (cyc M a c m).filter fun q => M.evalFrom q (w ++ List.replicate ℓ a) ∈ S
    have hS' : S' ⊆ cyc M a c m := Finset.filter_subset _ _
    have hS'0 : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hcard := Finset.card_le_card hS'
    rw [hC.card_cyc] at hcard
    obtain ⟨u', hu', hmap⟩ := ih (m - S'.card) (by omega) S' hS' hS'0 rfl
    refine ⟨u' ++ (w ++ List.replicate ℓ a), ?_, fun q hq => ?_⟩
    · have hmul : (m - S'.card + 1) * (Fintype.card σ + ℓ) ≤ d * (Fintype.card σ + ℓ) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [add_one_mul] at hmul
      simp only [List.length_append, List.length_replicate]
      omega
    · rw [DFA.evalFrom_of_append]
      exact (Finset.mem_filter.mp (hmap q hq)).2

/-- **Zhu's reset bound** (Thm 2.4). A synchronizing automaton with a one-cluster letter
(cycle length `m`, height at most `ℓ`) has a reset word of length at most
`(m − 1)(n − 1) + m ℓ`. -/
theorem IsOneCluster.reset_bound (hC : IsOneCluster M a c m ℓ) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (m - 1) * (Fintype.card σ - 1) + m * ℓ := by
  have hm := hC.pos
  have hmn := hC.card_le
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · -- `m = 1`: `a^ℓ` sends every state to the single cycle state
    obtain rfl : m = 1 := by omega
    refine ⟨List.replicate ℓ a, ⟨c, fun q => ?_⟩, by simp⟩
    have hq := hC.reach_mem q
    have hcc := hC.apow_mem 0
    have hcard := hC.card_cyc
    exact Finset.card_le_one.mp (by omega) _ hq _ hcc
  obtain ⟨w0, hw0, q1, hq1, q2, hq2, hne, heq⟩ := hC.init hm2 hM
  set p := M.evalFrom q1 (w0 ++ List.replicate ℓ a)
  set S1 := (cyc M a c m).filter fun q => M.evalFrom q (w0 ++ List.replicate ℓ a) = p
  have hS1 : S1 ⊆ cyc M a c m := Finset.filter_subset _ _
  have h2 : 1 < S1.card :=
    Finset.one_lt_card.mpr ⟨q1, by simp [S1, hq1, p], q2, by simp [S1, hq2, p, heq], hne⟩
  obtain ⟨u, hu, hmap⟩ := hC.grow hM _ S1 hS1 (Finset.card_pos.mp (by omega)) rfl
  refine ⟨List.replicate ℓ a ++ u ++ (w0 ++ List.replicate ℓ a), ⟨p, fun q => ?_⟩, ?_⟩
  · have := (Finset.mem_filter.mp (hmap _ (hC.reach_mem q))).2
    simpa [DFA.evalFrom_of_append, apow] using this
  · have hcard := Finset.card_le_card hS1
    rw [hC.card_cyc] at hcard
    have hu' : u.length ≤ (m - 2) * (Fintype.card σ + ℓ) :=
      hu.trans (Nat.mul_le_mul_right _ (by omega))
    simp only [List.length_append, List.length_replicate]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, Fintype.card σ = k + 2 + t := ⟨Fintype.card σ - (k + 2), by omega⟩
    rw [ht] at hu' hw0 ⊢
    rw [show k + 2 - 2 = k by omega] at hu'
    rw [show k + 2 + t - (k + 2) + 1 = t + 1 by omega] at hw0
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 + t - 1 = k + 1 + t by omega]
    have e : ℓ + k * (k + 2 + t + ℓ) + (t + 1) + ℓ = (k + 1) * (k + 1 + t) + (k + 2) * ℓ := by
      ring
    omega

/-- **Corollary: the Černý bound.** If moreover `ℓ ≤ n − m`, the reset bound is at most
`(n − 1)²`. -/
theorem IsOneCluster.reset_bound_cerny (hC : IsOneCluster M a c m ℓ) (hM : M.IsSynchronizing)
    (hℓ : ℓ ≤ Fintype.card σ - m) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := hC.reset_bound hM
  refine ⟨w, hw, hlen.trans ?_⟩
  have hm := hC.pos
  have hmn := hC.card_le
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, Fintype.card σ = k + 1 + t := ⟨Fintype.card σ - (k + 1), by omega⟩
  rw [ht] at hℓ ⊢
  rw [show k + 1 + t - (k + 1) = t by omega] at hℓ
  rw [show k + 1 - 1 = k by omega, show k + 1 + t - 1 = k + t by omega]
  have h1 : (k + 1) * ℓ ≤ (k + 1) * t := Nat.mul_le_mul_left _ hℓ
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · have : ℓ = 0 := by omega
    subst this
    nlinarith
  · have h2 : (k + 1) * t ≤ (k + t) * t := Nat.mul_le_mul_right _ (by omega)
    nlinarith

end Reset

end Cerny.Multiscale.OneCluster
