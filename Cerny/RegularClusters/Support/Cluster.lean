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

public import Cerny.RegularClusters.Support.Spectral
public import Cerny.RegularClusters.Support.GroupCharpoly

@[expose] public section

/-!
# Regular clusters, part 3: the spectrum, joint nilpotence and the relative spectral criterion

Steinberg's *regular cluster* question asks whether Zhu's one-cluster theorem
(arXiv:2607.19675) extends to the following situation. `M` is a DFA on `n` states, `C` a set of
`m` states, `Γ` a set of letters and `G` a group with a bijection `e : C ≃ G` such that every
`a ∈ Γ` maps `C` into itself as the right translation `e(q · a) = e(q) φ(a)`; `φ(Γ)` generates
`G`; and every `Γ`-word of length `ℓ` drives every state into `C` (`IsRegularCluster`). The
one-cluster case is `Γ = {a}`, `G` cyclic; the group case is `C = Q`, `ℓ = 0`.

## Results

* `cluster_charpoly_factor`: with `A = Σ_{a ∈ Γ} P_a` acting on rows,
  `χ_Z(A) = X^{n − m} · χ_{Z,C}`, where `χ_{Z,C}` is the characteristic polynomial of the Cayley
  matrix of `(G, φ(Γ))` on the zero-sum vectors of `G` (`chiZC`, via
  `GroupDubucCH.charpoly_eq_mul_red`). The proof: `Y = span {e_c : c ∈ C}` is `A`-invariant,
  `A` on `Y` is the Cayley matrix (`charpoly_res_YC`), `A^ℓ` maps every row into `Y`, so `A` is
  nilpotent on the quotient (`charpoly_quot_YC = X^{n−m}`), and the zero-sum quotient
  contributes `X − |Γ|` (`charpoly_quot_zeroSum_A`).
* `IsRegularCluster.tail_card_sub`: joint nilpotence. Every `Γ`-word of length `n − m` already
  drives every state into `C` (the sets reachable by `Γ`-words of length `j` decrease strictly
  until they are inside `C`). Hence `IsRegularCluster.of_card_sub`: the cluster condition holds
  with `ℓ = n − m`, and the Černý corollary needs no hypothesis on `ℓ`.
* `IsRegularCluster.pad`: padding by rotating the tail. For a tail `τ ∈ Γ^ℓ` and `γ ∈ Γ`,
  `τ γ^{km} ≡ τ` on all states (`γ^m` is the identity on `C`), and `τ γ^{km} = ρ τ'` with
  `|ρ| = km` and `τ' ∈ Γ^ℓ`. So a short word can be padded into the window `[n − m, n − 1]` by
  `ρ`, replacing the tail `τ` by `τ'`. This is why `ClusterBridge` quantifies over all tails.
* `reset_bound_of_regular_cluster_spectral` (relative spectral criterion): if every coefficient of
  `χ_{Z,C}` is nonnegative and `c_0, …, c_{m−1}` are positive, then
  `rt(M) ≤ (m − 1)(n − 1) + m ℓ`; `cerny_of_regular_cluster_spectral`: `rt(M) ≤ (n − 1)²`.
  The positivity is needed at every window index (zero coefficients are not harmless); the finer
  hypothesis is `SpectralWitness`, used through `extension_of_nonnegative_charpoly`.
* `one_cluster_bridge`, `one_cluster_reset_bound`: Zhu's one-cluster theorem
  (`OneCluster.reset_bound`) recovered as an instance: `χ_{Z,C} = 1 + X + ⋯ + X^{m−1}`.

The one-cluster case is Zhu's theorem; the question for regular clusters is Steinberg's.
-/

set_option linter.unusedSectionVars false

namespace Cerny.Multiscale.RegularCluster

open Finset Matrix Polynomial Cerny.Core

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

/-- **Regular cluster.** `Γ` acts on `C` by right translations of `G` (via `e : C ≃ G` and
`φ : α → G`), `φ(Γ)` generates `G`, and every `Γ`-word of length `ℓ` drives every state into
`C`. -/
structure IsRegularCluster (M : DFA α σ) (Γ : Finset α) (C : Finset σ) (G : Type*) [Group G]
    (e : C ≃ G) (φ : α → G) (ℓ : ℕ) : Prop where
  stable : ∀ a ∈ Γ, ∀ q ∈ C, M.step q a ∈ C
  transl : ∀ a (ha : a ∈ Γ) q (hq : q ∈ C), e ⟨M.step q a, stable a ha q hq⟩ = e ⟨q, hq⟩ * φ a
  gen : Subgroup.closure (φ '' (Γ : Set α)) = ⊤
  tail : ∀ u : List α, (∀ a ∈ u, a ∈ Γ) → u.length = ℓ → ∀ q, M.evalFrom q u ∈ C

/-- The tails `Γ^ℓ`. -/
def tailSet (Γ : Finset α) (ℓ : ℕ) : Set (List α) := {τ | IsGWord Γ τ ∧ τ.length = ℓ}

variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {G : Type*} [Group G] {e : C ≃ G}
  {φ : α → G} {ℓ : ℕ}

theorem IsRegularCluster.isGammaPerm (hR : IsRegularCluster M Γ C G e φ ℓ) :
    IsGammaPerm M Γ C where
  stable := hR.stable
  inj a ha q hq q' hq' h := by
    have h1 := hR.transl a ha q hq
    have h2 := hR.transl a ha q' hq'
    have h3 : (⟨M.step q a, hR.stable a ha q hq⟩ : C) = ⟨M.step q' a, hR.stable a ha q' hq'⟩ :=
      Subtype.ext h
    rw [h3] at h1
    have : e ⟨q, hq⟩ = e ⟨q', hq'⟩ := mul_right_cancel (h1.symm.trans h2)
    exact congrArg Subtype.val (e.injective this)

theorem IsRegularCluster.isTailSet (hR : IsRegularCluster M Γ C G e φ ℓ) :
    IsTailSet M Γ C (tailSet Γ ℓ) ℓ :=
  fun τ hτ => ⟨hτ.1, hR.tail τ hτ.1 hτ.2, hτ.2⟩

theorem tailSet_nonempty (hΓ : Γ.Nonempty) (ℓ : ℕ) : (tailSet Γ ℓ).Nonempty := by
  obtain ⟨b, hb⟩ := hΓ
  exact ⟨List.replicate ℓ b, fun a ha => (List.eq_of_mem_replicate ha) ▸ hb, by simp⟩

/-! ### Powers of a letter of `Γ` -/

theorem IsRegularCluster.evalFrom_replicate (hR : IsRegularCluster M Γ C G e φ ℓ) {γ : α}
    (hγ : γ ∈ Γ) (k : ℕ) (c : σ) (hc : c ∈ C) :
    ∃ hk : M.evalFrom c (List.replicate k γ) ∈ C,
      e ⟨M.evalFrom c (List.replicate k γ), hk⟩ = e ⟨c, hc⟩ * φ γ ^ k := by
  induction k with
  | zero => exact ⟨hc, by simp⟩
  | succ k ih =>
    obtain ⟨hk, hek⟩ := ih
    have hmem : M.step (M.evalFrom c (List.replicate k γ)) γ ∈ C := hR.stable γ hγ _ hk
    have e1 : M.evalFrom c (List.replicate (k + 1) γ) =
        M.step (M.evalFrom c (List.replicate k γ)) γ := by
      rw [List.replicate_succ', DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    refine ⟨e1 ▸ hmem, ?_⟩
    have := hR.transl γ hγ _ hk
    rw [hek] at this
    rw [pow_succ, ← mul_assoc, ← this]
    congr 2

theorem IsRegularCluster.replicate_fix [Fintype G] (hR : IsRegularCluster M Γ C G e φ ℓ)
    {γ : α} (hγ : γ ∈ Γ) (k : ℕ) (c : σ) (hc : c ∈ C) :
    M.evalFrom c (List.replicate (C.card * k) γ) = c := by
  obtain ⟨hk, hek⟩ := hR.evalFrom_replicate hγ (C.card * k) c hc
  have hcard : C.card = Fintype.card G := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr e
  have h1 : φ γ ^ (C.card * k) = 1 := by rw [hcard, pow_mul, pow_card_eq_one, one_pow]
  rw [h1, mul_one] at hek
  exact congrArg Subtype.val (e.injective hek)

/-- **Padding by rotating the tail.** -/
theorem IsRegularCluster.pad [Fintype G] (hR : IsRegularCluster M Γ C G e φ ℓ)
    (hΓ : Γ.Nonempty) (hmn : C.card ≤ Fintype.card σ) (hm : 0 < C.card) :
    ∀ τ ∈ tailSet Γ ℓ, ∀ L, L < Fintype.card σ - C.card → ∃ τ' ∈ tailSet Γ ℓ,
      ∃ ρ : List α, IsGWord Γ ρ ∧ Fintype.card σ - C.card ≤ L + ρ.length ∧
        L + ρ.length + 1 ≤ Fintype.card σ ∧ ∀ q, M.evalFrom q (ρ ++ τ') = M.evalFrom q τ := by
  intro τ hτ L hL
  obtain ⟨γ, hγ⟩ := hΓ
  set m := C.card
  set d := Fintype.card σ - m - L
  set k := (d + m - 1) / m
  have hk1 : k * m ≤ d + m - 1 := Nat.div_mul_le_self _ _
  have hk2 : d + m - 1 < m * (k + 1) := Nat.lt_mul_div_succ _ hm
  set W := τ ++ List.replicate (m * k) γ
  have hWG : IsGWord Γ W := isGWord_append hτ.1 (fun a ha => (List.eq_of_mem_replicate ha) ▸ hγ)
  have hWl : W.length = ℓ + m * k := by simp [W, hτ.2]
  refine ⟨W.drop (m * k), ⟨fun a ha => hWG a (List.mem_of_mem_drop ha), by
      rw [List.length_drop, hWl]; omega⟩, W.take (m * k),
    fun a ha => hWG a (List.mem_of_mem_take ha), ?_, ?_, ?_⟩
  · rw [List.length_take, hWl, min_eq_left (by omega)]
    rw [Nat.mul_comm] at hk1
    rw [Nat.mul_add, Nat.mul_one] at hk2
    generalize m * k = K at *
    omega
  · rw [List.length_take, hWl, min_eq_left (by omega)]
    rw [Nat.mul_comm] at hk1
    rw [Nat.mul_add, Nat.mul_one] at hk2
    generalize m * k = K at *
    omega
  · intro q
    rw [List.take_append_drop, DFA.evalFrom_of_append]
    exact hR.replicate_fix hγ k _ (hR.tail τ hτ.1 hτ.2 q)

/-! ### The spectrum -/

section Spectrum

variable [Fintype G] [DecidableEq G]

variable (Γ) in
/-- The Cayley matrix of `(G, φ(Γ))`: `Cay(g, h) = |{a ∈ Γ : g φ(a) = h}|`. -/
def cay (φ : α → G) : Matrix G G ℚ :=
  Matrix.of fun g h => ∑ a ∈ Γ, if g * φ a = h then (1 : ℚ) else 0

variable (Γ) in
/-- `χ_{Z,C}`: the characteristic polynomial of the Cayley matrix on the zero-sum vectors. -/
noncomputable def chiZC (φ : α → G) : ℚ[X] :=
  (GroupDubucCH.red (1 : G) (cay Γ φ)).charpoly

theorem cay_row_sum (g : G) : ∑ h, cay Γ φ g h = (Γ.card : ℚ) := by
  simp only [cay, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp

theorem charpoly_cay : (cay Γ φ).charpoly = (X - Polynomial.C (Γ.card : ℚ)) * chiZC Γ φ :=
  GroupDubucCH.charpoly_eq_mul_red (o := (1 : G)) cay_row_sum

theorem YC_stable (h : IsGammaPerm M Γ C) : YC C ≤ (YC C).comap (Aop M Γ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, Aop_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  simp only [OneCluster.Tb, Matrix.vecMulLinear_apply, OneCluster.single_vecMul_wordMatrix]
  have hx : M.evalFrom (x : σ) [a] ∈ C := by
    rw [DFA.evalFrom_singleton]; exact h.stable a ha x x.2
  exact Submodule.subset_span ⟨⟨_, hx⟩, rfl⟩

/-- Rows reachable from `e_s` by `Γ`-words of length `k`. -/
def Rk (M : DFA α σ) (Γ : Finset α) (s : σ) (k : ℕ) : Submodule ℚ (σ → ℚ) :=
  Submodule.span ℚ {v | ∃ x, IsGWord Γ x ∧ x.length = k ∧ v = Pi.single (M.evalFrom s x) 1}

theorem Rk_step (s : σ) (k : ℕ) : Rk M Γ s k ≤ (Rk M Γ s (k + 1)).comap (Aop M Γ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, hxl, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, Aop_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  simp only [OneCluster.Tb, Matrix.vecMulLinear_apply, OneCluster.single_vecMul_wordMatrix]
  refine Submodule.subset_span ⟨x ++ [a], isGWord_append hx (fun b hb => by simp at hb; exact hb ▸ ha), by simp [hxl], ?_⟩
  rw [DFA.evalFrom_of_append]

theorem Aop_pow_single_mem (s : σ) (k : ℕ) :
    ((Aop M Γ) ^ k) (Pi.single s 1) ∈ Rk M Γ s k := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self]
    exact Submodule.subset_span ⟨[], fun a ha => by simp at ha, rfl, rfl⟩
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact Rk_step s k ih

theorem pow_ell_mem_YC (hR : IsRegularCluster M Γ C G e φ ℓ) (v : σ → ℚ) :
    ((Aop M Γ) ^ ℓ) v ∈ YC C := by
  have hR' : ∀ s, Rk M Γ s ℓ ≤ YC C := by
    intro s
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, hxl, rfl⟩
    exact Submodule.subset_span ⟨⟨_, hR.tail x hx hxl s⟩, rfl⟩
  rw [← Finset.univ_sum_single v, map_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  have : Pi.single s (v s) = v s • Pi.single s (1 : ℚ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul]
  exact Submodule.smul_mem _ _ (hR' s (Aop_pow_single_mem s ℓ))

theorem charpoly_quot_YC (hR : IsRegularCluster M Γ C G e φ ℓ) :
    ((YC C).mapQ (YC C) (Aop M Γ) (YC_stable hR.isGammaPerm)).charpoly =
      X ^ (Fintype.card σ - C.card) := by
  have hnil : IsNilpotent ((YC C).mapQ (YC C) (Aop M Γ) (YC_stable hR.isGammaPerm)) := by
    refine ⟨ℓ, ?_⟩
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply]
    rw [OneCluster.mapQ_pow_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact pow_ell_mem_YC hR v
  rw [hnil.charpoly_eq_X_pow_finrank]
  congr 1
  have h1 := Submodule.finrank_quotient_add_finrank (YC C)
  rw [finrank_YC, Module.finrank_fintype_fun_eq_card] at h1
  omega

theorem linearIndependent_singleC :
    LinearIndependent ℚ (fun x : C => (Pi.single (x : σ) (1 : ℚ) : σ → ℚ)) := by
  have := (Pi.basisFun ℚ σ).linearIndependent.comp (fun x : C => (x : σ)) Subtype.val_injective
  convert this using 1
  funext x
  simp

/-- The basis `{e_c : c ∈ C}` of `Y`. -/
noncomputable def bY (C : Finset σ) : Module.Basis C ℚ (YC C) :=
  Module.Basis.span linearIndependent_singleC

/-- The Cayley matrix on `C`: `Cay_C(i, j) = |{a ∈ Γ : i · a = j}|`. -/
def cayC (M : DFA α σ) (Γ : Finset α) (C : Finset σ) : Matrix C C ℚ :=
  Matrix.of fun i j => ∑ a ∈ Γ, if M.step (i : σ) a = (j : σ) then (1 : ℚ) else 0

theorem sum_C_single {p : σ} (hp : p ∈ C) :
    ∑ i : C, (if p = (i : σ) then (1 : ℚ) else 0) • Pi.single (i : σ) (1 : ℚ) =
      Pi.single p 1 := by
  rw [Fintype.sum_eq_single ⟨p, hp⟩]
  · simp
  · intro i hi
    rw [ite_eq_right, zero_smul]
    intro h
    exact hi (Subtype.ext h.symm)

theorem bY_apply (j : C) : ((bY C j : YC C) : σ → ℚ) = Pi.single (j : σ) 1 := by
  exact congrArg Subtype.val (Module.Basis.span_apply linearIndependent_singleC j)

theorem res_YC_eq (h : IsGammaPerm M Γ C) :
    OneCluster.res (Aop M Γ) (YC C) (YC_stable h) = Matrix.toLin (bY C) (bY C) (cayC M Γ C)ᵀ := by
  apply (bY C).ext
  intro j
  rw [Matrix.toLin_self]
  apply Subtype.ext
  simp only [OneCluster.res, LinearMap.restrict_apply, Submodule.coe_sum, Submodule.coe_smul,
    Matrix.transpose_apply, cayC, Matrix.of_apply, bY_apply]
  rw [Aop_apply]
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [OneCluster.Tb, Matrix.vecMulLinear_apply, OneCluster.single_vecMul_wordMatrix,
    DFA.evalFrom_singleton]
  exact (sum_C_single (h.stable a ha j j.2)).symm

theorem charpoly_res_YC (hR : IsRegularCluster M Γ C G e φ ℓ) :
    (OneCluster.res (Aop M Γ) (YC C) (YC_stable hR.isGammaPerm)).charpoly =
      (cay Γ φ).charpoly := by
  rw [res_YC_eq hR.isGammaPerm, Matrix.charpoly_toLin, Matrix.charpoly_transpose,
    ← Matrix.charpoly_reindex e]
  congr 1
  ext g k
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cayC, cay, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ht := hR.transl a ha _ (e.symm g).2
  simp only [Subtype.coe_eta, Equiv.apply_symm_apply] at ht
  have hiff : M.step ((e.symm g : C) : σ) a = ((e.symm k : C) : σ) ↔ g * φ a = k := by
    constructor
    · intro h1
      rw [← ht]
      have : (⟨M.step ((e.symm g : C) : σ) a, hR.stable a ha _ (e.symm g).2⟩ : C) = e.symm k :=
        Subtype.ext h1
      rw [this, Equiv.apply_symm_apply]
    · intro h1
      rw [← h1, ← ht, Equiv.symm_apply_apply]
  by_cases h1 : g * φ a = k
  · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]
  · rw [ite_eq_right (fun h => h1 (hiff.mp h)), ite_eq_right h1]

theorem charpoly_quot_zeroSum_A [Nonempty σ] :
    ((DFA.zeroSum ℚ σ).mapQ (DFA.zeroSum ℚ σ) (Aop M Γ) zeroSum_stable_A).charpoly =
      X - Polynomial.C (Γ.card : ℚ) := by
  set f := (DFA.zeroSum ℚ σ).mapQ (DFA.zeroSum ℚ σ) (Aop M Γ) zeroSum_stable_A
  have hf : f = (Γ.card : ℚ) • (1 : Module.End ℚ _) := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun v => ?_
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, LinearMap.smul_apply, one_apply_eq_self]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, DFA.mem_zeroSum]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Aop_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [OneCluster.Tb, DFA.sum_vecMul_wordMatrix]
  have hfr : Module.finrank ℚ ((σ → ℚ) ⧸ DFA.zeroSum ℚ σ) = 1 := OneCluster.finrank_quot_zeroSum
  have hmon := LinearMap.charpoly_monic f
  have hdeg : f.charpoly.natDegree = 1 := by rw [LinearMap.charpoly_natDegree, hfr]
  have hp := hmon.eq_X_add_C hdeg
  set c0 := f.charpoly.coeff 0 with hc0
  have hCH := LinearMap.aeval_self_charpoly f
  rw [hp] at hCH
  simp only [map_add, aeval_X, aeval_C, Module.algebraMap_end_eq_smul_id] at hCH
  rw [hf] at hCH
  have : Nontrivial ((σ → ℚ) ⧸ DFA.zeroSum ℚ σ) :=
    Module.nontrivial_of_finrank_pos (by rw [hfr]; norm_num)
  obtain ⟨x, hx⟩ := exists_ne (0 : (σ → ℚ) ⧸ DFA.zeroSum ℚ σ)
  have hx' := congrArg (fun g : Module.End ℚ _ => g x) hCH
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, LinearMap.id_apply,
    LinearMap.zero_apply, ← add_smul] at hx'
  have hc : (Γ.card : ℚ) + c0 = 0 := (smul_eq_zero.mp hx').resolve_right hx
  rw [hp, show c0 = -(Γ.card : ℚ) by linarith, map_neg, sub_eq_add_neg]

/-- **The cluster charpoly factorization.** `χ_Z(A) = X^{n − m} · χ_{Z,C}`. -/
theorem cluster_charpoly_factor (hR : IsRegularCluster M Γ C G e φ ℓ) :
    chiZ M Γ = X ^ (Fintype.card σ - C.card) * chiZC Γ φ := by
  have : Nonempty C := ⟨e.symm 1⟩
  obtain ⟨⟨c, -⟩⟩ := this
  have : Nonempty σ := ⟨c⟩
  have h1 := OneCluster.charpoly_mul_quot (Aop M Γ) (YC C) (YC_stable hR.isGammaPerm)
  rw [charpoly_res_YC hR, charpoly_quot_YC hR, charpoly_cay] at h1
  have h2 := OneCluster.charpoly_mul_quot (Aop M Γ) (DFA.zeroSum ℚ σ) zeroSum_stable_A
  rw [charpoly_quot_zeroSum_A, ← chiZ] at h2
  have hX : (X - Polynomial.C (Γ.card : ℚ)) ≠ 0 := X_sub_C_ne_zero _
  apply mul_right_cancel₀ hX
  rw [← h2, h1]
  ring

end Spectrum

/-! ### Joint nilpotence: `ℓ ≤ n − m` -/

section Nilpotence

open Classical in
/-- States reachable by `Γ`-words of length exactly `j`. -/
noncomputable def Rset (M : DFA α σ) (Γ : Finset α) (j : ℕ) : Finset σ :=
  univ.filter fun p => ∃ q x, IsGWord Γ x ∧ x.length = j ∧ M.evalFrom q x = p

theorem mem_Rset {j : ℕ} {p : σ} :
    p ∈ Rset M Γ j ↔ ∃ q x, IsGWord Γ x ∧ x.length = j ∧ M.evalFrom q x = p := by
  simp [Rset]

theorem mem_Rset_succ {j : ℕ} {p : σ} :
    p ∈ Rset M Γ (j + 1) ↔ ∃ p' ∈ Rset M Γ j, ∃ b ∈ Γ, M.step p' b = p := by
  rw [mem_Rset]
  constructor
  · rintro ⟨q, x, hx, hxl, rfl⟩
    obtain ⟨y, b, rfl⟩ : ∃ y b, x = y ++ [b] := by
      rcases List.eq_nil_or_concat x with h | ⟨y, b, h⟩
      · subst h; simp at hxl
      · exact ⟨y, b, h.trans (List.concat_eq_append ..)⟩
    refine ⟨M.evalFrom q y, mem_Rset.mpr ⟨q, y, fun a ha => hx a (List.mem_append_left _ ha),
      by simpa using hxl, rfl⟩, b, hx b (by simp), ?_⟩
    rw [DFA.evalFrom_of_append, DFA.evalFrom_singleton]
  · rintro ⟨p', hp', b, hb, rfl⟩
    obtain ⟨q, x, hx, hxl, rfl⟩ := mem_Rset.mp hp'
    refine ⟨q, x ++ [b], isGWord_append hx (fun a ha => by simp at ha; exact ha ▸ hb), by simp [hxl], ?_⟩
    rw [DFA.evalFrom_of_append, DFA.evalFrom_singleton]

theorem Rset_succ_subset (j : ℕ) : Rset M Γ (j + 1) ⊆ Rset M Γ j := by
  intro p hp
  obtain ⟨q, x, hx, hxl, rfl⟩ := mem_Rset.mp hp
  cases x with
  | nil => simp at hxl
  | cons b y =>
    refine mem_Rset.mpr ⟨M.step q b, y, fun a ha => hx a (List.mem_cons_of_mem _ ha),
      by simpa using hxl, ?_⟩
    rfl

theorem Rset_stable {j : ℕ} (h : Rset M Γ (j + 1) = Rset M Γ j) :
    ∀ i, Rset M Γ (j + i) = Rset M Γ j := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    have : Rset M Γ (j + i + 1) = Rset M Γ (j + 1) := by
      ext p
      rw [mem_Rset_succ, mem_Rset_succ, ih]
    rw [← add_assoc, this, h]

theorem IsRegularCluster.Rset_subset (hR : IsRegularCluster M Γ C G e φ ℓ) {j : ℕ}
    (hj : ℓ ≤ j) : Rset M Γ j ⊆ C := by
  intro p hp
  obtain ⟨q, x, hx, hxl, rfl⟩ := mem_Rset.mp hp
  rw [← List.take_append_drop (j - ℓ) x, DFA.evalFrom_of_append]
  exact hR.tail _ (fun a ha => hx a (List.mem_of_mem_drop ha)) (by simp [hxl]; omega) _

theorem IsRegularCluster.subset_Rset (hR : IsRegularCluster M Γ C G e φ ℓ) (hΓ : Γ.Nonempty)
    (j : ℕ) : C ⊆ Rset M Γ j := by
  intro c hc
  obtain ⟨b, hb⟩ := hΓ
  have hx : IsGWord Γ (List.replicate j b) := fun a ha => (List.eq_of_mem_replicate ha) ▸ hb
  obtain ⟨q, -, hq⟩ := hR.isGammaPerm.evalFrom_surj hx c hc
  exact mem_Rset.mpr ⟨q, _, hx, by simp, hq⟩

/-- **Joint nilpotence.** Every `Γ`-word of length `n − m` drives every state into `C`. -/
theorem IsRegularCluster.tail_card_sub (hR : IsRegularCluster M Γ C G e φ ℓ)
    (hΓ : Γ.Nonempty) : ∀ u : List α, (∀ a ∈ u, a ∈ Γ) →
      u.length = Fintype.card σ - C.card → ∀ q, M.evalFrom q u ∈ C := by
  set k := Fintype.card σ - C.card
  have hsub : Rset M Γ k ⊆ C := by
    by_contra hns
    have hstrict : ∀ j < k, (Rset M Γ (j + 1)).card < (Rset M Γ j).card := by
      intro j hj
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Rset_succ_subset j, ?_⟩)
      intro heq
      apply hns
      have h1 := Rset_stable heq (k - j)
      have h2 := Rset_stable heq ℓ
      rw [show j + (k - j) = k by omega] at h1
      rw [h1, ← h2]
      exact hR.Rset_subset (by omega)
    have hcard : ∀ j ≤ k, (Rset M Γ j).card + j ≤ Fintype.card σ := by
      intro j
      induction j with
      | zero => intro _; simpa using Finset.card_le_univ (Rset M Γ 0)
      | succ j ih =>
        intro hj
        have := hstrict j (by omega)
        have := ih (by omega)
        omega
    have hk := hcard k le_rfl
    have hC := hR.subset_Rset hΓ k
    have hmn : C.card ≤ Fintype.card σ := Finset.card_le_univ _
    have heq := Finset.eq_of_subset_of_card_le hC (by omega)
    exact hns (heq ▸ subset_refl _)
  intro u hu hul q
  exact hsub (mem_Rset.mpr ⟨q, u, hu, hul, rfl⟩)

/-- The cluster condition holds with `ℓ = n − m`. -/
theorem IsRegularCluster.of_card_sub (hR : IsRegularCluster M Γ C G e φ ℓ) (hΓ : Γ.Nonempty) :
    IsRegularCluster M Γ C G e φ (Fintype.card σ - C.card) where
  stable := hR.stable
  transl := hR.transl
  gen := hR.gen
  tail := hR.tail_card_sub hΓ

end Nilpotence

/-! ### The relative spectral criterion for regular clusters -/

section Criterion

variable [Fintype G] [DecidableEq G]

theorem IsRegularCluster.spectralWitness (hR : IsRegularCluster M Γ C G e φ ℓ)
    (hΓ : Γ.Nonempty) (hpos : ∀ i < C.card, 0 < (chiZC Γ φ).coeff i) :
    SpectralWitness M Γ C (tailSet Γ ℓ) (Fintype.card σ - C.card) (chiZC Γ φ) := by
  have hm : 0 < C.card := Finset.card_pos.mpr ⟨_, (e.symm 1).2⟩
  have hmn : C.card ≤ Fintype.card σ := Finset.card_le_univ _
  exact spectralWitness_of_pad (fun i hi => hpos i (by omega)) (hR.pad hΓ hmn hm)

/-- **Relative extension for regular clusters** under the relative spectral criterion: for every
nonempty proper `S ⊆ C` there are a tail `τ ∈ Γ^ℓ` and a word `w` with `|w| ≤ n` and
`|S| < |{q ∈ C : q · w τ ∈ S}|`. -/
theorem extension_of_regular_cluster_spectral (hR : IsRegularCluster M Γ C G e φ ℓ)
    (hΓ : Γ.Nonempty) (hnn : ∀ i, 0 ≤ (chiZC Γ φ).coeff i)
    (hpos : ∀ i < C.card, 0 < (chiZC Γ φ).coeff i) (hM : M.IsSynchronizing)
    {S : Finset σ} (hS : S ⊆ C) (hS0 : S.Nonempty) (hS1 : S ≠ C) :
    ∃ τ ∈ tailSet Γ ℓ, ∃ w : List α, w.length ≤ Fintype.card σ ∧
      S.card < (C.filter fun q => M.evalFrom q (w ++ τ) ∈ S).card :=
  extension_of_nonnegative_charpoly hR.isGammaPerm hR.isTailSet (tailSet_nonempty hΓ ℓ)
    (cluster_charpoly_factor hR) hnn (hR.spectralWitness hΓ hpos) hM hS hS0 hS1

/-- **Reset bound for regular clusters, relative spectral criterion.** If every coefficient of
`χ_{Z,C}` is nonnegative and `c_0, …, c_{m−1} > 0`, then `rt(M) ≤ (m − 1)(n − 1) + m ℓ`. -/
theorem reset_bound_of_regular_cluster_spectral (hR : IsRegularCluster M Γ C G e φ ℓ)
    (hΓ : Γ.Nonempty) (hnn : ∀ i, 0 ≤ (chiZC Γ φ).coeff i)
    (hpos : ∀ i < C.card, 0 < (chiZC Γ φ).coeff i) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (C.card - 1) * (Fintype.card σ - 1) + C.card * ℓ :=
  reset_bound_cluster hR.isGammaPerm hR.isTailSet (tailSet_nonempty hΓ ℓ)
    (bridge_of_spectral (cluster_charpoly_factor hR) hnn (hR.spectralWitness hΓ hpos)) hM

/-- **The Černý bound for regular clusters, relative spectral criterion.** No hypothesis on `ℓ`
is needed (`IsRegularCluster.of_card_sub`). -/
theorem cerny_of_regular_cluster_spectral (hR : IsRegularCluster M Γ C G e φ ℓ)
    (hΓ : Γ.Nonempty) (hnn : ∀ i, 0 ≤ (chiZC Γ φ).coeff i)
    (hpos : ∀ i < C.card, 0 < (chiZC Γ φ).coeff i) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  have hR' := hR.of_card_sub hΓ
  exact cerny_cluster hR'.isGammaPerm hR'.isTailSet (tailSet_nonempty hΓ _)
    (bridge_of_spectral (cluster_charpoly_factor hR') hnn (hR'.spectralWitness hΓ hpos)) hM le_rfl

end Criterion

/-! ### Recovering the one-cluster theorem -/

section OneClusterCase

theorem exists_pad_length {m t L : ℕ} (hm : 0 < m) (hL : L < t) :
    ∃ k, t ≤ L + m * k ∧ L + m * k + 1 ≤ t + m := by
  set d := t - L
  set k := (d + m - 1) / m
  have hk1 : k * m ≤ d + m - 1 := Nat.div_mul_le_self _ _
  have hk2 : d + m - 1 < m * (k + 1) := Nat.lt_mul_div_succ _ hm
  refine ⟨k, ?_, ?_⟩ <;>
  · rw [Nat.mul_comm] at hk1
    rw [Nat.mul_add, Nat.mul_one] at hk2
    generalize m * k = K at *
    omega

theorem res_charpoly_congr {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {T T' : Module.End K V} (hT : T = T') (B : Submodule K V)
    (h : B ≤ B.comap T) (h' : B ≤ B.comap T') :
    (OneCluster.res T B h).charpoly = (OneCluster.res T' B h').charpoly := by
  subst hT
  rfl

variable {a : α} {c : σ} {m : ℕ}

theorem chiZ_singleton (hC : OneCluster.IsOneCluster M a c m ℓ) :
    chiZ M {a} = X ^ (Fintype.card σ - m) * ∑ i ∈ range m, (X : ℚ[X]) ^ i :=
  (res_charpoly_congr (by simp [Aop]) _ _ _).trans (OneCluster.charpoly_Z hC)

theorem IsOneCluster.isGammaPerm (hC : OneCluster.IsOneCluster M a c m ℓ) :
    IsGammaPerm M {a} (OneCluster.cyc M a c m) where
  stable b hb q hq := by
    rw [Finset.mem_singleton] at hb
    subst hb
    have := hC.cyc_apow hq 1
    rwa [OneCluster.apow_one] at this
  inj b hb q hq q' hq' h := by
    rw [Finset.mem_singleton] at hb
    subst hb
    have e1 := hC.cyc_per hq
    have e2 := hC.cyc_per hq'
    have hm := hC.pos
    rw [show m = 1 + (m - 1) by omega, OneCluster.apow_add, OneCluster.apow_one] at e1 e2
    rw [← e1, ← e2, h]

theorem IsOneCluster.isTailSet (hC : OneCluster.IsOneCluster M a c m ℓ) :
    IsTailSet M {a} (OneCluster.cyc M a c m) {List.replicate ℓ a} ℓ := by
  intro τ hτ
  rw [Set.mem_singleton_iff] at hτ
  subst hτ
  exact ⟨fun b hb => by rw [List.eq_of_mem_replicate hb]; simp, fun q => hC.reach_mem q, by simp⟩

theorem coeff_geom_pos {m i : ℕ} (hi : i < m) :
    0 < (∑ j ∈ range m, (X : ℚ[X]) ^ j).coeff i := by
  rw [Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow, hi]

theorem coeff_geom_nonneg (m i : ℕ) : 0 ≤ (∑ j ∈ range m, (X : ℚ[X]) ^ j).coeff i := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

/-- **The one-cluster bridge.** A one-cluster letter (Zhu) satisfies `ClusterBridge` with the
single tail `a^ℓ`, through the relative spectral criterion: `χ_{Z,C} = 1 + X + ⋯ + X^{m−1}`. -/
theorem one_cluster_bridge (hC : OneCluster.IsOneCluster M a c m ℓ) :
    ClusterBridge M {a} (OneCluster.cyc M a c m) {List.replicate ℓ a} := by
  have hm := hC.pos
  have hmn := hC.card_le
  refine bridge_of_spectral (chiZ_singleton hC) (coeff_geom_nonneg m) ?_
  refine spectralWitness_of_pad (fun i hi => coeff_geom_pos (by omega)) ?_
  intro τ hτ L hL
  rw [Set.mem_singleton_iff] at hτ
  subst hτ
  obtain ⟨k, hk1, hk2⟩ := exists_pad_length (t := Fintype.card σ - m) hm hL
  refine ⟨List.replicate ℓ a, rfl, List.replicate (m * k) a,
    fun b hb => by rw [List.eq_of_mem_replicate hb]; simp, by simpa using hk1,
    by simp; omega, fun q => ?_⟩
  rw [← List.replicate_add, add_comm]
  change OneCluster.apow M a q (ℓ + m * k) = OneCluster.apow M a q ℓ
  rw [OneCluster.apow_add, hC.cyc_mul (hC.reach_mem q)]

/-- **Zhu's reset bound recovered** from `ClusterBridge`: `rt ≤ (m − 1)(n − 1) + m ℓ`. -/
theorem one_cluster_reset_bound (hC : OneCluster.IsOneCluster M a c m ℓ)
    (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (m - 1) * (Fintype.card σ - 1) + m * ℓ := by
  have := reset_bound_cluster (IsOneCluster.isGammaPerm hC) (IsOneCluster.isTailSet hC) (Set.singleton_nonempty _)
    (one_cluster_bridge hC) hM
  rwa [hC.card_cyc] at this

end OneClusterCase

end Cerny.Multiscale.RegularCluster
