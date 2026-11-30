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

public import Cerny.RegularClusters.Support.Layers
public import Cerny.RegularClusters.Support.BundleCH

@[expose] public section

/-!
# Regular clusters, part 5b: the group action on `R`, the Cayley spectrum, return cuts

Setting of `RegularCluster.Layers`. This file supplies the regular-cluster inputs of the bundled
identity (`Bundle.bundled_identity`).

* `Pt e g`: right translation by `g ∈ G` on the `C`-part of a row (identity off `C`). It is a
  right action (`Pt_mul`, `Pt_one`), and on rows supported on `C` every `Γ`-word `u` acts as
  `Pt` of the product of its letters (`vecMul_gword_eq_Pt`). So on `R` a free word is determined
  by its group element.
* `Aabs = Σ_g w(g) Pt_g` with `w(g) = #{a ∈ Γ : φ a = g}`; it agrees with `A = Σ_{a ∈ Γ} P_a`
  on rows supported on `C` (`Aabs_eq_Aop`).
* `charpoly_RC`: the characteristic polynomial of `A` on `R` is `χ_{Z,C}`. (On `Y_C` it is the
  Cayley charpoly `(X − |Γ|) χ_{Z,C}`, and `Y_C / R` is a line on which `A` acts by `|Γ|`.)
* `charpolyRev_cayley`: `rev χ(Cay_w) = (1 − |Γ| X) · rev_{m−1} χ_{Z,C}`, the input of
  `Bundle.KN_cast_gen`.
* `exists_proj`: a projection `π_k` with `π_k(L_{k−1}) = 0`, image in `R_k = R ∩ L_k`, and
  `y − π_k y ∈ L_{k−1}` on `L_{k−1} + R_k`.
* `returnCut`: for `y ∈ L_k`, a word `B` and a `Γ`-word `ρ` with `|ρ| = δ_{k + ctrl(B)}`,
  `y P_{B ρ} ∈ L_{k'−1} + R_{k'}` with `k' = k + ctrl(B)` (`freeBlock` plus the modular law).

The question is Steinberg's; the one-cluster case is Zhu's theorem (arXiv:2607.19675); the group
case follows Dubuc.
-/

set_option linter.unusedSectionVars false

namespace Cerny.Multiscale.RegularCluster

open Finset Matrix Polynomial Cerny.Core Cerny.Multiscale.CayleyWalk

/-! ### The right action of `G` on rows -/

section Translation

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {G : Type*} [Group G] {e : C ≃ G}
  {φ : α → G} {ℓ : ℕ}

variable (e) in
/-- Right translation by `g` on the `C`-part of a row: the mass at `c ∈ C` moves to `c · g`;
coordinates off `C` are kept. -/
def Pt (g : G) : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) where
  toFun v q := if hq : q ∈ C then v (e.symm (e ⟨q, hq⟩ * g⁻¹)) else v q
  map_add' v w := by
    funext q
    by_cases hq : q ∈ C <;> simp [hq]
  map_smul' c v := by
    funext q
    by_cases hq : q ∈ C <;> simp [hq]

theorem Pt_apply (g : G) (v : σ → ℚ) (q : σ) :
    Pt e g v q = if hq : q ∈ C then v (e.symm (e ⟨q, hq⟩ * g⁻¹)) else v q := rfl

theorem Pt_mul (g h : G) (v : σ → ℚ) : Pt e h (Pt e g v) = Pt e (g * h) v := by
  funext q
  by_cases hq : q ∈ C
  · rw [Pt_apply, dite_eq_left hq, Pt_apply, dite_eq_left (e.symm _).2, Pt_apply, dite_eq_left hq]
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply, _root_.mul_inv_rev, mul_assoc]
  · rw [Pt_apply, dite_eq_right hq, Pt_apply, dite_eq_right hq, Pt_apply, dite_eq_right hq]

theorem Pt_one (v : σ → ℚ) : Pt e 1 v = v := by
  funext q
  by_cases hq : q ∈ C
  · rw [Pt_apply, dite_eq_left hq]; simp
  · rw [Pt_apply, dite_eq_right hq]

theorem Pt_supp (g : G) {v : σ → ℚ} (hv : ∀ q, q ∉ C → v q = 0) :
    ∀ q, q ∉ C → Pt e g v q = 0 := by
  intro q hq
  rw [Pt_apply, dite_eq_right hq, hv q hq]

/-- On rows supported on `C`, a letter `a ∈ Γ` acts as `Pt (φ a)`. -/
theorem vecMul_letter_eq_Pt (hR : IsRegularCluster M Γ C G e φ ℓ) {a : α} (ha : a ∈ Γ)
    {v : σ → ℚ} (hv : ∀ q, q ∉ C → v q = 0) :
    v ᵥ* M.wordMatrix ℚ [a] = Pt e (φ a) v := by
  funext q
  rw [vecMul_wordMatrix_apply', Pt_apply]
  by_cases hq : q ∈ C
  · rw [dite_eq_left hq]
    set c : C := e.symm (e ⟨q, hq⟩ * (φ a)⁻¹)
    rw [Finset.sum_eq_single (c : σ)]
    · have hstep : M.step (c : σ) a = q := by
        have h1 := hR.transl a ha c c.2
        have h2 : e ⟨M.step (c : σ) a, hR.stable a ha c c.2⟩ = e ⟨q, hq⟩ := by
          rw [h1]
          simp only [c, Subtype.coe_eta, Equiv.apply_symm_apply, inv_mul_cancel_right]
        exact congrArg Subtype.val (e.injective h2)
      rw [ite_eq_left (by rw [DFA.evalFrom_singleton]; exact hstep)]
    · intro p _ hp
      split_ifs with hpq
      · rw [DFA.evalFrom_singleton] at hpq
        by_cases hpC : p ∈ C
        · exfalso
          apply hp
          have h1 := hR.transl a ha p hpC
          have h2 : e ⟨M.step p a, hR.stable a ha p hpC⟩ = e ⟨q, hq⟩ := by
            congr 1; exact Subtype.ext hpq
          rw [h2] at h1
          have h3 : e ⟨p, hpC⟩ = e ⟨q, hq⟩ * (φ a)⁻¹ := by rw [h1]; group
          have := congrArg Subtype.val ((e.symm_apply_eq).mpr h3.symm)
          exact this.symm
        · exact hv p hpC
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hq, hv q hq]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with h
    · by_cases hpC : p ∈ C
      · rw [DFA.evalFrom_singleton] at h
        exact absurd (h ▸ hR.stable a ha p hpC) hq
      · exact hv p hpC
    · rfl

/-- On rows supported on `C`, a `Γ`-word acts as `Pt` of the product of its letters. -/
theorem vecMul_gword_eq_Pt (hR : IsRegularCluster M Γ C G e φ ℓ) {u : List α}
    (hu : IsGWord Γ u) {v : σ → ℚ} (hv : ∀ q, q ∉ C → v q = 0) :
    v ᵥ* M.wordMatrix ℚ u = Pt e ((u.map φ).prod) v := by
  induction u generalizing v with
  | nil => rw [DFA.wordMatrix_nil, vecMul_one]; simp [Pt_one]
  | cons a u ih =>
    have ha := hu a (List.mem_cons_self ..)
    rw [show a :: u = [a] ++ u from rfl, DFA.wordMatrix_append, ← vecMul_vecMul,
      vecMul_letter_eq_Pt hR ha hv,
      ih (fun b hb => hu b (List.mem_cons_of_mem _ hb)) (Pt_supp _ hv), Pt_mul]
    simp

variable [Fintype G] [DecidableEq G]

variable (Γ e φ) in
/-- `A = Σ_g w(g) Pt_g` with `w(g) = #{a ∈ Γ : φ a = g}`. -/
noncomputable def Aabs : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) :=
  ∑ g, ((GroupDubuc.wts Γ φ g : ℕ) : ℚ) • Pt e g

/-- On rows supported on `C`, `Aabs` is `A = Σ_{a ∈ Γ} P_a`. -/
theorem Aabs_eq_Aop (hR : IsRegularCluster M Γ C G e φ ℓ) {v : σ → ℚ}
    (hv : ∀ q, q ∉ C → v q = 0) : Aabs Γ e φ v = Aop M Γ v := by
  rw [Aabs, LinearMap.sum_apply, Aop_apply]
  simp only [LinearMap.smul_apply]
  have h1 : ∀ a ∈ Γ, OneCluster.Tb M a v = Pt e (φ a) v := fun a ha => by
    rw [OneCluster.Tb, vecMulLinear_apply, vecMul_letter_eq_Pt hR ha hv]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise Γ φ (fun a => Pt e (φ a) v)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.1 ha).2]), Finset.sum_const,
    GroupDubuc.wts, Nat.cast_smul_eq_nsmul]

end Translation

/-! ### The spectrum of `A` on `R` -/

section SpectrumR

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {G : Type*} [Group G] {e : C ≃ G}
  {φ : α → G} {ℓ : ℕ}

theorem RC_le_YC : RC C ≤ YC C := by
  intro v hv
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun q _ => ?_
  by_cases hq : q ∈ C
  · have : Pi.single q (v q) = v q • (Pi.single q (1 : ℚ) : σ → ℚ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩)
  · rw [hv.1 q hq, Pi.single_zero]
    exact zero_mem _

theorem RC_stable_A (h : IsGammaPerm M Γ C) : RC C ≤ (RC C).comap (Aop M Γ) := fun v hv => by
  rw [Submodule.mem_comap, Aop_apply]
  exact Submodule.sum_mem _ fun a ha => RC_Tb h ha hv

theorem sum_Aop (v : σ → ℚ) : ∑ q, Aop M Γ v q = (Γ.card : ℚ) * ∑ q, v q := by
  rw [Aop_apply]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  have : ∀ a ∈ Γ, ∑ q, OneCluster.Tb M a v q = ∑ q, v q := fun a _ => by
    rw [OneCluster.Tb, vecMulLinear_apply, DFA.sum_vecMul_wordMatrix]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

theorem finrank_RC_eq (hC : C.Nonempty) : Module.finrank ℚ (RC C) = C.card - 1 := by
  obtain ⟨c0, hc0⟩ := hC
  have hle := finrank_RC_ge (C := C)
  have hlt : RC C < YC C := by
    refine lt_of_le_of_ne RC_le_YC fun heq => ?_
    have hv : (Pi.single c0 (1 : ℚ) : σ → ℚ) ∈ YC C := Submodule.subset_span ⟨⟨c0, hc0⟩, rfl⟩
    rw [← heq] at hv
    have := hv.2
    simp at this
  have := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_YC] at this
  omega

variable [Fintype G] [DecidableEq G]

/-- **The spectrum of `A` on `R`.** The characteristic polynomial of `A` on the zero-sum rows
supported on `C` is `χ_{Z,C}`. -/
theorem charpoly_RC (hR : IsRegularCluster M Γ C G e φ ℓ) :
    ((Aop M Γ).restrict (RC_stable_A hR.isGammaPerm)).charpoly = chiZC Γ φ := by
  have h := hR.isGammaPerm
  have hYC := YC_stable h
  have hCne : C.Nonempty := ⟨_, (e.symm 1).2⟩
  obtain ⟨c, hc1, hc2⟩ := GroupDubuc.exists_factor (Aop M Γ) RC_le_YC (RC_stable_A h) hYC
  have h1 : ((Aop M Γ).restrict hYC).charpoly = (X - Polynomial.C (Γ.card : ℚ)) * chiZC Γ φ := by
    rw [← charpoly_cay]; exact charpoly_res_YC hR
  set p := ((Aop M Γ).restrict (RC_stable_A h)).charpoly with hp_def
  have hpm : p.Monic := LinearMap.charpoly_monic _
  have hYm := LinearMap.charpoly_monic ((Aop M Γ).restrict hYC)
  rw [hc1] at hYm
  have hcm : c.Monic := hpm.of_mul_monic_left hYm
  have hdegY : ((Aop M Γ).restrict hYC).charpoly.natDegree = C.card := by
    rw [LinearMap.charpoly_natDegree, finrank_YC]
  rw [hc1, hpm.natDegree_mul hcm, hp_def, LinearMap.charpoly_natDegree, finrank_RC_eq hCne]
    at hdegY
  have hcpos := hCne.card_pos
  have hcdeg : c.natDegree = 1 := by omega
  have hc := hcm.eq_X_add_C hcdeg
  have hv : (Pi.single ((e.symm 1 : C) : σ) (1 : ℚ) : σ → ℚ) ∈ YC C :=
    Submodule.subset_span ⟨e.symm 1, rfl⟩
  have h2 := (hc2 _ hv).2
  rw [hc] at h2
  simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_Aop] at h2
  simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true] at h2
  have ht : c.coeff 0 = -(Γ.card : ℚ) := by linarith
  rw [hc, ht, h1, show (X + Polynomial.C (-(Γ.card : ℚ))) = X - Polynomial.C (Γ.card : ℚ) by
    rw [map_neg, sub_eq_add_neg], mul_comm p] at hc1
  exact (mul_left_cancel₀ (X_sub_C_ne_zero _) hc1).symm

theorem RC_stable_Aabs (hR : IsRegularCluster M Γ C G e φ ℓ) :
    RC C ≤ (RC C).comap (Aabs Γ e φ) := fun v hv => by
  rw [Submodule.mem_comap, Aabs_eq_Aop hR hv.1]
  exact RC_stable_A hR.isGammaPerm hv

theorem charpoly_RC_abs (hR : IsRegularCluster M Γ C G e φ ℓ) :
    ((Aabs Γ e φ).restrict (RC_stable_Aabs hR)).charpoly = chiZC Γ φ := by
  rw [← charpoly_RC hR]
  congr 1
  ext v
  simp [LinearMap.restrict_apply, Aabs_eq_Aop hR v.2.1]

theorem natDegree_chiZC : (chiZC Γ φ).natDegree = Fintype.card G - 1 := by
  rw [chiZC, Matrix.charpoly_natDegree_eq_dim, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

theorem cayleyMat_map_wts :
    (cayleyMat (GroupDubuc.wts Γ φ)).map (Int.castRingHom ℚ) = cay Γ φ := by
  ext x y
  simp only [Matrix.map_apply, cayleyMat, cay, Matrix.of_apply, GroupDubuc.wts, eq_intCast,
    Int.cast_natCast]
  rw [Finset.sum_boole]
  congr 2
  ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ha, h⟩; exact ⟨ha, by rw [h]; group⟩
  · rintro ⟨ha, h⟩; exact ⟨ha, by rw [← h]; group⟩

/-- `rev χ(Cay_w) = (1 − |Γ| X) · rev_{m−1} χ_{Z,C}`. -/
theorem charpolyRev_cayley :
    (Matrix.charpolyRev (cayleyMat (GroupDubuc.wts Γ φ))).map (Int.castRingHom ℚ) =
      (1 - Polynomial.C ((∑ a, (GroupDubuc.wts Γ φ a : ℤ) : ℤ) : ℚ) * X) *
        reflect (Fintype.card G - 1) (chiZC Γ φ) := by
  rw [← Matrix.reverse_charpoly, Polynomial.reverse, Matrix.charpoly_natDegree_eq_dim,
    ← reflect_map, ← Matrix.charpoly_map, cayleyMat_map_wts, charpoly_cay, GroupDubuc.sum_wts]
  have hn : Fintype.card G = 1 + (Fintype.card G - 1) := by
    have := Fintype.card_pos (α := G); omega
  rw [show reflect (Fintype.card G) ((X - Polynomial.C (Γ.card : ℚ)) * chiZC Γ φ) =
    reflect (1 + (Fintype.card G - 1)) ((X - Polynomial.C (Γ.card : ℚ)) * chiZC Γ φ) from
    congrArg (fun N => reflect N _) hn,
    reflect_mul _ _ (natDegree_X_sub_C _).le natDegree_chiZC.le]
  congr 1
  ext i
  rw [coeff_reflect]
  rcases i with _ | _ | i
  · rw [revAt_le (by norm_num)]; simp
  · rw [revAt_le le_rfl]; simp [coeff_one]
  · rw [revAt_eq_self_of_lt (by omega)]
    simp [coeff_X, coeff_one]

end SpectrumR

/-! ### Projections and return cuts -/

section Proj

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A projection onto `R'` along `L`: `π(L) = 0`, `π` lands in `R'`, and `y − π y ∈ L` for
`y ∈ L + R'`. -/
theorem exists_proj (L R' : Submodule K V) : ∃ π : V →ₗ[K] V, (∀ y, π y ∈ R') ∧
    (∀ y ∈ L, π y = 0) ∧ ∀ y ∈ L ⊔ R', y - π y ∈ L := by
  set f : R' →ₗ[K] V ⧸ L := L.mkQ ∘ₗ R'.subtype
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict f)
  obtain ⟨h, hh⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  refine ⟨R'.subtype ∘ₗ g ∘ₗ h ∘ₗ L.mkQ, fun y => (g (h (L.mkQ y))).2, fun y hy => ?_,
    fun y hy => ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero L).2 hy]
  · obtain ⟨l, hl, r, hr, rfl⟩ := Submodule.mem_sup.1 hy
    have hmem : L.mkQ (l + r) ∈ LinearMap.range f :=
      ⟨⟨r, hr⟩, by simp [f, (Submodule.Quotient.mk_eq_zero L).2 hl]⟩
    have e1 : h (L.mkQ (l + r)) = ⟨_, hmem⟩ := by
      have := congrArg (fun F => F ⟨_, hmem⟩) hh
      simpa using this
    have e2 : f (g ⟨_, hmem⟩) = L.mkQ (l + r) := by
      have := congrArg (fun F => (F ⟨_, hmem⟩ : LinearMap.range f).1) hg
      simpa using this
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, e1]
    exact (Submodule.Quotient.eq L).1 (by simpa [f] using e2.symm)

end Proj

section ReturnCut

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ}

/-- **Return cut.** For `y ∈ L_k`, a word `B` and a `Γ`-word `ρ` with `|ρ| = δ_{k'}`,
`k' = k + ctrl(B)`: `y P_{B ρ} ∈ L_{k'−1} + R_{k'}`. -/
theorem returnCut (h : IsGammaPerm M Γ C) {ℓ : ℕ}
    (htail : ∀ u : List α, (∀ a ∈ u, a ∈ Γ) → u.length = ℓ → ∀ q, M.evalFrom q u ∈ C)
    {k : ℕ} {y : σ → ℚ} (hy : y ∈ Lg M Γ C k) (B : List α) {ρ : List α} (hρ : IsGWord Γ ρ)
    (hlen : ρ.length = transientDim M Γ C (k + ctrlD Γ B)) :
    y ᵥ* M.wordMatrix ℚ (B ++ ρ) ∈
      OneCluster.Lm (Lg M Γ C) (k + ctrlD Γ B) ⊔ (RC C ⊓ Lg M Γ C (k + ctrlD Γ B)) := by
  have h1 : y ᵥ* M.wordMatrix ℚ B ∈ Lg M Γ C (k + ctrlD Γ B) := Lg_word hy B
  have h2 := freeBlock.of_length_ge_transientDimension h htail (k + ctrlD Γ B) h1 hρ hlen.ge
  have h3 : (y ᵥ* M.wordMatrix ℚ B) ᵥ* M.wordMatrix ℚ ρ ∈ Lg M Γ C (k + ctrlD Γ B) := by
    have := Lg_word h1 ρ
    rwa [ctrlD_of_forall_mem hρ, add_zero] at this
  rw [DFA.wordMatrix_append, ← vecMul_vecMul,
    ← sup_inf_assoc_of_le (RC C) (OneCluster.Lm_le (fun j => Lg_mono (M := M) (Γ := Γ) (C := C) j)
      _)]
  exact ⟨h2, h3⟩

end ReturnCut

end Cerny.Multiscale.RegularCluster
