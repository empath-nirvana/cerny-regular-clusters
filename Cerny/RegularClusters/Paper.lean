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

public import Cerny.RegularClusters.Support.BundleAlg
public import Cerny.RegularClusters.Support.CayleyWalkHigher
public import Cerny.RegularClusters.Algebra
public import Cerny.RegularClusters.Flag
public import Cerny.RegularClusters.Paths
public import Cerny.RegularClusters.Cayley
public import Cerny.RegularClusters.Positivity

@[expose] public section

/-!
# Regular clusters and the Černý bound

Formalization of the paper *Regular clusters and the Černý bound: a proof by returns, free slots
and adjugates*, by John Thompson: the author's theorem, with the simplified proof of B. Steinberg's
rewrite of the author's first paper.

Every numbered statement of the paper is a declaration below, in paper order, and its docstring
gives the paper's number. The two main theorems, `theorem_1_1` and `theorem_1_2`, are proved from
these declarations by the paper's argument. Statements proved by a lemma of `Support/` say so in
their docstrings. The companion files `Algebra`, `Flag`, `Paths`, `Cayley` and `Positivity` hold
Lemma 6.2, (2.4) and the §2 positivity in general form.

Notation (paper → Lean):
* `n = Fintype.card σ`, `m = C.card`; `G ≅ C` via `e`; `s` is the tail length (`IsRegularCluster`
  calls it `ℓ`); tails are `tailSet Γ s`; `ctrl = ctrlD Γ`;
* `P_w = M.wordMatrix ℚ w` acting on rows (`ᵥ*`), `c = indC C`, `u_v = uRow M C v`,
  `x_τ = zS M τ S`, `ν_τ(v) = nu M C τ S v`;
* `V` = the zero-sum rows supported on `C` (`RC C`), `Z = DFA.zeroSum ℚ σ`;
* `L_j = Lv M Γ u j`, `L_{j−1} = OneCluster.Lm (Lv M Γ u) j`, `W_j = Wq M Γ C u j`,
  `δ_j = delta M Γ C u j`;
* `T_g = Pt e g`, `R_g = CayleyWalk.R w g`, `K_{q,N} = CayleyWalk.KN w q N` with `w = wts Γ φ`,
  `p(t) = pPoly Γ φ`, `ℓ(g) = ellG Γ φ g`;
* `E_i = Equo M Γ C u (k i)`, `T_g^{(i)} = Tq`, `A_i = Aq`.
-/

namespace Cerny.RegularClusters

open Finset Matrix Polynomial Cerny.Core Cerny.Multiscale
open Cerny.Multiscale.RegularCluster Cerny.Multiscale.CayleyWalk

/-! ## Abstract resolvent chains (shared with the Lemma 6.2 file) -/

section Chains

variable {K : Type*} [Field K] {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

/-- Coefficient `N` of `α R_0 D_1 R_1 ⋯ D_i R_i` with `R_j = (I − t A_j)⁻¹`, a vector of `E i`. -/
noncomputable def chainCoeff (A : ∀ i, Module.End K (E i)) (Dm : ∀ i, E i →ₗ[K] E (i + 1))
    (al : E 0) : ∀ i, ℕ → E i
  | 0, N => (A 0 ^ N) al
  | i + 1, N =>
    ∑ h ∈ Finset.range (N + 1), (A (i + 1) ^ h) (Dm i (chainCoeff A Dm al i (N - h)))

/-- The scalar series `α (I − tA_0)⁻¹ D_1 (I − tA_1)⁻¹ ⋯ D_q (I − tA_q)⁻¹ λ`. -/
noncomputable def resolventChain (A : ∀ i, Module.End K (E i)) (Dm : ∀ i, E i →ₗ[K] E (i + 1))
    (al : E 0) (q : ℕ) (lam : Module.Dual K (E q)) : PowerSeries K :=
  PowerSeries.mk fun N => lam (chainCoeff A Dm al q N)

/-- The composite `α T_0 D_1 T_1 ⋯ D_i T_i`, a vector of `E i`. -/
noncomputable def chainVec (T : ∀ i, Module.End K (E i)) (Dm : ∀ i, E i →ₗ[K] E (i + 1))
    (al : E 0) : ∀ i, E i
  | 0 => T 0 al
  | i + 1 => T (i + 1) (Dm i (chainVec T Dm al i))

end Chains

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {G : Type*} [Group G] [Fintype G]
  [DecidableEq G] {e : C ≃ G} {φ : α → G} {s : ℕ}

/-! ## §2. Positivity of Cayley-walk coefficients -/

section CayleyWalk

variable (Γ φ) in
/-- `p(t) = det(I − tA|_V)`: `χ_{Z,C}` reflected at degree `m − 1`. -/
noncomputable def pPoly : ℚ[X] := reflect (Fintype.card G - 1) (chiZC Γ φ)

variable (Γ φ) in
/-- `ℓ(g)`: the least length of a free word `u` with `φ(u) = g`. -/
noncomputable def ellG (g : G) : ℕ :=
  sInf {h | ∃ u : List α, IsGWord Γ u ∧ u.length = h ∧ (u.map φ).prod = g}

/-- `R_g(t)` over `ℚ`. -/
noncomputable def Rq (w : G → ℕ) (g : G) : PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ) (R w g)

/-- **(2.1)** `det(I − tA) = (1 − dt) p(t)`, with `A` the Cayley matrix and `d = |Γ|`.

Proved by `charpolyRev_cayley` (`Support/BundleAlg.lean`) with `GroupDubuc.sum_wts`. -/
theorem two_one :
    (Matrix.charpolyRev (cayleyMat (GroupDubuc.wts Γ φ))).map (Int.castRingHom ℚ) =
      (1 - Polynomial.C (Γ.card : ℚ) * X) * pPoly Γ φ := by
  rw [charpolyRev_cayley, pPoly, GroupDubuc.sum_wts]
  simp

variable (Γ φ) in
/-- `H_U(g_1, …, g_k; N) = [t^N] D_U(t)/(1 − dt) ∏ R_{g_i}(t)`, `D_U(t) = det(I − tA_U)`. -/
noncomputable def HU (U : Finset G) (gs : List G) (N : ℕ) : ℤ :=
  PowerSeries.coeff N (Pser (GroupDubuc.wts Γ φ) U * geomSer (Γ.card : ℤ) *
    (gs.map (R (GroupDubuc.wts Γ φ))).prod)

omit [DecidableEq α] [Group G] [Fintype G] in
lemma sec2_support_eq :
    {a : G | 0 < GroupDubuc.wts Γ φ a} = φ '' (Γ : Set α) := by
  ext g
  simp only [Set.mem_ofPred_eq, GroupDubuc.wts, Finset.card_pos, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨a, ha⟩
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, ha.2⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩

omit [DecidableEq G] in
lemma sec2_ellG_spec (hgen : Subgroup.closure (φ '' (Γ : Set α)) = ⊤) (g : G) :
    ∃ u : List α, IsGWord Γ u ∧ u.length = ellG Γ φ g ∧ (u.map φ).prod = g := by
  obtain ⟨ρ, hρ, -, hprod⟩ := exists_short_gword hgen g
  have hne : ({h | ∃ u : List α, IsGWord Γ u ∧ u.length = h ∧ (u.map φ).prod = g} :
      Set ℕ).Nonempty := ⟨_, ρ, hρ, rfl, hprod⟩
  exact Nat.sInf_mem hne

omit [DecidableEq α] [Fintype G] [DecidableEq G] in
lemma sec2_ellG_le {u : List α} (hu : IsGWord Γ u) : ellG Γ φ (u.map φ).prod ≤ u.length :=
  Nat.sInf_le ⟨u, hu, rfl, rfl⟩

omit [DecidableEq α] [Group G] [Fintype G] in
lemma sec2_lift {l : List G} (hl : ∀ a ∈ l, 0 < GroupDubuc.wts Γ φ a) :
    ∃ u : List α, IsGWord Γ u ∧ u.map φ = l := by
  induction l with
  | nil => exact ⟨[], fun _ h => by simp at h, rfl⟩
  | cons g l ih =>
    obtain ⟨u, hu, rfl⟩ := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    have hg : g ∈ φ '' (Γ : Set α) := by
      rw [← sec2_support_eq]; exact hl g List.mem_cons_self
    obtain ⟨a, ha, rfl⟩ := hg
    refine ⟨a :: u, fun b hb => ?_, rfl⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha
    · exact hu b hb

/-- **§2, the claim.** If `N ≥ |U| − k` then `H_U(g_1..g_k; N) ≥ 0`, and for `k ≥ 1`,
`H_U > 0` iff `Σ ℓ(g_i) ≤ N`. Proved in the paper by induction on `|U|` from (2.4) and (2.5).
The exit-walk boundary case `H_U(;N) = d^{N−|U|} det(dI − A_U) > 0` is part of the induction.

Proved by vertex-deletion induction on `Ψ` (`Ψ_nonneg`, `pos_aux_ge`,
CayleyWalkPositivity), the same induction on `|U|` in walk form; it does not route through
`two_four` and `two_five`. -/
theorem HU_claim (hgen : Subgroup.closure (φ '' (Γ : Set α)) = ⊤) (hΓ : Γ.Nonempty)
    (U : Finset G) (gs : List G) (N : ℕ) (hN : U.card ≤ N + gs.length) :
    0 ≤ HU Γ φ U gs N ∧
      (gs ≠ [] → (0 < HU Γ φ U gs N ↔ (gs.map (ellG Γ φ)).sum ≤ N)) := by
  classical
  set w := GroupDubuc.wts Γ φ
  have hS : Subgroup.closure {a : G | 0 < w a} = ⊤ := by rw [sec2_support_eq]; exact hgen
  obtain ⟨a₀, ha₀⟩ := hΓ
  have hb : 0 < w (φ a₀) := Finset.card_pos.2 ⟨a₀, Finset.mem_filter.2 ⟨ha₀, rfl⟩⟩
  have hsum : HU Γ φ U gs N = ∑ h, Ψ w U (gs ++ [h]) N := by
    rw [HU, show (Γ.card : ℤ) = ∑ a, (w a : ℤ) from GroupDubuc.sum_wts.symm, ← sum_R]
    simp only [Ψ]
    rw [← map_sum]
    congr 1
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  have hnn : ∀ h, 0 ≤ Ψ w U (gs ++ [h]) N := fun h => Ψ_nonneg w (by simp; omega)
  refine ⟨hsum ▸ Finset.sum_nonneg fun h _ => hnn h, fun hgs => ⟨fun hpos => ?_, fun hle => ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    have hdvd : ∀ l : List G, (PowerSeries.X : PowerSeries ℤ) ^ (l.map (ellG Γ φ)).sum ∣
        (l.map (R w)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons g l ih =>
        simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
        refine mul_dvd_mul (PowerSeries.X_pow_dvd_iff.2 fun j hj => ?_) ih
        by_contra hne
        obtain ⟨l', hl', hprod, hlen⟩ := word_of_coeff_ne_zero w j g hne
        obtain ⟨u, hu, hul⟩ := sec2_lift hl'
        have h1 := sec2_ellG_le (φ := φ) hu
        have hlu := congrArg List.length hul
        rw [List.length_map] at hlu
        rw [hul, hprod] at h1
        omega
    obtain ⟨Q, hQ⟩ := hdvd gs
    have h0 : HU Γ φ U gs N = 0 := by
      rw [HU, hQ, mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
    omega
  · have hshort : ∀ g : G, ∃ l' : List G, (pos 1 l').Nodup ∧ (∀ a ∈ l', 0 < w a) ∧
        l'.prod = g ∧ l'.length ≤ ellG Γ φ g := by
      intro g
      obtain ⟨u, hu, hlen, hprod⟩ := sec2_ellG_spec hgen g
      obtain ⟨l', hnd, hp, hl, hmem⟩ := exists_simple (u.map φ) 1
      refine ⟨l', hnd, fun a ha => ?_, hp.trans hprod, by simpa [hlen] using hl⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (hmem a ha)
      have hb' : φ b ∈ {a : G | 0 < w a} := by rw [sec2_support_eq]; exact ⟨b, hu b hb, rfl⟩
      exact hb'
    choose L hLnd hLpos hLprod hLlen using hshort
    obtain ⟨h, hpos⟩ := pos_aux_ge w (exists_exit w hS) hb U.card U rfl (gs.map L) N
      (by intro l hl; obtain ⟨g, -, rfl⟩ := List.mem_map.1 hl; exact ⟨hLnd g, hLpos g⟩)
      (by simp; omega)
      (le_trans (by rw [List.map_map]; exact List.sum_le_sum fun g _ => hLlen g) hle)
      (Or.inl (by simpa using hgs))
    have e : (gs.map L).map List.prod = gs := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id gs]
      exact List.map_congr_left fun g _ => hLprod g
    rw [e] at hpos
    rw [hsum]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun h' _ => hnn h') (Finset.mem_univ h))

omit [DecidableEq α] in
/-- **(2.4)** A cofactor counts simple paths:
`D_U(t) (I − tA_U)⁻¹_{py} = Σ_{π ∈ P_U(p,y)} t^{|π|} D_{U ∖ V(π)}(t)`, the sum over simple
paths `π = (p = x_0, …, x_h = y)` in `U`, weighted by the product of the entries of `A`.
Here `π` is a vertex list `[p, …, y]` with no repeated vertex and all vertices in `U`
(`paths U p y`, characterised by `mem_paths`), `|π| = h` and `wt A π` is the product of the
entries of `A` along `π`.

Proved from `Pser_mul_walkSer_eq_sum_paths` (`Positivity.lean`, via
`adjugate_eq_sum_paths` in `Paths.lean`). -/
theorem two_four (U : Finset G) {p : G} (hp : p ∈ U) (y : G) :
    Pser (GroupDubuc.wts Γ φ) U * walkSer (mask U (cayleyMat (GroupDubuc.wts Γ φ))) p y =
      ∑ π ∈ paths U p y,
        PowerSeries.X ^ (π.length - 1) *
          PowerSeries.C (wt (cayleyMat (GroupDubuc.wts Γ φ)) π) *
          Pser (GroupDubuc.wts Γ φ) (U \ π.toFinset) := by
  classical
  rw [Pser_mul_walkSer_eq_sum_paths _ U hp y]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [term, Pser_eq_Dt, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_C]

omit [DecidableEq α] in
/-- **(2.5)** First exit: for `p ∈ U`,
`D_U R_{p⁻¹y} = Σ_{π ∈ P_U(p,y)} t^{|π|} D_{U∖V(π)} + Σ_{z ∈ U, a ∈ Γ, v = zφ(a) ∉ U}
Σ_{π ∈ P_U(p,z)} t^{|π|+1} D_{U∖V(π)} R_{v⁻¹y}` (the first sum only when `y ∈ U`). Stated in
the equivalent resolvent form: `R_{p⁻¹y} = W_U(p,y) + Σ_{z ∈ U} Σ_{v ∉ U} W_U(p,z) t A_{zv}
R_{v⁻¹y}`, `W_U = (I − tA_U)⁻¹`, which with (2.4) gives the displayed identity.

Proved from `walkSer_split` (`Support/CayleyWalkPositivity.lean`). -/
theorem two_five (U : Finset G) {p : G} (hp : p ∈ U) (y : G) :
    R (GroupDubuc.wts Γ φ) (p⁻¹ * y) =
      (if y ∈ U then walkSer (mask U (cayleyMat (GroupDubuc.wts Γ φ))) p y else 0) +
      ∑ z ∈ U, ∑ v ∈ Finset.univ.filter (· ∉ U),
        walkSer (mask U (cayleyMat (GroupDubuc.wts Γ φ))) p z * PowerSeries.X *
          PowerSeries.C (cayleyMat (GroupDubuc.wts Γ φ) z v) *
          R (GroupDubuc.wts Γ φ) (v⁻¹ * y) := by
  classical
  set w := GroupDubuc.wts Γ φ
  rw [← walkSer_cayleyMat, walkSer_split w U hp y]
  congr 1
  · split_ifs with hy
    · rfl
    · exact walkSer_mask_of_notMem hy (fun h => hy (h ▸ hp))
  · rw [Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun z => ¬ z ∈ U) (fun z hz => by
      rw [Finset.mem_filter] at hz
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun u _ => by simp [hz.2]), add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun u => u ∈ U) (fun u hu => by
      rw [Finset.mem_filter] at hu
      simp [hz, hu.2]), zero_add]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_filter] at hu
    rw [ite_eq_left ⟨hz, hu.2⟩, walkSer_cayleyMat]
    ring

/-- **Lemma 2.1, (2.2) and (2.3).** For `q, N ≥ 0` and `g_0, …, g_q ∈ G`,
`K_{q,N}(g) = [t^N] p(t) ∏ R_{g_i}(t)` (2.2). If `N ≥ m − 1 − q`, then `K_{q,N}(g) ≥ 0` and
`K_{q,N}(g) > 0 ⇔ Σ ℓ(g_i) ≤ N` (2.3).

(2.2) comes from (2.1); (2.3) from `HU_claim` with `U = G` and `k = q + 1`, as in the paper. -/
theorem lemma_2_1 (hgen : Subgroup.closure (φ '' (Γ : Set α)) = ⊤) (hΓ : Γ.Nonempty)
    (q N : ℕ) (g : Fin (q + 1) → G) :
    ((KN (GroupDubuc.wts Γ φ) q N g : ℚ) =
        PowerSeries.coeff N ((pPoly Γ φ : PowerSeries ℚ) * ∏ i, Rq (GroupDubuc.wts Γ φ) (g i))) ∧
      (Fintype.card G ≤ N + q + 1 →
        0 ≤ KN (GroupDubuc.wts Γ φ) q N g ∧
          (0 < KN (GroupDubuc.wts Γ φ) q N g ↔ ∑ i, ellG Γ φ (g i) ≤ N)) := by
  classical
  set w := GroupDubuc.wts Γ φ
  set Pm : PowerSeries ℤ →+* PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ)
  have hmapcoe : ∀ q : ℤ[X], Pm (q : PowerSeries ℤ) =
      ((q.map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) := by
    intro q
    ext j
    simp [Pm, PowerSeries.coeff_map, Polynomial.coeff_coe]
  set d : ℤ := ∑ a, (w a : ℤ)
  have hd : (d : ℚ) = (Γ.card : ℚ) := by
    simp only [d, w]; rw [GroupDubuc.sum_wts]; simp
  have hgeom :
      ((1 - Polynomial.C (Γ.card : ℚ) * X : ℚ[X]) : PowerSeries ℚ) * Pm (geomSer d) = 1 := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, sub_mul, one_mul, mul_assoc]
    ext j
    rcases j with _ | j
    · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_map,
        geomSer, PowerSeries.coeff_mk]
      simp
    · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp [Pm, geomSer, PowerSeries.coeff_map, pow_succ, ← hd]
      ring
  refine ⟨?_, fun hN => ?_⟩
  · rw [show (KN w q N g : ℚ) = PowerSeries.coeff N (Pm
        (((Matrix.charpolyRev (cayleyMat w) : ℤ[X]) : PowerSeries ℤ) * geomSer d *
          ∏ i, R w (g i))) by rw [PowerSeries.coeff_map]; rfl]
    rw [map_mul Pm, map_mul Pm, hmapcoe, two_one, Polynomial.coe_mul,
      mul_comm (((1 - Polynomial.C (Γ.card : ℚ) * X : ℚ[X]) : PowerSeries ℚ)), mul_assoc
      ((pPoly Γ φ : ℚ[X]) : PowerSeries ℚ), hgeom, mul_one, map_prod Pm]
    rfl
  · -- (2.3) from the H_U claim with U = G and k = q + 1 (the paper's argument)
    have hKH : KN w q N g = HU Γ φ Finset.univ (List.ofFn g) N := by
      have hs : (∑ a, (w a : ℤ)) = Γ.card := GroupDubuc.sum_wts
      simp only [KN, HU, Pser_univ, List.map_ofFn, List.prod_ofFn, hs]
      rfl
    obtain ⟨hH1, hH2⟩ := HU_claim hgen hΓ Finset.univ (List.ofFn g) N
      (by rw [Finset.card_univ, List.length_ofFn]; omega)
    rw [hKH, hH2 (by simp)]
    refine ⟨hH1, ?_⟩
    rw [List.map_ofFn, List.sum_ofFn]
    rfl

omit [DecidableEq α] [DecidableEq G] in
/-- `ℓ(g)` is attained: a free word of length `ℓ(g)` represents `g`. -/
theorem exists_shortest (hgen : Subgroup.closure (φ '' (Γ : Set α)) = ⊤) (g : G) :
    ∃ u : List α, IsGWord Γ u ∧ u.length = ellG Γ φ g ∧ (u.map φ).prod = g := by
  classical
  have hmem : g ∈ Submonoid.closure (φ '' (Γ : Set α)) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, hgen]
    exact Subgroup.mem_top g
  obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hmem
  have key : ∀ l : List G, (∀ x ∈ l, x ∈ φ '' (Γ : Set α)) →
      ∃ u : List α, IsGWord Γ u ∧ (u.map φ).prod = l.prod := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], fun a ha => by simp at ha, by simp⟩
    | cons x l ih =>
      intro h
      obtain ⟨a, ha, hax⟩ := h x List.mem_cons_self
      obtain ⟨u, hu, hu'⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      refine ⟨a :: u, fun b hb => ?_, by simp [hax, hu']⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hu b hb
  obtain ⟨u₀, hu₀, hu₀'⟩ := key l hl
  have hne : {h | ∃ u : List α, IsGWord Γ u ∧ u.length = h ∧ (u.map φ).prod = g}.Nonempty :=
    ⟨u₀.length, u₀, hu₀, rfl, hu₀'.trans hprod⟩
  obtain ⟨u, hu, hlen, hu'⟩ := Nat.sInf_mem hne
  exact ⟨u, hu, hlen, hu'⟩

omit [DecidableEq α] [Fintype G] [DecidableEq G] in
/-- `ℓ(g) ≤ |u|` for every free word `u` representing `g`. -/
theorem ellG_le {u : List α} (hu : IsGWord Γ u) : ellG Γ φ (u.map φ).prod ≤ u.length := by
  exact Nat.sInf_le ⟨u, hu, rfl, rfl⟩

end CayleyWalk

/-! ## §3. A minimal witness -/

section Witness

/-- `u_v = c P_v − c`. -/
def uRow (M : DFA α σ) (C : Finset σ) (v : List α) : σ → ℚ :=
  indC C ᵥ* M.wordMatrix ℚ v - indC C

/-- The pairing `u_f P_w x_τ`. -/
def pair (M : DFA α σ) (C : Finset σ) (S : Finset σ) (f : α) (w τ : List α) : ℚ :=
  (uRow M C [f] ᵥ* M.wordMatrix ℚ w) ⬝ᵥ zS M τ S

variable (M Γ C s) in
/-- **(3.1)** `ν_τ(v) ≤ |S|` for every word `v` with `|v| ≤ n` and every tail `τ`. -/
def NoExt (S : Finset σ) : Prop :=
  ∀ τ ∈ tailSet Γ s, ∀ v : List α, v.length ≤ Fintype.card σ → nu M C τ S v ≤ S.card

variable (M Γ C s) in
/-- A triple `(f, w, τ)` with `u_f P_w x_τ ≠ 0` and `(ctrl(w), |w|)` lexicographically least. -/
structure MinWitness (S : Finset σ) where
  f : α
  w : List α
  τ : List α
  hτ : τ ∈ tailSet Γ s
  ne : pair M C S f w τ ≠ 0
  min : ∀ f' w' τ', τ' ∈ tailSet Γ s → pair M C S f' w' τ' ≠ 0 →
    ctrlD Γ w < ctrlD Γ w' ∨ (ctrlD Γ w = ctrlD Γ w' ∧ w.length ≤ w'.length)

theorem uRow_free (hΓC : IsGammaPerm M Γ C) {a : α} (ha : a ∈ Γ) : uRow M C [a] = 0 := by
  have hx : IsGWord Γ [a] := fun b hb => by simp at hb; exact hb ▸ ha
  funext y
  have key : (indC C ᵥ* M.wordMatrix ℚ [a]) y =
      ((C.filter fun x => M.evalFrom x [a] = y).card : ℚ) := by
    simp only [vecMul, dotProduct, DFA.wordMatrix_apply, indC, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.sum_boole, Finset.filter_filter]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [uRow, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, key, indC]
  split_ifs with hy
  · obtain ⟨q, hq, he⟩ := hΓC.evalFrom_surj hx y hy
    rw [Finset.card_eq_one.mpr ⟨q, ?_⟩, Nat.cast_one]
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxC, hxe⟩
      exact hΓC.evalFrom_inj hx x hxC q hq (hxe.trans he.symm)
    · rintro rfl
      exact ⟨hq, he⟩
  · rw [Finset.card_eq_zero.mpr, Nat.cast_zero]
    refine Finset.filter_eq_empty_iff.mpr fun x hxC hxe => hy ?_
    exact hxe ▸ hΓC.evalFrom_mem hx x hxC

omit [Fintype G] [DecidableEq G] in
/-- **(3.2)** `u_v x_τ = ν_τ(v) − |S|`. -/
theorem three_two (hR : IsRegularCluster M Γ C G e φ s) {S : Finset σ} (hS : S ⊆ C)
    {τ : List α} (hτ : τ ∈ tailSet Γ s) (v : List α) :
    uRow M C v ⬝ᵥ zS M τ S = (nu M C τ S v : ℚ) - S.card := by
  have h0 := pair_indC (M := M) (C := C) (u := τ) S []
  rw [DFA.wordMatrix_nil, vecMul_one, nu_nil hR.isGammaPerm hτ.1 hS] at h0
  rw [uRow, sub_dotProduct, pair_indC, h0]

omit [DecidableEq α] in
/-- **(3.3)** `u_{vw} = u_v P_w + u_w`. -/
theorem three_three (v w : List α) :
    uRow M C (v ++ w) = uRow M C v ᵥ* M.wordMatrix ℚ w + uRow M C w := by
  simp only [uRow, DFA.wordMatrix_append, ← vecMul_vecMul, sub_vecMul]
  abel

/-! ### Relative progressive balance -/

section ProgressiveBalance

variable (M C)

/-- The cone generated by relative imbalances of words of length at most `t`. -/
def relativeCone (t : ℕ) : PointedCone ℚ (σ → ℚ) :=
  Submodule.span {c : ℚ // 0 ≤ c} {v | ∃ w : List α, w.length ≤ t ∧ v = uRow M C w}

variable {M C}

omit [DecidableEq α] in
theorem uRow_mem_relativeCone {t : ℕ} {w : List α} (hw : w.length ≤ t) :
    uRow M C w ∈ relativeCone M C t :=
  Submodule.subset_span ⟨w, hw, rfl⟩

omit [DecidableEq α] in
theorem relativeCone_mono {t t' : ℕ} (h : t ≤ t') :
    relativeCone M C t ≤ relativeCone M C t' :=
  Submodule.span_mono (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.trans h, rfl⟩)

omit [DecidableEq α] in
theorem relativeLineal_mono {t t' : ℕ} (h : t ≤ t') :
    (relativeCone M C t).lineal ≤ (relativeCone M C t').lineal :=
  fun _ hv => PointedCone.mem_lineal.mpr
    ⟨relativeCone_mono h hv.1, relativeCone_mono h hv.2⟩

omit [DecidableEq α] in
/-- Every row in the relative cone has zero sum and is nonnegative outside the cluster. -/
theorem relativeCone_row_properties {t : ℕ} {v : σ → ℚ} (hv : v ∈ relativeCone M C t) :
    v ∈ DFA.zeroSum ℚ σ ∧ ∀ x ∉ C, 0 ≤ v x := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, _, rfl⟩ := hv
    refine ⟨?_, fun x hx => ?_⟩
    · rw [DFA.mem_zeroSum, uRow]
      simp [Finset.sum_sub_distrib, DFA.sum_vecMul_wordMatrix]
    · have h : 0 ≤ (indC C ᵥ* M.wordMatrix ℚ w) x := by
        rw [Matrix.vecMul, dotProduct]
        exact Finset.sum_nonneg fun y _ => by
          simp only [indC, DFA.wordMatrix_apply]
          split_ifs <;> norm_num
      simpa [uRow, indC, hx] using h
  | zero => simp
  | add v w _ _ hv hw =>
    exact ⟨Submodule.add_mem _ hv.1 hw.1, fun x hx => add_nonneg (hv.2 x hx) (hw.2 x hx)⟩
  | smul c v _ hv =>
    rw [← Nonneg.coe_smul]
    exact ⟨Submodule.smul_mem _ (c : ℚ) hv.1, fun x hx => mul_nonneg c.2 (hv.2 x hx)⟩

omit [DecidableEq α] in
/-- Lineality cancels all leakage outside the cluster. -/
theorem relativeLineal_le_RC (t : ℕ) : (relativeCone M C t).lineal ≤ RC C := by
  intro v hv
  obtain ⟨hp, hn⟩ := PointedCone.mem_lineal.mp hv
  have hpos := relativeCone_row_properties hp
  have hneg := relativeCone_row_properties hn
  exact mem_RC.mpr ⟨fun x hx => le_antisymm (neg_nonneg.mp (hneg.2 x hx)) (hpos.2 x hx),
    DFA.mem_zeroSum.mp hpos.1⟩

omit [DecidableEq α] in
/-- If a letter's imbalance is in lineality, its row action propagates the cone at cost one. -/
theorem relativeCone_vecMul_letter {t : ℕ} {a : α}
    (ha : uRow M C [a] ∈ (relativeCone M C t).lineal)
    {v : σ → ℚ} (hv : v ∈ relativeCone M C t) :
    v ᵥ* M.wordMatrix ℚ [a] ∈ relativeCone M C (t + 1) := by
  have ha' := relativeLineal_mono (Nat.le_succ t) ha
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    have hwa : uRow M C (w ++ [a]) ∈ relativeCone M C (t + 1) :=
      uRow_mem_relativeCone (by simpa using Nat.succ_le_succ hw)
    have hs := (relativeCone M C (t + 1)).add_mem hwa (PointedCone.mem_lineal.mp ha').2
    rwa [three_three, add_neg_cancel_right] at hs
  | zero => simp
  | add v w _ _ hv hw =>
    rw [Matrix.add_vecMul]
    exact Submodule.add_mem _ hv hw
  | smul c v _ hv =>
    rw [← Nonneg.coe_smul, Matrix.smul_vecMul, Nonneg.coe_smul]
    exact Submodule.smul_mem _ c hv

omit [DecidableEq α] in
/-- An enabled letter propagates lineality at cost one. -/
theorem relativeLineal_vecMul_letter {t : ℕ} {a : α}
    (ha : uRow M C [a] ∈ (relativeCone M C t).lineal)
    {v : σ → ℚ} (hv : v ∈ (relativeCone M C t).lineal) :
    v ᵥ* M.wordMatrix ℚ [a] ∈ (relativeCone M C (t + 1)).lineal := by
  obtain ⟨hp, hn⟩ := PointedCone.mem_lineal.mp hv
  exact PointedCone.mem_lineal.mpr
    ⟨relativeCone_vecMul_letter ha hp, by
      rw [← Matrix.neg_vecMul]
      exact relativeCone_vecMul_letter ha hn⟩

end ProgressiveBalance

/-- A relative cone containing the cluster augmentation space extends every proper nonempty
subset of the cluster, without paying for a return after the extending word. -/
theorem relative_extension_of_RC_le_cone {t : ℕ} (hcone : ∀ v ∈ RC C, v ∈ relativeCone M C t)
    {S : Finset σ} (hSC : S ⊆ C) (hS : S.Nonempty) (hSp : S ≠ C) :
    ∃ w : List α, w.length ≤ t ∧ S.card < (C.filter fun q => M.evalFrom q w ∈ S).card := by
  by_contra hn
  push Not at hn
  have htest : ∀ {v : σ → ℚ}, v ∈ relativeCone M C t → v ⬝ᵥ indS S ≤ 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, hw, rfl⟩ := hv
      have hc : ((C.filter fun q => M.evalFrom q w ∈ S).card : ℚ) ≤ S.card := by
        exact_mod_cast hn w hw
      have h1 := pair_indC (M := M) (C := C) (u := []) S w
      have h0 := pair_indC (M := M) (C := C) (u := []) S []
      simp only [zS, DFA.wordMatrix_nil, Matrix.one_mulVec, Matrix.vecMul_one,
        nu, List.append_nil, DFA.evalFrom_nil, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hSC] at h1 h0
      rw [uRow, sub_dotProduct, h1, h0]
      simpa only [sub_nonpos] using hc
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct]; exact add_nonpos hx hy
    | smul c x _ hx =>
      rw [← Nonneg.coe_smul, smul_dotProduct, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos c.2 hx
  obtain ⟨x, hx⟩ := hS
  have hdiff : (C \ S).Nonempty := Finset.sdiff_nonempty.mpr fun h => hSp (Subset.antisymm hSC h)
  obtain ⟨y, hy⟩ := hdiff
  obtain ⟨hyC, hyS⟩ := Finset.mem_sdiff.mp hy
  let v : σ → ℚ := Pi.single x 1 - Pi.single y 1
  have hv : v ∈ RC C := by
    refine mem_RC.mpr ⟨fun z hz => ?_, ?_⟩
    · have hxz : z ≠ x := fun he => hz (he.symm ▸ hSC hx)
      have hyz : z ≠ y := fun he => hz (he.symm ▸ hyC)
      simp [v, hxz, hyz]
    · simp [v, Finset.sum_sub_distrib]
  have h := htest (hcone v hv)
  have hval : v ⬝ᵥ indS S = 1 := by
    simp [v, sub_dotProduct, single_dotProduct, indS, hx, hyS]
  rw [hval] at h
  norm_num at h

/-- A relative extension budget, a return word, and a merging pair give a reset bound. -/
theorem relative_reset_of_RC_le_cone {t : ℕ} (hcone : ∀ v ∈ RC C, v ∈ relativeCone M C t)
    {r b : List α} (hr : ∀ q, M.evalFrom q r ∈ C)
    {x y : σ} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hb : M.evalFrom x b = M.evalFrom y b) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ r.length + b.length + (C.card - 2) * t := by
  have grow : ∀ d (S : Finset σ), S ⊆ C → S.Nonempty → C.card - S.card = d →
      ∃ w : List α, w.length ≤ d * t ∧ ∀ q ∈ C, M.evalFrom q w ∈ S := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro S hS hne hd
      by_cases he : S = C
      · subst S
        exact ⟨[], by simp, fun q hq => by simpa using hq⟩
      obtain ⟨u, hu, hgain⟩ := relative_extension_of_RC_le_cone hcone hS hne he
      let T := C.filter fun q => M.evalFrom q u ∈ S
      have hT : T ⊆ C := Finset.filter_subset _ _
      change S.card < T.card at hgain
      have hTcard := Finset.card_le_card hT
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv, hmap⟩ := ih (C.card - T.card) (by omega) T hT hTne rfl
      refine ⟨v ++ u, ?_, fun q hq => ?_⟩
      · have hmul := Nat.mul_le_mul_right t (show C.card - T.card + 1 ≤ d by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        simp only [List.length_append]
        omega
      · rw [DFA.evalFrom_of_append]
        exact (Finset.mem_filter.mp (hmap q hq)).2
  let p := M.evalFrom x b
  let S := C.filter fun q => M.evalFrom q b = p
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, rfl⟩
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hy, hb.symm⟩
  have hScard : 1 < S.card := Finset.one_lt_card.mpr ⟨x, hxS, y, hyS, hxy⟩
  obtain ⟨u, hu, hmap⟩ := grow _ S (Finset.filter_subset _ _) ⟨x, hxS⟩ rfl
  refine ⟨r ++ u ++ b, ⟨p, fun q => ?_⟩, ?_⟩
  · simpa only [DFA.evalFrom_of_append] using (Finset.mem_filter.mp (hmap _ (hr q))).2
  · have hmul := Nat.mul_le_mul_right t (show C.card - S.card ≤ C.card - 2 by omega)
    simp only [List.length_append]
    omega
/-- Adjoin the images by letters whose own imbalances are already in the subspace. -/
def progressiveStep (U : Submodule ℚ (σ → ℚ)) : Submodule ℚ (σ → ℚ) :=
  U ⊔ ⨆ a : {a : α // uRow M C [a] ∈ U}, U.map (M.wordMatrix ℚ [a.1]).vecMulLinear

variable (M C) in
/-- The relative lineality seed and its successive progressive closures. -/
def progressiveSpace (c : ℕ) : ℕ → Submodule ℚ (σ → ℚ)
  | 0 => (relativeCone M C c).lineal
  | j + 1 => progressiveStep (M := M) (C := C) (progressiveSpace c j)

omit [DecidableEq α] in
theorem progressiveSpace_step_le (c j : ℕ) :
    progressiveSpace M C c j ≤ progressiveSpace M C c (j + 1) := le_sup_left

omit [DecidableEq α] in
/-- Each closure step can be realised by increasing the word budget by one. -/
theorem progressiveSpace_le_lineal (c j : ℕ) :
    progressiveSpace M C c j ≤ (relativeCone M C (c + j)).lineal := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    refine sup_le (ih.trans (relativeLineal_mono (Nat.le_succ _))) (iSup_le fun a => ?_)
    rintro _ ⟨v, hv, rfl⟩
    exact relativeLineal_vecMul_letter (ih a.2) (ih hv)

/-- The cluster augmentation space has dimension at most one less than the cluster size. -/
theorem finrank_RC_le_card_sub_one (hC : C.Nonempty) :
    Module.finrank ℚ (RC C) ≤ C.card - 1 := by
  classical
  have hle : RC C ≤ YC C := by
    intro v hv
    obtain ⟨hs, -⟩ := mem_RC.mp hv
    have he : v = ∑ x ∈ C, v x • Pi.single x (1 : ℚ) := by
      ext z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hz : z ∈ C
      · rw [Finset.sum_eq_single z]
        · simp
        · intro x hx hxz
          simp [Ne.symm hxz]
        · exact fun h => (h hz).elim
      · rw [hs z hz]
        symm
        exact Finset.sum_eq_zero fun x hx => by
          have hz' : z ≠ x := fun he => hz (he.symm ▸ hx)
          simp [hz']
    rw [he]
    exact Submodule.sum_mem _ fun x hx => (YC C).smul_mem _
      (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
  obtain ⟨x, hx⟩ := hC
  have hlt : RC C < YC C := lt_of_le_of_ne hle (fun he => by
    have hm : Pi.single x (1 : ℚ) ∈ YC C := Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    rw [← he] at hm
    simpa using (mem_RC.mp hm).2)
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_YC] at hd
  omega

omit [DecidableEq α] in
/-- If progressive closure reaches the cluster augmentation space, it does so by the
dimension deficit of the seed. -/
theorem progressiveSpace_reaches (hC : C.Nonempty) (c : ℕ)
    (hreach : ∃ j, progressiveSpace M C c j = RC C) :
    ∃ j ≤ C.card - 1 - Module.finrank ℚ (relativeCone M C c).lineal,
      progressiveSpace M C c j = RC C := by
  classical
  let j := Nat.find hreach
  have hj := Nat.find_spec hreach
  have hstep : ∀ i < j, progressiveSpace M C c i < progressiveSpace M C c (i + 1) := by
    intro i hi
    apply lt_of_le_of_ne (progressiveSpace_step_le c i)
    intro he
    have hfixed : ∀ k, progressiveSpace M C c (i + k) = progressiveSpace M C c i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        change progressiveStep (progressiveSpace M C c (i + k)) = progressiveSpace M C c i
        rw [ih]
        exact he.symm
    have hji := hfixed (j - i)
    rw [show i + (j - i) = j by omega] at hji
    exact (Nat.find_min hreach hi) (hji ▸ hj)
  have hdim (i : ℕ) (hi : i ≤ j) :
      Module.finrank ℚ (relativeCone M C c).lineal + i ≤
        Module.finrank ℚ (progressiveSpace M C c i) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have hlt := Submodule.finrank_lt_finrank_of_lt (hstep i (by omega))
      have hprev := ih (by omega)
      omega
  have hb := hdim j le_rfl
  change progressiveSpace M C c j = RC C at hj
  rw [hj] at hb
  have hc := finrank_RC_le_card_sub_one hC
  exact ⟨j, by omega, hj⟩

/-- Progressive balance gives the relative reset bound, provided that a return word and a
word merging a pair in the cluster are supplied. -/
theorem reset_bound_of_progressiveBalance (c : ℕ)
    (hreach : ∃ j, progressiveSpace M C c j = RC C)
    {r b : List α} (hr : ∀ q, M.evalFrom q r ∈ C)
    {x y : σ} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hb : M.evalFrom x b = M.evalFrom y b) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ r.length + b.length +
        (C.card - 2) * (c + (C.card - 1 - Module.finrank ℚ (relativeCone M C c).lineal)) := by
  obtain ⟨j, hj, he⟩ := progressiveSpace_reaches (M := M) ⟨x, hx⟩ c hreach
  have hcone : ∀ v ∈ RC C, v ∈ relativeCone M C (c + j) := by
    intro v hv
    rw [← he] at hv
    exact (PointedCone.mem_lineal.mp (progressiveSpace_le_lineal c j hv)).1
  obtain ⟨w, hw, hlen⟩ := relative_reset_of_RC_le_cone hcone hr hx hy hxy hb
  refine ⟨w, hw, hlen.trans ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hj c)) _

/-- The seed surplus condition `c ≤ d + q` is sufficient for the Černý bound when the
return and merging words fit in the transient-state budgets. -/
theorem cerny_of_progressiveBalance (c : ℕ)
    (hreach : ∃ j, progressiveSpace M C c j = RC C)
    {r b : List α} (hr : ∀ q, M.evalFrom q r ∈ C)
    {x y : σ} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hb : M.evalFrom x b = M.evalFrom y b)
    (hrlen : r.length ≤ Fintype.card σ - C.card)
    (hblen : b.length ≤ Fintype.card σ - C.card + 1)
    (hsurplus : c ≤ Module.finrank ℚ (relativeCone M C c).lineal + b.length) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := reset_bound_of_progressiveBalance c hreach hr hx hy hxy hb
  refine ⟨w, hw, hlen.trans ?_⟩
  have hm := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
  have hmn : C.card ≤ Fintype.card σ := Finset.card_le_univ _
  have hd : Module.finrank ℚ (relativeCone M C c).lineal ≤ C.card - 1 :=
    (Submodule.finrank_mono (relativeLineal_le_RC (M := M) (C := C) c)).trans
      (finrank_RC_le_card_sub_one ⟨x, hx⟩)
  have hstep : c + (C.card - 1 - Module.finrank ℚ (relativeCone M C c).lineal) ≤
      Fintype.card σ := by omega
  have hterm := Nat.mul_le_mul_left (C.card - 2) hstep
  let k := C.card - 2
  let h := Fintype.card σ - C.card
  have hk : C.card = k + 2 := by dsimp [k]; omega
  have hn : Fintype.card σ = k + 2 + h := by dsimp [h]; omega
  have hbound : r.length + b.length +
      (C.card - 2) * (c + (C.card - 1 - Module.finrank ℚ (relativeCone M C c).lineal)) ≤
      h + (h + 1) + k * (k + 2 + h) := by
    change r.length ≤ h at hrlen
    change b.length ≤ h + 1 at hblen
    change k * _ ≤ k * Fintype.card σ at hterm
    rw [hn] at hterm
    change r.length + b.length + k * _ ≤ _
    omega
  refine hbound.trans ?_
  rw [hn, show k + 2 + h - 1 = k + 1 + h by omega]
  nlinarith

/-- A cyclic cluster with a coprime hole/doubled-state separation has a lineality seed
of dimension `m - 1` at word length `b.length + m - 1`. -/
theorem relativeLineal_eq_RC_of_coprimeCycle {m : ℕ} [NeZero m] (e : ZMod m ≃ C)
    {a : α} (ha : ∀ i, M.step (e i : σ) a = e (i + 1))
    {b : List α} {u v : ZMod m} (hcop : Nat.Coprime (v - u).val m)
    (hb : uRow M C b = Pi.single (e v : σ) 1 - Pi.single (e u : σ) 1) :
    (relativeCone M C (b.length + (m - 1))).lineal = RC C := by
  classical
  let t := b.length + (m - 1)
  let K := relativeCone M C t
  let E (i : ZMod m) : σ → ℚ := Pi.single (e i : σ) 1
  have hΓ : IsGammaPerm M {a} C := by
    constructor
    · intro d hd x hx
      have hd' : d = a := Finset.mem_singleton.mp hd
      subst d
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      have he : (e i : σ) = x := congrArg Subtype.val hi
      rw [← he, ha]
      exact (e _).2
    · intro d hd x hx y hy h
      have hd' : d = a := Finset.mem_singleton.mp hd
      subst d
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
      have hx' : (e i : σ) = x := congrArg Subtype.val hi
      have hy' : (e j : σ) = y := congrArg Subtype.val hj
      rw [← hx', ← hy', ha, ha] at h
      have h' := add_right_cancel (e.injective (Subtype.ext h))
      rw [h'] at hx'
      exact hx'.symm.trans hy'
  have hnil : uRow M C ([] : List α) = 0 := by simp [uRow, DFA.wordMatrix_nil]
  have hrot : ∀ k, uRow M C (List.replicate k a) = 0 := by
    intro k
    induction k with
    | zero => exact hnil
    | succ k ih =>
      rw [List.replicate_succ, show a :: List.replicate k a = [a] ++ List.replicate k a by rfl,
        three_three, uRow_free hΓ (Finset.mem_singleton_self _), ih, Matrix.zero_vecMul, add_zero]
  have hact (k : ℕ) (i : ZMod m) :
      M.evalFrom (e i) (List.replicate k a) = e (i + (k : ZMod m)) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, DFA.evalFrom_cons, ha, ih, Nat.cast_succ]
      congr 2
      ring
  have hstep (i : ZMod m) : E (i + (v - u)) - E i ∈ K := by
    let k := (i - u).val
    have hkl : k ≤ m - 1 := by
      have := ZMod.val_lt (i - u)
      omega
    have hgen : uRow M C (b ++ List.replicate k a) ∈ K := by
      apply uRow_mem_relativeCone
      simpa [t] using Nat.add_le_add_left hkl b.length
    rw [three_three, hrot, add_zero, hb, Matrix.sub_vecMul,
      DFA.single_vecMul_wordMatrix, DFA.single_vecMul_wordMatrix, hact, hact] at hgen
    change E (v + (k : ZMod m)) - E (u + (k : ZMod m)) ∈ K at hgen
    have hk : (k : ZMod m) = i - u := ZMod.natCast_zmod_val _
    rw [hk, show v + (i - u) = i + (v - u) by ring,
      show u + (i - u) = i by ring] at hgen
    exact hgen
  have hwalk (i : ZMod m) (k : ℕ) :
      E (i + (k : ZMod m) * (v - u)) - E i ∈ K := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := K.add_mem (hstep (i + (k : ZMod m) * (v - u))) ih
      have he : i + ((k + 1 : ℕ) : ZMod m) * (v - u) =
          i + (k : ZMod m) * (v - u) + (v - u) := by push_cast; ring
      rwa [sub_add_sub_cancel, ← he] at hs
  have hunit := (ZMod.isUnit_iff_coprime (v - u).val m).mpr hcop
  rw [ZMod.natCast_zmod_val] at hunit
  obtain ⟨d, hd⟩ := hunit
  have hroot (i j : ZMod m) : E j - E i ∈ K := by
    let x : ZMod m := (j - i) * ↑d⁻¹
    have h := hwalk i x.val
    have he : i + x * (v - u) = j := by
      rw [← hd]
      simp [x, mul_assoc, Units.inv_mul]
    rwa [ZMod.natCast_zmod_val, he] at h
  apply le_antisymm (relativeLineal_le_RC t)
  intro z hz
  have hsum : z = ∑ i : ZMod m, z (e i) • (E i - E 0) := by
    have hsum0 : ∑ i : ZMod m, z (e i) = 0 := by
      rw [Equiv.sum_comp e (fun i : C => z i)]
      rw [Finset.sum_coe_sort C (fun x => z x)]
      rw [Finset.sum_subset (Finset.subset_univ C)
        (fun x _ hx => (mem_RC.mp hz).1 x hx)]
      exact (mem_RC.mp hz).2
    rw [show (∑ i : ZMod m, z (e i) • (E i - E 0)) =
        (∑ i : ZMod m, z (e i) • E i) - (∑ i : ZMod m, z (e i)) • E 0 by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul], hsum0, zero_smul, sub_zero]
    funext x
    by_cases hx : x ∈ C
    · obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      have hix : (e i : σ) = x := congrArg Subtype.val hi
      rw [← hix, Finset.sum_apply, Finset.sum_eq_single i]
      · simp [E]
      · intro j hj hji
        have hne : (e i : σ) ≠ e j := fun h => hji (e.injective (Subtype.ext h)).symm
        simp [E, hne]
      · simp
    · rw [(mem_RC.mp hz).1 x hx, Finset.sum_apply]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : x ≠ e i := fun h => hx (h.symm ▸ (e i).2)
      simp [E, hne]
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact PointedCone.mem_lineal.mpr ⟨hroot 0 i, by rw [neg_sub]; exact hroot i 0⟩

/-- A bounded return to a cyclic cluster and a bounded defect-one word on that cluster
prove the Černý bound if the hole-to-double-image displacement is coprime to the cycle length. -/
theorem cerny_of_coprimeCycle {m : ℕ} [NeZero m] (e : ZMod m ≃ C) (hm : 2 ≤ m)
    {a : α} (ha : ∀ i, M.step (e i : σ) a = e (i + 1))
    {r b : List α} (hr : ∀ q, M.evalFrom q r ∈ C)
    {u v : ZMod m} (hcop : Nat.Coprime (v - u).val m)
    (hb : uRow M C b = Pi.single (e v : σ) 1 - Pi.single (e u : σ) 1)
    (hrlen : r.length ≤ Fintype.card σ - C.card)
    (hblen : b.length ≤ Fintype.card σ - C.card + 1) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  classical
  have huv : u ≠ v := by
    rintro rfl
    simp at hcop
    omega
  have hne : (e v : σ) ≠ e u := fun h => huv (e.injective (Subtype.ext h)).symm
  have hrow := congrFun hb (e v : σ)
  have hc : (C.filter fun q => M.evalFrom q b = (e v : σ)).card = 2 := by
    simp [uRow, indC_vecMul_apply, indC, (e v).2, hne] at hrow
    exact_mod_cast (show ((C.filter fun q => M.evalFrom q b = (e v : σ)).card : ℚ) = 2 by
      linarith)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
    (show 1 < (C.filter fun q => M.evalFrom q b = (e v : σ)).card by omega)
  obtain ⟨hxC, hxb⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyC, hyb⟩ := Finset.mem_filter.mp hy
  have hc' : C.card = m := by
    simpa [Fintype.card_coe, ZMod.card] using (Fintype.card_congr e).symm
  have hline := relativeLineal_eq_RC_of_coprimeCycle e ha hcop hb
  apply cerny_of_progressiveBalance (b.length + (m - 1)) ⟨0, hline⟩ hr hxC hyC hxy
    (hxb.trans hyb.symm) hrlen hblen
  rw [hline, ← hc']
  have hd := finrank_RC_ge (C := C)
  omega

/-- **(3.4)** `u_f P_w x_τ = ν_τ(f w) − ν_τ(w)`.

Proved by `RegularCluster.pair_uC` (`Support/Bridge.lean`); `uRow M C [f]` is `uC M C
f` by definition. -/
theorem three_four (S : Finset σ) (f : α) (w τ : List α) :
    pair M C S f w τ = (nu M C τ S (f :: w) : ℚ) - nu M C τ S w := by
  exact pair_uC (u := τ) S f w

omit [DecidableEq α] in
/-- **(3.5)** `u_v = Σ_i u_{a_i} P_{a_{i+1} ⋯ a_k}` for `v = a_1 ⋯ a_k`. -/
theorem three_five (v : List α) :
    uRow M C v = ∑ i : Fin v.length, uRow M C [v.get i] ᵥ* M.wordMatrix ℚ (v.drop (i + 1)) := by
  induction v with
  | nil => simp [uRow]
  | cons a v ih =>
    rw [show a :: v = [a] ++ v from rfl, three_three, ih]
    simp [Fin.sum_univ_succ]

omit [Fintype G] [DecidableEq G] in
/-- **§3, existence.** Some triple has `u_f P_w x_τ ≠ 0` (from a reset word, for which
`ν ∈ {0, m}`). -/
theorem exists_nonzero (hR : IsRegularCluster M Γ C G e φ s) (hΓ : Γ.Nonempty)
    (hM : M.IsSynchronizing) {S : Finset σ} (hS : S ⊆ C) (hS0 : S.Nonempty) (hS1 : S ≠ C) :
    ∃ f w τ, τ ∈ tailSet Γ s ∧ pair M C S f w τ ≠ 0 := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  obtain ⟨x, p, hp⟩ := hM
  obtain ⟨a, ha⟩ := hΓ
  have hτ : List.replicate s a ∈ tailSet Γ s :=
    ⟨fun b hb => (List.eq_of_mem_replicate hb) ▸ ha, List.length_replicate⟩
  have h1 := three_two hR hS hτ x
  have hsum : ∑ i : Fin x.length, (uRow M C [x.get i] ᵥ* M.wordMatrix ℚ (x.drop (i + 1))) ⬝ᵥ
      zS M (List.replicate s a) S = 0 := Finset.sum_eq_zero fun i _ => h _ _ _ hτ
  rw [three_five, sum_dotProduct, hsum] at h1
  have h2 : nu M C (List.replicate s a) S x = 0 ∨ nu M C (List.replicate s a) S x = C.card := by
    unfold nu
    simp only [DFA.evalFrom_of_append, hp]
    by_cases hpS : M.evalFrom p (List.replicate s a) ∈ S
    · right; simp [hpS]
    · left; simp [hpS]
  rcases h2 with h2 | h2 <;> rw [h2] at h1
  · have : S.card = 0 := by exact_mod_cast (sub_eq_zero.mp h1.symm).symm
    exact hS0.ne_empty (Finset.card_eq_zero.mp this)
  · have : S.card = C.card := by exact_mod_cast (sub_eq_zero.mp h1.symm).symm
    exact hS1 (Finset.eq_of_subset_of_card_le hS this.ge)

omit [Fintype G] [DecidableEq G] in
/-- **§3.** A lexicographically minimal witness exists. -/
theorem exists_minWitness (hR : IsRegularCluster M Γ C G e φ s) (hΓ : Γ.Nonempty)
    (hM : M.IsSynchronizing) {S : Finset σ} (hS : S ⊆ C) (hS0 : S.Nonempty) (hS1 : S ≠ C) :
    Nonempty (MinWitness M Γ C s S) := by
  classical
  have hP : ∃ r, ∃ f w τ, τ ∈ tailSet Γ s ∧ pair M C S f w τ ≠ 0 ∧ ctrlD Γ w = r := by
    obtain ⟨f, w, τ, hτ, hne⟩ := exists_nonzero hR hΓ hM hS hS0 hS1
    exact ⟨_, f, w, τ, hτ, hne, rfl⟩
  have hQ : ∃ l, ∃ f w τ, τ ∈ tailSet Γ s ∧ pair M C S f w τ ≠ 0 ∧
      ctrlD Γ w = Nat.find hP ∧ w.length = l := by
    obtain ⟨f, w, τ, hτ, hne, hc⟩ := Nat.find_spec hP
    exact ⟨_, f, w, τ, hτ, hne, hc, rfl⟩
  obtain ⟨f, w, τ, hτ, hne, hc, hl⟩ := Nat.find_spec hQ
  refine ⟨⟨f, w, τ, hτ, hne, fun f' w' τ' hτ' hne' => ?_⟩⟩
  have h1 : Nat.find hP ≤ ctrlD Γ w' := Nat.find_min' hP ⟨f', w', τ', hτ', hne', rfl⟩
  rcases h1.lt_or_eq with h1 | h1
  · exact Or.inl (hc ▸ h1)
  · refine Or.inr ⟨hc.trans h1, ?_⟩
    rw [hl]
    exact Nat.find_min' hQ ⟨f', w', τ', hτ', hne', h1.symm, rfl⟩

variable {S : Finset σ}

omit [Fintype G] [DecidableEq G] in
/-- **§3.** The first letter `f` of a minimal witness is a control (`u_a = 0` for free `a`). -/
theorem MinWitness.f_ctrl (hR : IsRegularCluster M Γ C G e φ s) (W : MinWitness M Γ C s S) :
    W.f ∉ Γ := by
  intro h
  apply W.ne
  simp [pair, uRow_free hR.isGammaPerm h]

/-- **(3.6)** `u_a P_z x_σ = 0` for every letter `a`, tail `σ` and word `z` with
`ctrl(z) < r = ctrl(w)`. -/
theorem MinWitness.three_six (W : MinWitness M Γ C s S) (a : α) (z : List α) {τ' : List α}
    (hτ' : τ' ∈ tailSet Γ s) (hz : ctrlD Γ z < ctrlD Γ W.w) : pair M C S a z τ' = 0 := by
  by_contra h
  rcases W.min a z τ' hτ' h with h1 | ⟨h1, -⟩ <;> omega

omit [Fintype G] [DecidableEq G] in
/-- **(3.7)** Neutrality: `ν_σ(v) = |S|` for every tail `σ` and word `v` with `ctrl(v) ≤ r`. -/
theorem MinWitness.three_seven (hR : IsRegularCluster M Γ C G e φ s) (hS : S ⊆ C)
    (W : MinWitness M Γ C s S) {τ' : List α} (hτ' : τ' ∈ tailSet Γ s) (v : List α)
    (hv : ctrlD Γ v ≤ ctrlD Γ W.w) : nu M C τ' S v = S.card := by
  have h32 := three_two hR hS hτ' v
  have hctrl : ∀ i : Fin v.length, v.get i ∉ Γ →
      ctrlD Γ (v.drop (i + 1)) < ctrlD Γ v := by
    intro i hi
    have hv : v = v.take i ++ (v.get i :: v.drop (i + 1)) := by
      simp
    conv_rhs => rw [hv]
    rw [ctrlD_append]
    simp only [ctrlD, ite_eq_right hi]
    omega
  have key : uRow M C v ⬝ᵥ zS M τ' S = 0 := by
    rw [three_five, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    change pair M C S (v.get i) (v.drop (i + 1)) τ' = 0
    by_cases ha : v.get i ∈ Γ
    · rw [three_four, nu_cons hR.isGammaPerm S ha]
      ring
    · exact W.three_six (v.get i) _ hτ' (lt_of_lt_of_le (hctrl i ha) hv)
  rw [key] at h32
  have : (nu M C τ' S v : ℚ) = S.card := by linarith
  exact_mod_cast this

omit [Fintype G] [DecidableEq G] in
/-- **(3.8)** The prefix rows `u, u P_{a_1}, …, u P_w` are linearly independent. -/
theorem MinWitness.three_eight (_hR : IsRegularCluster M Γ C G e φ s) (W : MinWitness M Γ C s S) :
    LinearIndependent ℚ fun i : Fin (W.w.length + 1) =>
      uRow M C [W.f] ᵥ* M.wordMatrix ℚ (W.w.take i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨j, hj, hmax⟩ : ∃ j, g j ≠ 0 ∧ ∀ i, j < i → g i = 0 := by
    obtain ⟨i0, hi0⟩ := hne
    have hne' : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨i0, by simp [hi0]⟩
    refine ⟨(Finset.univ.filter fun i => g i ≠ 0).max' hne', ?_, fun i hi => ?_⟩
    · exact (Finset.mem_filter.mp (Finset.max'_mem _ hne')).2
    · by_contra h
      exact absurd (Finset.le_max' _ i (by simp [h])) (not_le.mpr hi)
  set L : (σ → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun y => (y ᵥ* M.wordMatrix ℚ (W.w.drop j)) ⬝ᵥ zS M W.τ S
      map_add' := fun x y => by rw [Matrix.add_vecMul, add_dotProduct]
      map_smul' := fun c x => by
        rw [Matrix.smul_vecMul, smul_dotProduct, RingHom.id_apply] } with hL
  have hpair : ∀ i : Fin (W.w.length + 1),
      L (uRow M C [W.f] ᵥ* M.wordMatrix ℚ (W.w.take i)) =
        pair M C S W.f (W.w.take i ++ W.w.drop j) W.τ := by
    intro i
    rw [pair, DFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
    rfl
  have h0 := congrArg L hg
  simp only [map_sum, map_smul, map_zero, hpair, smul_eq_mul] at h0
  rw [Finset.sum_eq_single j] at h0
  · rw [List.take_append_drop] at h0
    exact (mul_ne_zero hj W.ne) h0
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · have hz : pair M C S W.f (W.w.take i ++ W.w.drop j) W.τ = 0 := by
        by_contra hnz
        have hij' : (i : ℕ) < j := h
        have hjl : (j : ℕ) ≤ W.w.length := Nat.lt_succ_iff.mp j.2
        have hlen : (W.w.take i ++ W.w.drop j).length < W.w.length := by
          rw [List.length_append, List.length_take, List.length_drop]
          omega
        have hc : ctrlD Γ (W.w.take i ++ W.w.drop j) ≤ ctrlD Γ W.w := by
          have h1 := ctrlD_take_le (D := Γ) W.w hij'.le
          have h2 : ctrlD Γ W.w = ctrlD Γ (W.w.take j) + ctrlD Γ (W.w.drop j) := by
            rw [← ctrlD_append, List.take_append_drop]
          rw [ctrlD_append]
          omega
        rcases W.min W.f _ W.τ W.hτ hnz with h' | ⟨_, h'⟩ <;> omega
      rw [hz, mul_zero]
    · rw [hmax i h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

omit [Fintype G] [DecidableEq G] in
/-- **(3.9)** `|w| + 1 ≤ n − 1`; so `|w| ≤ n − 2` and `|f w| ≤ n − 1`. -/
theorem MinWitness.three_nine (hR : IsRegularCluster M Γ C G e φ s) (W : MinWitness M Γ C s S) :
    W.w.length + 1 ≤ Fintype.card σ - 1 := by
  have hli := W.three_eight hR
  have hmem : ∀ i : Fin (W.w.length + 1),
      uRow M C [W.f] ᵥ* M.wordMatrix ℚ (W.w.take i) ∈ DFA.zeroSum ℚ σ := by
    intro i
    rw [DFA.mem_zeroSum, DFA.sum_vecMul_wordMatrix]
    exact DFA.mem_zeroSum.mp (uC_mem_zeroSum (M := M) (C := C) W.f)
  let fam : Fin (W.w.length + 1) → DFA.zeroSum ℚ σ := fun i => ⟨_, hmem i⟩
  have hli' : LinearIndependent ℚ fam :=
    LinearIndependent.of_comp (DFA.zeroSum ℚ σ).subtype hli
  have hc := hli'.fintype_card_le_finrank
  have : Nonempty σ := ⟨((e.symm 1 : C) : σ)⟩
  rw [Fintype.card_fin, finrank_zeroSum_eq] at hc
  omega

omit [Fintype G] [DecidableEq G] in
/-- **(3.10)** `u P_w x_τ = ν_τ(f w) − |S| < 0`. -/
theorem MinWitness.three_ten (hR : IsRegularCluster M Γ C G e φ s) (hS : S ⊆ C)
    (hNo : NoExt M Γ C s S) (W : MinWitness M Γ C s S) :
    pair M C S W.f W.w W.τ = (nu M C W.τ S (W.f :: W.w) : ℚ) - S.card ∧
      pair M C S W.f W.w W.τ < 0 := by
  have h1 : pair M C S W.f W.w W.τ = (nu M C W.τ S (W.f :: W.w) : ℚ) - S.card := by
    rw [three_four, W.three_seven hR hS W.hτ W.w le_rfl]
  refine ⟨h1, ?_⟩
  have hlen := W.three_nine hR
  have h2 := hNo W.τ W.hτ (W.f :: W.w) (by simp only [List.length_cons]; omega)
  have h3 : (nu M C W.τ S (W.f :: W.w) : ℚ) ≤ S.card := by exact_mod_cast h2
  exact lt_of_le_of_ne (by linarith) W.ne

end Witness

/-! ## §4. The quotient dimension bound -/

section Quotient

variable (M Γ) in
/-- **(4.4)** `L_j = span {u P_v : ctrl(v) ≤ j}`; `L_{−1} = OneCluster.Lm (Lv M Γ u) 0 = 0`. -/
def Lv (u : σ → ℚ) (j : ℕ) : Submodule ℚ (σ → ℚ) :=
  Submodule.span ℚ {y | ∃ v : List α, ctrlD Γ v ≤ j ∧ y = u ᵥ* M.wordMatrix ℚ v}

variable (M Γ C) in
/-- **(4.1)** `W_j = span {\overline{u P_v} : ctrl(v) ≤ j} = (L_j + V)/V`, as a subspace of
`(σ → ℚ)/V` (it lies in `Z/V`). -/
def Wq (u : σ → ℚ) (j : ℕ) : Submodule ℚ ((σ → ℚ) ⧸ RC C) :=
  (Lv M Γ u j).map (RC C).mkQ

variable (M Γ C) in
/-- **(4.2)** `δ_j = dim W_j − dim W_{j−1}`, `W_{−1} = 0`. -/
noncomputable def delta (u : σ → ℚ) (j : ℕ) : ℕ :=
  Module.finrank ℚ (Wq M Γ C u j) - Module.finrank ℚ (OneCluster.Lm (Wq M Γ C u) j)

omit [Fintype G] [DecidableEq G] in
/-- **(4.3)** `Σ_{j=0}^r δ_j = dim W_r ≤ n − m`, for `u` zero-sum. -/
theorem four_three (_hR : IsRegularCluster M Γ C G e φ s) {u : σ → ℚ}
    (hu : u ∈ DFA.zeroSum ℚ σ) (r : ℕ) :
    ∑ j ∈ range (r + 1), delta M Γ C u j = Module.finrank ℚ (Wq M Γ C u r) ∧
      Module.finrank ℚ (Wq M Γ C u r) ≤ Fintype.card σ - C.card := by
  have hmono : ∀ j, Wq M Γ C u j ≤ Wq M Γ C u (j + 1) := fun j =>
    Submodule.map_mono (Submodule.span_mono fun _ ⟨v, hv, h⟩ => ⟨v, by omega, h⟩)
  have hsum : ∀ r, ∑ j ∈ range (r + 1), delta M Γ C u j = Module.finrank ℚ (Wq M Γ C u r) := by
    intro r
    induction r with
    | zero =>
      rw [range_one, sum_singleton]
      change Module.finrank ℚ (Wq M Γ C u 0) -
        Module.finrank ℚ (⊥ : Submodule ℚ ((σ → ℚ) ⧸ RC C)) = _
      rw [finrank_bot, Nat.sub_zero]
    | succ r ih =>
      rw [sum_range_succ, ih]
      have h1 := Submodule.finrank_mono (hmono r)
      have h2 : delta M Γ C u (r + 1) =
          Module.finrank ℚ (Wq M Γ C u (r + 1)) - Module.finrank ℚ (Wq M Γ C u r) := rfl
      omega
  refine ⟨hsum r, ?_⟩
  have hC : C.Nonempty := ⟨_, (e.symm 1).2⟩
  have : Nonempty σ := ⟨(e.symm 1).1⟩
  set Z := DFA.zeroSum ℚ σ
  have hLZ : Lv M Γ u r ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, -, rfl⟩
    exact DFA.zeroSum_le_comap_vecMulLinear (M := M) v hu
  have hWZ : Wq M Γ C u r ≤ Z.map (RC C).mkQ := Submodule.map_mono hLZ
  set f := (RC C).mkQ ∘ₗ Z.subtype
  have hrange : LinearMap.range f = Z.map (RC C).mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker f = (RC C).comap Z.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker,
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe RC_le_zeroSum),
    finrank_zeroSum_eq, finrank_RC_eq hC] at hrk
  have h1 := Submodule.finrank_mono hWZ
  have h2 : C.card ≤ Fintype.card σ := card_le_univ _
  have h3 : 0 < C.card := hC.card_pos
  omega

omit [DecidableEq σ] in
/-- `dim (L + R)/R + dim R = dim (L + R)`. -/
theorem finrank_map_mkQ_add_finrank (L R : Submodule ℚ (σ → ℚ)) :
    Module.finrank ℚ (L.map R.mkQ) + Module.finrank ℚ R =
      Module.finrank ℚ (L ⊔ R : Submodule ℚ (σ → ℚ)) := by
  set f := R.mkQ ∘ₗ (L ⊔ R).subtype
  have hrange : LinearMap.range f = L.map R.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_sup, Submodule.mkQ_map_self,
      sup_bot_eq]
  have hker : LinearMap.ker f = R.comap (L ⊔ R).subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrange, hker, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe le_sup_right)] at hrk

/-- Free letters preserve every `L_j`. -/
theorem Lv_Tb_free {u : σ → ℚ} {a : α} (ha : a ∈ Γ) (j : ℕ) :
    ∀ y ∈ Lv M Γ u j, OneCluster.Tb M a y ∈ Lv M Γ u j := fun y hy => by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    refine Submodule.subset_span ⟨v ++ [a], ?_, ?_⟩
    · rw [Cerny.Core.ctrlD_append]; simp [Cerny.Core.ctrlD, ha]; omega
    · rw [OneCluster.Tb, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
        ← DFA.wordMatrix_append]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul t x _ hx => rw [map_smul]; exact Submodule.smul_mem _ t hx

omit [Fintype G] [DecidableEq G] in
/-- **§4.1** Every free word of length `≥ δ_j` sends `W_j` into `W_{j−1}`: for `y ∈ L_j`,
`y P_a ∈ L_{j−1} + V`. -/
theorem return_in_quotient (hR : IsRegularCluster M Γ C G e φ s) {u : σ → ℚ}
    (hu : u ∈ DFA.zeroSum ℚ σ) (j : ℕ) {y : σ → ℚ} (hy : y ∈ Lv M Γ u j) {a : List α}
    (ha : IsGWord Γ a) (hlen : delta M Γ C u j ≤ a.length) :
    y ᵥ* M.wordMatrix ℚ a ∈ OneCluster.Lm (Lv M Γ u) j ⊔ RC C := by
  obtain ⟨vs, rfl⟩ := exists_list_subtype ha
  set T : Γ → Module.End ℚ (σ → ℚ) := fun a => OneCluster.Tb M a.1
  have hmono : ∀ j, Lv M Γ u j ≤ Lv M Γ u (j + 1) := fun j =>
    Submodule.span_mono fun _ ⟨v, hv, h⟩ => ⟨v, by omega, h⟩
  have hA : ∀ i, (Lv M Γ u j ⊔ RC C) ≤ (Lv M Γ u j ⊔ RC C).comap (T i) := by
    intro i y hy
    rw [Submodule.mem_comap]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (Lv_Tb_free i.2 j a ha))
      (Submodule.mem_sup_right (RC_Tb hR.isGammaPerm i.2 hb))
  have hB : ∀ i, (OneCluster.Lm (Lv M Γ u) j ⊔ RC C) ≤
      (OneCluster.Lm (Lv M Γ u) j ⊔ RC C).comap (T i) := by
    intro i y hy
    rw [Submodule.mem_comap]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (OneCluster.T_Lm (fun j => Lv_Tb_free i.2 j) ha))
      (Submodule.mem_sup_right (RC_Tb hR.isGammaPerm i.2 hb))
  have hBA : OneCluster.Lm (Lv M Γ u) j ⊔ RC C ≤ Lv M Γ u j ⊔ RC C :=
    sup_le_sup_right (OneCluster.Lm_le hmono j) _
  have hLZ : ∀ k, Lv M Γ u k ≤ DFA.zeroSum ℚ σ := fun k => by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, -, rfl⟩
    exact DFA.zeroSum_le_comap_vecMulLinear (M := M) v hu
  have hnil : ∀ w : List Γ, w.length = s → ∀ y ∈ Lv M Γ u j ⊔ RC C,
      actW T w y ∈ OneCluster.Lm (Lv M Γ u) j ⊔ RC C := by
    intro w hw y hy
    rw [actW_Tb]
    refine Submodule.mem_sup_right (vecMul_mem_RC_of_tail
      ((sup_le (hLZ j) RC_le_zeroSum) hy) (hR.tail _ ?_ (by simp [hw])))
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact b.2
  have hWm : OneCluster.Lm (Wq M Γ C u) j = (OneCluster.Lm (Lv M Γ u) j).map (RC C).mkQ := by
    cases j with
    | zero => exact (Submodule.map_bot _).symm
    | succ j => rfl
  have hd : delta M Γ C u j = Module.finrank ℚ (Lv M Γ u j ⊔ RC C : Submodule ℚ (σ → ℚ)) -
      Module.finrank ℚ (OneCluster.Lm (Lv M Γ u) j ⊔ RC C : Submodule ℚ (σ → ℚ)) := by
    have h1 := finrank_map_mkQ_add_finrank (Lv M Γ u j) (RC C)
    have h2 := finrank_map_mkQ_add_finrank (OneCluster.Lm (Lv M Γ u) j) (RC C)
    rw [delta, hWm, Wq]
    omega
  have := jointNilpotence.rel hBA hA hB hnil vs (by rw [← hd]; simpa using hlen) y
    (Submodule.mem_sup_left hy)
  rwa [actW_Tb] at this

/-- **(4.5)** `L_j P_z ⊆ L_{j + ctrl(z)}`. -/
theorem four_five {u : σ → ℚ} (j : ℕ) {y : σ → ℚ} (hy : y ∈ Lv M Γ u j) (z : List α) :
    y ᵥ* M.wordMatrix ℚ z ∈ Lv M Γ u (j + ctrlD Γ z) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    refine Submodule.subset_span ⟨v ++ z, ?_, ?_⟩
    · rw [Cerny.Core.ctrlD_append]; omega
    · rw [Matrix.vecMul_vecMul, ← DFA.wordMatrix_append]
  | zero => rw [Matrix.zero_vecMul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_vecMul]; exact add_mem hx hy
  | smul t x _ hx => rw [Matrix.smul_vecMul]; exact Submodule.smul_mem _ t hx

omit [Fintype G] [DecidableEq G] in
/-- **Lemma 4.1, (4.6)** (Return to the cluster). If `y ∈ L_j` and `a` is a free word with
`|a| ≥ δ_j`, then `y P_a ∈ L_{j−1} + (V ∩ L_j)`. -/
theorem lemma_4_1 (hR : IsRegularCluster M Γ C G e φ s) {u : σ → ℚ}
    (hu : u ∈ DFA.zeroSum ℚ σ) (j : ℕ) {y : σ → ℚ} (hy : y ∈ Lv M Γ u j) {a : List α}
    (ha : IsGWord Γ a) (hlen : delta M Γ C u j ≤ a.length) :
    y ᵥ* M.wordMatrix ℚ a ∈ OneCluster.Lm (Lv M Γ u) j ⊔ (RC C ⊓ Lv M Γ u j) := by
  have h1 := return_in_quotient hR hu j hy ha hlen
  have h2 := four_five j hy a
  rw [ctrlD_of_forall_mem ha, add_zero] at h2
  have hle : OneCluster.Lm (Lv M Γ u) j ≤ Lv M Γ u j := by
    rcases j with _ | j
    · exact bot_le
    · exact Submodule.span_mono fun x ⟨v, hv, hx⟩ => ⟨v, by omega, hx⟩
  rw [← sup_inf_assoc_of_le _ hle]
  exact ⟨h1, h2⟩

/-- **(4.7)** For `0 ≤ j ≤ r` and every tail `σ`: `e ∈ L_{j−1}`, `ctrl(z) ≤ r − j` ⟹
`e P_z x_σ = 0`. Here `u = u_f` for the minimal witness. -/
theorem four_seven {S : Finset σ} (W : MinWitness M Γ C s S) {j : ℕ}
    (hj : j ≤ ctrlD Γ W.w) {y : σ → ℚ} (hy : y ∈ OneCluster.Lm (Lv M Γ (uRow M C [W.f])) j)
    {z : List α} (hz : ctrlD Γ z ≤ ctrlD Γ W.w - j) {τ' : List α} (hτ' : τ' ∈ tailSet Γ s) :
    (y ᵥ* M.wordMatrix ℚ z) ⬝ᵥ zS M τ' S = 0 := by
  cases j with
  | zero =>
    rw [OneCluster.Lm, Submodule.mem_bot] at hy
    rw [hy, Matrix.zero_vecMul, zero_dotProduct]
  | succ j =>
    change y ∈ Lv M Γ (uRow M C [W.f]) j at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      have h := W.three_six W.f (v ++ z) hτ' (by rw [Cerny.Core.ctrlD_append]; omega)
      rw [pair, DFA.wordMatrix_append, ← Matrix.vecMul_vecMul] at h
      exact h
    | zero => rw [Matrix.zero_vecMul, zero_dotProduct]
    | add x y _ _ hx hy => rw [Matrix.add_vecMul, add_dotProduct, hx, hy, add_zero]
    | smul t x _ hx => rw [Matrix.smul_vecMul, smul_dotProduct, hx, smul_zero]

end Quotient

/-! ## §5. Marking the free slots -/

section Slots

/-- The free blocks `w_0, …, w_r` of `w = w_0 b_1 w_1 ⋯ b_r w_r`. -/
def blocks (Γ : Finset α) : List α → List (List α)
  | [] => [[]]
  | a :: w =>
    if a ∈ Γ then
      match blocks Γ w with
      | [] => [[a]]
      | b :: bs => (a :: b) :: bs
    else [] :: blocks Γ w

/-- The `j`-th free block `w_j`. -/
def blk (Γ : Finset α) (w : List α) (j : ℕ) : List α := (blocks Γ w).getD j []

variable {S : Finset σ}

/-- Every word has at least one free block. -/
theorem blocks_ne_nil (w : List α) : blocks Γ w ≠ [] := by
  cases w with
  | nil => simp [blocks]
  | cons a w =>
    unfold blocks
    split_ifs
    · split <;> simp
    · simp

/-- A free word is a single block. -/
theorem blocks_of_isGWord {t : List α} (ht : IsGWord Γ t) : blocks Γ t = [t] := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have ha : a ∈ Γ := ht a (List.mem_cons_self ..)
    rw [blocks, ite_eq_left ha, ih (fun c hc => ht c (List.mem_cons_of_mem _ hc))]

/-- Appending a control and a free word adds one block. -/
theorem blocks_append_ctrl (w : List α) {b : α} (hb : b ∉ Γ) {t : List α} (ht : IsGWord Γ t) :
    blocks Γ (w ++ b :: t) = blocks Γ w ++ [t] := by
  induction w with
  | nil => simp [blocks, hb, blocks_of_isGWord ht]
  | cons a w ih =>
    rw [List.cons_append, blocks, blocks, ih]
    split_ifs
    · obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (blocks_ne_nil (Γ := Γ) w)
      rw [hc]; rfl
    · rfl

/-- A word is free or splits at its last control. -/
theorem free_or_split (w : List α) :
    IsGWord Γ w ∨ ∃ w' b t, w = w' ++ b :: t ∧ b ∉ Γ ∧ IsGWord Γ t := by
  induction w with
  | nil => exact Or.inl fun _ h => by simp at h
  | cons a w ih =>
    rcases ih with hw | ⟨w', b, t, rfl, hb, ht⟩
    · by_cases ha : a ∈ Γ
      · refine Or.inl fun c hc => ?_
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ha
        · exact hw c hc
      · exact Or.inr ⟨[], a, w, rfl, ha, hw⟩
    · exact Or.inr ⟨a :: w', b, t, rfl, hb, ht⟩

/-- Induction on a word by splitting off its last control and last block. -/
theorem blocks_induction {P : List α → Prop} (h0 : ∀ t, IsGWord Γ t → P t)
    (h1 : ∀ w b t, b ∉ Γ → IsGWord Γ t → P w → P (w ++ b :: t)) (w : List α) : P w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases free_or_split (Γ := Γ) w with hw | ⟨w', b, t, rfl, hb, ht⟩
    · exact h0 w hw
    · exact h1 w' b t hb ht (ih _ (by simp at hn; omega) w' rfl)

/-- Appending a control and a free word adds one control. -/
theorem ctrlD_append_ctrl (w : List α) {b : α} (hb : b ∉ Γ) {t : List α} (ht : IsGWord Γ t) :
    ctrlD Γ (w ++ b :: t) = ctrlD Γ w + 1 := by
  rw [ctrlD_append, ctrlD, ite_eq_right hb, ctrlD_of_forall_mem ht]

/-- `w` has `ctrl(w) + 1` free blocks. -/
theorem length_blocks (w : List α) : (blocks Γ w).length = ctrlD Γ w + 1 := by
  induction w using blocks_induction (Γ := Γ) with
  | h0 t ht => rw [blocks_of_isGWord ht, ctrlD_of_forall_mem ht]; rfl
  | h1 w b t hb ht ih => rw [blocks_append_ctrl w hb ht, ctrlD_append_ctrl w hb ht]; simp [ih]

/-- The blocks are free words. -/
theorem blocks_isGWord (w : List α) : ∀ x ∈ blocks Γ w, IsGWord Γ x := by
  induction w using blocks_induction (Γ := Γ) with
  | h0 t ht => rw [blocks_of_isGWord ht]; simpa using ht
  | h1 w b t hb ht ih =>
    rw [blocks_append_ctrl w hb ht]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · simp at hx; exact hx ▸ ht

/-- Each `w_j` is a free word. -/
theorem blk_isGWord (w : List α) (j : ℕ) : IsGWord Γ (blk Γ w j) := by
  rw [blk, List.getD_eq_getElem?_getD]
  cases h : (blocks Γ w)[j]? with
  | none => exact fun _ h => by simp at h
  | some x => exact blocks_isGWord w x (List.mem_of_getElem? h)

/-- Appending a control and a block keeps the earlier blocks. -/
theorem blk_append_ctrl_of_le (w : List α) {b : α} (hb : b ∉ Γ) {t : List α}
    (ht : IsGWord Γ t) {j : ℕ} (hj : j ≤ ctrlD Γ w) : blk Γ (w ++ b :: t) j = blk Γ w j := by
  rw [blk, blk, blocks_append_ctrl w hb ht, List.getD_append]
  rw [length_blocks]; omega

/-- Appending a control and a block `t` makes `t` the last block. -/
theorem blk_append_ctrl_last (w : List α) {b : α} (hb : b ∉ Γ) {t : List α}
    (ht : IsGWord Γ t) : blk Γ (w ++ b :: t) (ctrlD Γ w + 1) = t := by
  rw [blk, blocks_append_ctrl w hb ht, List.getD_append_right _ _ _ _ (by rw [length_blocks])]
  simp [length_blocks]

/-- `|w| = r + Σ_{j ≤ r} |w_j|`. -/
theorem length_eq_ctrlD_add_sum_blk (w : List α) :
    w.length = ctrlD Γ w + ∑ j ∈ range (ctrlD Γ w + 1), (blk Γ w j).length := by
  induction w using blocks_induction (Γ := Γ) with
  | h0 t ht => simp [ctrlD_of_forall_mem ht, blk, blocks_of_isGWord ht]
  | h1 w b t hb ht ih =>
    rw [ctrlD_append_ctrl w hb ht, sum_range_succ, blk_append_ctrl_last w hb ht,
      sum_congr rfl fun j hj => by
        rw [blk_append_ctrl_of_le w hb ht (Nat.lt_succ_iff.mp (mem_range.mp hj))]]
    simp; omega

omit [Fintype G] [DecidableEq G] in
/-- **(5.1)** If no block is long, `|f w| = 1 + r + Σ_j |w_j| ≤ Σ_j δ_j ≤ n − m`. -/
theorem five_one (hR : IsRegularCluster M Γ C G e φ s) (W : MinWitness M Γ C s S)
    (hshort : ∀ j ≤ ctrlD Γ W.w, (blk Γ W.w j).length < delta M Γ C (uRow M C [W.f]) j) :
    W.w.length + 1 ≤ Fintype.card σ - C.card := by
  have hu : uRow M C [W.f] ∈ DFA.zeroSum ℚ σ := uC_mem_zeroSum (M := M) (C := C) W.f
  obtain ⟨hsum, hle⟩ := four_three hR hu (ctrlD Γ W.w)
  have hlen := length_eq_ctrlD_add_sum_blk (Γ := Γ) W.w
  have h1 : ∑ j ∈ range (ctrlD Γ W.w + 1), ((blk Γ W.w j).length + 1) ≤
      ∑ j ∈ range (ctrlD Γ W.w + 1), delta M Γ C (uRow M C [W.f]) j :=
    Finset.sum_le_sum fun j hj => hshort j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [Finset.sum_add_distrib, Finset.sum_const, card_range, smul_eq_mul, mul_one] at h1
  omega

omit [DecidableEq α] [DecidableEq G] in
/-- **(5.2)** For `y` supported on `C` with zero sum: `Σ_{g ∈ G} y T_g 1_S^T = |S| Σ_c y_c = 0`. -/
theorem five_two (_hR : IsRegularCluster M Γ C G e φ s) (hS : S ⊆ C) {y : σ → ℚ}
    (hy : y ∈ RC C) : ∑ g : G, Pt e g y ⬝ᵥ indS S = 0 := by
  classical
  obtain ⟨hsupp, hsum⟩ := hy
  have hsumC : ∑ c : C, y c = 0 := by
    rw [← hsum, ← Finset.sum_subset (Finset.subset_univ C) (fun q _ hq => hsupp q hq)]
    exact (Finset.sum_coe_sort C y)
  simp only [dotProduct, indS, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun q _ hq => by simp [hq])]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hqC : q ∈ C := hS hq
  simp only [ite_eq_left hq, Pt_apply, dite_eq_left hqC]
  rw [← hsumC]
  refine Fintype.sum_equiv (((Equiv.inv G).trans (Equiv.mulLeft (e ⟨q, hqC⟩))).trans e.symm)
    _ _ fun g => ?_
  simp

/-- **§5.1** If no block is long, (5.2) contradicts the strict witness (3.10). -/
theorem short_case (hR : IsRegularCluster M Γ C G e φ s) (hS : S ⊆ C) (hNo : NoExt M Γ C s S)
    (W : MinWitness M Γ C s S)
    (hshort : ∀ j ≤ ctrlD Γ W.w, (blk Γ W.w j).length < delta M Γ C (uRow M C [W.f]) j) :
    False := by
  classical
  have hu : uRow M C [W.f] ∈ DFA.zeroSum ℚ σ := uC_mem_zeroSum (M := M) (C := C) W.f
  have hcard : Fintype.card G = C.card := by
    rw [← Fintype.card_coe C]; exact (Fintype.card_congr e).symm
  have hmn : C.card ≤ Fintype.card σ := Finset.card_le_univ _
  have h51 := five_one hR W hshort
  have hneg := (W.three_ten hR hS hNo).2
  -- `y = u P_w P_τ`, supported on `C` with zero sum
  set y := (uRow M C [W.f] ᵥ* M.wordMatrix ℚ W.w) ᵥ* M.wordMatrix ℚ W.τ with hydef
  have hy : y ∈ RC C := by
    refine vecMul_mem_RC_of_tail ?_ (hR.tail W.τ W.hτ.1 W.hτ.2)
    rw [DFA.mem_zeroSum, DFA.sum_vecMul_wordMatrix]
    exact DFA.mem_zeroSum.mp hu
  -- free representatives `ρ_g` with `|ρ_g| ≤ m − 1`, `ρ_1` empty
  choose ρ0 hρ0 using fun g : G => exists_short_gword hR.gen g
  let ρ : G → List α := fun g => if g = 1 then [] else ρ0 g
  have hρ : ∀ g, IsGWord Γ (ρ g) ∧ (ρ g).length + 1 ≤ Fintype.card G ∧ ((ρ g).map φ).prod = g := by
    intro g
    by_cases hg : g = 1
    · simp only [ρ, ite_eq_left hg]
      exact ⟨fun _ h => by simp at h, by have := Fintype.card_pos (α := G); simp; omega,
        by simp [hg]⟩
    · simp only [ρ, ite_eq_right hg]
      exact hρ0 g
  -- the summand of (5.2) is a pairing with the rotated tail `τ ρ_g = σ_g τ_g`
  have hτρ : ∀ g, IsGWord Γ (W.τ ++ ρ g) := fun g => isGWord_append W.hτ.1 (hρ g).1
  have hterm : ∀ g, Pt e g y ⬝ᵥ indS S = pair M C S W.f
      (W.w ++ (W.τ ++ ρ g).take (ρ g).length) ((W.τ ++ ρ g).drop (ρ g).length) := by
    intro g
    have h1 : y ᵥ* M.wordMatrix ℚ (ρ g) = Pt e g y := by
      rw [vecMul_gword_eq_Pt hR (hρ g).1 hy.1, (hρ g).2.2]
    rw [← h1]
    unfold pair
    rw [dotProduct_zS, hydef]
    simp only [Matrix.vecMul_vecMul, ← DFA.wordMatrix_append, List.append_assoc,
      List.take_append_drop]
  have hle : ∀ g, Pt e g y ⬝ᵥ indS S ≤ 0 := by
    intro g
    rw [hterm g]
    have hσ : IsGWord Γ ((W.τ ++ ρ g).take (ρ g).length) :=
      fun a ha => hτρ g a (List.mem_of_mem_take ha)
    have hτ' : (W.τ ++ ρ g).drop (ρ g).length ∈ tailSet Γ s :=
      ⟨fun a ha => hτρ g a (List.mem_of_mem_drop ha), by simp [W.hτ.2]⟩
    rw [three_four, W.three_seven hR hS hτ' (W.w ++ (W.τ ++ ρ g).take (ρ g).length) (by
      rw [ctrlD_append, ctrlD_of_forall_mem hσ, add_zero])]
    have hlen : (W.f :: (W.w ++ (W.τ ++ ρ g).take (ρ g).length)).length ≤ Fintype.card σ := by
      have := (hρ g).2.1
      simp only [List.length_cons, List.length_append, List.length_take]
      omega
    have h2 := hNo _ hτ' _ hlen
    have h3 : (nu M C ((W.τ ++ ρ g).drop (ρ g).length) S
        (W.f :: (W.w ++ (W.τ ++ ρ g).take (ρ g).length)) : ℚ) ≤ S.card := by exact_mod_cast h2
    linarith
  have h1 : Pt e 1 y ⬝ᵥ indS S = pair M C S W.f W.w W.τ := by
    have hρ1 : ρ 1 = [] := ite_eq_left rfl
    rw [hterm 1, hρ1]
    simp
  have hsum := five_two hR hS hy
  have hsplit := Finset.add_sum_erase (s := Finset.univ) (fun g => Pt e g y ⬝ᵥ indS S)
    (Finset.mem_univ (1 : G))
  have hrest : ∑ g ∈ Finset.univ.erase (1 : G), Pt e g y ⬝ᵥ indS S ≤ 0 :=
    Finset.sum_nonpos fun g _ => hle g
  linarith

variable (M Γ C s) in
/-- **(5.3), (5.4)** The marking `w = h ρ_0 B_1 ρ_1 ⋯ B_q ρ_q υ`, with `h = C_0 η_0` and
`B_i = C_i η_i`: `k_0 < ⋯ < k_q` are the long blocks, `w_{k_i} = η_i ρ_i` with `|η_i| = δ_{k_i}`,
`ctrl(C_0) = k_0`, `ctrl(C_i) = k_i − k_{i−1}`, `ctrl(υ) = r − k_q`. Indices `i > q` are
unused. -/
structure Slots (W : MinWitness M Γ C s S) where
  q : ℕ
  k : ℕ → ℕ
  Cw : ℕ → List α
  η : ℕ → List α
  ρ : ℕ → List α
  υ : List α
  k_strict : ∀ i < q, k i < k (i + 1)
  k_le : k q ≤ ctrlD Γ W.w
  long_iff : ∀ j ≤ ctrlD Γ W.w,
    (delta M Γ C (uRow M C [W.f]) j ≤ (blk Γ W.w j).length ↔ ∃ i ≤ q, k i = j)
  block : ∀ i ≤ q, blk Γ W.w (k i) = η i ++ ρ i
  η_free : ∀ i ≤ q, IsGWord Γ (η i)
  η_len : ∀ i ≤ q, (η i).length = delta M Γ C (uRow M C [W.f]) (k i)
  ctrl_C0 : ctrlD Γ (Cw 0) = k 0
  ctrl_C : ∀ i < q, ctrlD Γ (Cw (i + 1)) = k (i + 1) - k i
  ctrl_υ : ctrlD Γ υ = ctrlD Γ W.w - k q
  eq : W.w = (List.range (q + 1)).flatMap (fun i => Cw i ++ η i ++ ρ i) ++ υ

variable {W : MinWitness M Γ C s S}

/-- The word `h a_0 B_1 a_1 ⋯ B_q a_q υ` with the slots replaced by `a_0, …, a_q`. -/
def Slots.asm (D : Slots M Γ C s W) (a : ℕ → List α) : List α :=
  (List.range (D.q + 1)).flatMap (fun i => D.Cw i ++ D.η i ++ a i) ++ D.υ

/-- The prefix `h a_0 B_1 a_1 ⋯ B_i a_i`. -/
def Slots.pre (D : Slots M Γ C s W) (a : ℕ → List α) (i : ℕ) : List α :=
  (List.range (i + 1)).flatMap (fun j => D.Cw j ++ D.η j ++ a j)

/-- `F`, the number of fixed letters of `f w` (with `f`, without the tail). -/
def Slots.F (D : Slots M Γ C s W) : ℕ :=
  1 + ∑ i ∈ range (D.q + 1), ((D.Cw i).length + (D.η i).length) + D.υ.length

/-- **(5.9)** `N = n − F`. -/
def Slots.N (D : Slots M Γ C s W) : ℕ := Fintype.card σ - D.F

/-- A strictly increasing sequence: `k_i + (q − i) ≤ k_q`. -/
theorem strict_add_le {k : ℕ → ℕ} {q : ℕ} (hk : ∀ i < q, k i < k (i + 1)) :
    ∀ i ≤ q, k i + (q - i) ≤ k q := by
  intro i hi
  induction q with
  | zero => simp_all
  | succ q ih =>
    rcases Nat.lt_or_ge i (q + 1) with h | h
    · have := ih (fun j hj => hk j (by omega)) (by omega)
      have := hk q (by omega); omega
    · have : i = q + 1 := by omega
      subst this; simp

/-- The marking of §5.2 for any word `w` and any thresholds `d`. -/
theorem exists_marking (d : ℕ → ℕ) (w : List α)
    (hlong : ∃ j ≤ ctrlD Γ w, d j ≤ (blk Γ w j).length) :
    ∃ (q : ℕ) (k : ℕ → ℕ) (Cw η ρ : ℕ → List α) (υ : List α),
      (∀ i < q, k i < k (i + 1)) ∧ k q ≤ ctrlD Γ w ∧
      (∀ j ≤ ctrlD Γ w, (d j ≤ (blk Γ w j).length ↔ ∃ i ≤ q, k i = j)) ∧
      (∀ i ≤ q, blk Γ w (k i) = η i ++ ρ i) ∧ (∀ i ≤ q, IsGWord Γ (η i)) ∧
      (∀ i ≤ q, (η i).length = d (k i)) ∧ ctrlD Γ (Cw 0) = k 0 ∧
      (∀ i < q, ctrlD Γ (Cw (i + 1)) = k (i + 1) - k i) ∧
      ctrlD Γ υ = ctrlD Γ w - k q ∧
      w = (List.range (q + 1)).flatMap (fun i => Cw i ++ η i ++ ρ i) ++ υ := by
  induction w using blocks_induction (Γ := Γ) with
  | h0 t ht =>
    have h0 : ctrlD Γ t = 0 := ctrlD_of_forall_mem ht
    have hb : blk Γ t 0 = t := by simp [blk, blocks_of_isGWord ht]
    obtain ⟨j, hj, hd⟩ := hlong
    rw [h0] at hj; obtain rfl : j = 0 := by omega
    rw [hb] at hd
    refine ⟨0, fun _ => 0, fun _ => [], fun _ => t.take (d 0), fun _ => t.drop (d 0), [],
      by simp, by simp, ?_, ?_, ?_, ?_, ?_, by simp, ?_, ?_⟩
    · intro j hj; rw [h0] at hj; obtain rfl : j = 0 := by omega
      simp [hb, hd]
    · intro i _; simp [hb]
    · intro i _ c hc; exact ht c (List.mem_of_mem_take hc)
    · intro i _; simp; omega
    · rfl
    · simp [h0, ctrlD]
    · simp
  | h1 w b t hb ht ih =>
    have hc := ctrlD_append_ctrl w hb ht
    have hbl := fun j (hj : j ≤ ctrlD Γ w) => blk_append_ctrl_of_le w hb ht hj
    have hlast := blk_append_ctrl_last w hb ht
    set r := ctrlD Γ w
    by_cases hw : ∃ j ≤ r, d j ≤ (blk Γ w j).length
    · obtain ⟨q, k, Cw, η, ρ, υ, hks, hkq, hiff, hblk, hη, hηl, hC0, hC, hυ, heq⟩ := ih hw
      have hkle := strict_add_le hks
      by_cases hL : d (r + 1) ≤ t.length
      · refine ⟨q + 1, fun i => if i ≤ q then k i else r + 1,
          fun i => if i ≤ q then Cw i else υ ++ [b],
          fun i => if i ≤ q then η i else t.take (d (r + 1)),
          fun i => if i ≤ q then ρ i else t.drop (d (r + 1)), [], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_⟩
        · intro i hi
          by_cases h : i + 1 ≤ q
          · simp [h, show i ≤ q by omega, hks i h]
          · simp [h, show i ≤ q by omega]; have := hkle i (by omega); omega
        · simp [hc]
        · intro j hj
          rw [hc] at hj
          rcases Nat.lt_or_ge j (r + 1) with h | h
          · rw [hbl j (by omega), hiff j (by omega)]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, by simp [hi]⟩
            · rintro ⟨i, hi, hki⟩
              by_cases h' : i ≤ q
              · exact ⟨i, h', by simpa [h'] using hki⟩
              · simp [h'] at hki; omega
          · obtain rfl : j = r + 1 := by omega
            rw [hlast]; simp only [hL, true_iff]
            exact ⟨q + 1, le_rfl, by simp⟩
        · intro i hi
          by_cases h : i ≤ q
          · simp only [h, ite_true]; rw [hbl _ (by have := hkle i h; omega), hblk i h]
          · simp only [h, ite_false]; rw [hlast]; simp
        · intro i hi
          by_cases h : i ≤ q
          · simpa [h] using hη i h
          · simp only [h, ite_false]; exact fun c hc => ht c (List.mem_of_mem_take hc)
        · intro i hi
          by_cases h : i ≤ q
          · simpa [h] using hηl i h
          · simp [h]; omega
        · simpa using hC0
        · intro i hi
          by_cases h : i + 1 ≤ q
          · simpa [h, show i ≤ q by omega] using hC i h
          · obtain rfl : i = q := by omega
            simp [ctrlD_append, hυ, ctrlD, hb]; omega
        · simp [ctrlD, hc]
        · rw [List.range_succ, List.flatMap_append, heq, List.append_assoc,
            List.flatMap_congr (l := List.range (q + 1))
              (g := fun i => (if i ≤ q then Cw i else υ ++ [b]) ++
                (if i ≤ q then η i else t.take (d (r + 1))) ++
                (if i ≤ q then ρ i else t.drop (d (r + 1))))
              (fun i hi => by
                have : i ≤ q := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
                simp [this])]
          simp
      · refine ⟨q, k, Cw, η, ρ, υ ++ b :: t, hks, by omega, ?_, ?_, hη, hηl, hC0, hC, ?_, ?_⟩
        · intro j hj
          rw [hc] at hj
          rcases Nat.lt_or_ge j (r + 1) with h | h
          · rw [hbl j (by omega), hiff j (by omega)]
          · obtain rfl : j = r + 1 := by omega
            rw [hlast]; simp only [hL, false_iff, not_exists, not_and]
            intro i hi; have := hkle i hi; omega
        · intro i hi; rw [hbl _ (by have := hkle i hi; omega), hblk i hi]
        · rw [ctrlD_append, ctrlD, ite_eq_right hb, ctrlD_of_forall_mem ht, hυ, hc]; omega
        · rw [heq]; simp
    · have hL : d (r + 1) ≤ t.length := by
        obtain ⟨j, hj, hd⟩ := hlong
        rw [hc] at hj
        rcases Nat.lt_or_ge j (r + 1) with h | h
        · exact absurd ⟨j, by omega, hbl j (by omega) ▸ hd⟩ hw
        · obtain rfl : j = r + 1 := by omega
          rwa [hlast] at hd
      refine ⟨0, fun _ => r + 1, fun _ => w ++ [b], fun _ => t.take (d (r + 1)),
        fun _ => t.drop (d (r + 1)), [], by simp, by simp [hc], ?_, ?_, ?_, ?_, ?_, by simp,
        by simp [ctrlD, hc], ?_⟩
      · intro j hj
        rw [hc] at hj
        rcases Nat.lt_or_ge j (r + 1) with h | h
        · rw [hbl j (by omega)]
          constructor
          · intro hd; exact absurd ⟨j, by omega, hd⟩ hw
          · rintro ⟨i, _, hi⟩; simp only at hi; omega
        · obtain rfl : j = r + 1 := by omega
          rw [hlast]; simp [hL]
      · intro i _; rw [hlast]; simp
      · intro i _ c hc; exact ht c (List.mem_of_mem_take hc)
      · intro i _; simp; omega
      · simp [ctrlD_append, ctrlD, hb]; rfl
      · simp

/-- Controls of a concatenation over `range (q + 1)`. -/
theorem ctrlD_flatMap_range (f : ℕ → List α) (q : ℕ) :
    ctrlD Γ ((List.range (q + 1)).flatMap f) = ∑ i ∈ range (q + 1), ctrlD Γ (f i) := by
  induction q with
  | zero => simp
  | succ q ih => rw [List.range_succ, List.flatMap_append, ctrlD_append, ih,
      sum_range_succ (n := q + 1)]; simp

/-- Every long-block index is at most `r`. -/
theorem Slots.k_le_ctrl (D : Slots M Γ C s W) : ∀ i ≤ D.q, D.k i ≤ ctrlD Γ W.w := fun i hi => by
  have := strict_add_le D.k_strict i hi; have := D.k_le; omega

/-- A sum over the blocks of a function vanishing on short blocks is a sum over the slots. -/
theorem Slots.sum_long (D : Slots M Γ C s W) (g : ℕ → ℕ)
    (hg : ∀ j ≤ ctrlD Γ W.w, (blk Γ W.w j).length < delta M Γ C (uRow M C [W.f]) j → g j = 0) :
    ∑ j ∈ range (ctrlD Γ W.w + 1), g j = ∑ i ∈ range (D.q + 1), g (D.k i) := by
  have hinj : Set.InjOn D.k (range (D.q + 1) : Set ℕ) := by
    intro i hi i' hi' h
    simp only [coe_range, Set.mem_Iio] at hi hi'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := strict_add_le (fun j hj => D.k_strict j (by omega)) (q := i') i (by omega)
      omega
    · have := strict_add_le (fun j hj => D.k_strict j (by omega)) (q := i) i' (by omega)
      omega
  rw [← sum_image (fun i hi i' hi' h => hinj hi hi' h)]
  symm
  apply sum_subset
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (D.k_le_ctrl i (Nat.lt_succ_iff.mp (mem_range.mp hi))))
  · intro j hj hj'
    have hjr := Nat.lt_succ_iff.mp (mem_range.mp hj)
    apply hg j hjr
    by_contra hlong
    obtain ⟨i, hi, rfl⟩ := (D.long_iff j hjr).mp (not_lt.mp hlong)
    exact hj' (mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)

/-- **(5.3), (5.4)** If some block is long, the marking exists. -/
theorem exists_slots (W : MinWitness M Γ C s S)
    (hlong : ∃ j ≤ ctrlD Γ W.w, delta M Γ C (uRow M C [W.f]) j ≤ (blk Γ W.w j).length) :
    Nonempty (Slots M Γ C s W) := by
  obtain ⟨q, k, Cw, η, ρ, υ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_marking (delta M Γ C (uRow M C [W.f])) W.w hlong
  exact ⟨⟨q, k, Cw, η, ρ, υ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

omit [Fintype G] [DecidableEq G] in
/-- **(5.5)** `u P_h ∈ L_{k_0−1} + (V ∩ L_{k_0})`. -/
theorem five_five (hR : IsRegularCluster M Γ C G e φ s) (D : Slots M Γ C s W) :
    uRow M C [W.f] ᵥ* M.wordMatrix ℚ (D.Cw 0 ++ D.η 0) ∈
      OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k 0) ⊔
        (RC C ⊓ Lv M Γ (uRow M C [W.f]) (D.k 0)) := by
  have hu : uRow M C [W.f] ∈ DFA.zeroSum ℚ σ := uC_mem_zeroSum (M := M) (C := C) W.f
  have h0 : uRow M C [W.f] ∈ Lv M Γ (uRow M C [W.f]) 0 :=
    Submodule.subset_span ⟨[], by simp [ctrlD], by simp⟩
  have h1 := four_five 0 h0 (D.Cw 0)
  rw [D.ctrl_C0, zero_add] at h1
  rw [DFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
  exact lemma_4_1 hR hu (D.k 0) h1 (D.η_free 0 (Nat.zero_le _)) (D.η_len 0 (Nat.zero_le _)).ge

omit [Fintype G] [DecidableEq G] in
/-- **(5.6)** `L_{k_{i−1}} P_{B_i} ⊆ L_{k_i−1} + (V ∩ L_{k_i})` for `1 ≤ i ≤ q`
(here `i + 1`, `i < q`). -/
theorem five_six (hR : IsRegularCluster M Γ C G e φ s) (D : Slots M Γ C s W) {i : ℕ}
    (hi : i < D.q) {y : σ → ℚ} (hy : y ∈ Lv M Γ (uRow M C [W.f]) (D.k i)) :
    y ᵥ* M.wordMatrix ℚ (D.Cw (i + 1) ++ D.η (i + 1)) ∈
      OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1)) ⊔
        (RC C ⊓ Lv M Γ (uRow M C [W.f]) (D.k (i + 1))) := by
  have hu : uRow M C [W.f] ∈ DFA.zeroSum ℚ σ := uC_mem_zeroSum (M := M) (C := C) W.f
  have h1 := four_five (D.k i) hy (D.Cw (i + 1))
  have hk := D.k_strict i hi
  rw [D.ctrl_C i hi, show D.k i + (D.k (i + 1) - D.k i) = D.k (i + 1) by omega] at h1
  rw [DFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
  exact lemma_4_1 hR hu (D.k (i + 1)) h1 (D.η_free (i + 1) hi) (D.η_len (i + 1) hi).ge

/-- **(5.7)** `F = 1 + |h| + Σ |B_i| + |υ| = 1 + r + Σ_{j=0}^r min(|w_j|, δ_j)`. -/
theorem five_seven (D : Slots M Γ C s W) :
    D.F = 1 + ctrlD Γ W.w +
      ∑ j ∈ range (ctrlD Γ W.w + 1),
        min (blk Γ W.w j).length (delta M Γ C (uRow M C [W.f]) j) := by
  have hfl : ∀ (f : ℕ → List α) (q : ℕ),
      ((List.range (q + 1)).flatMap f).length = ∑ i ∈ range (q + 1), (f i).length := by
    intro f q
    induction q with
    | zero => simp
    | succ q ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih,
        sum_range_succ (n := q + 1)]; simp
  have hw := congrArg List.length D.eq
  rw [List.length_append, hfl] at hw
  simp only [List.length_append] at hw
  have hb := length_eq_ctrlD_add_sum_blk (Γ := Γ) W.w
  have hρ := D.sum_long (fun j => (blk Γ W.w j).length -
      min (blk Γ W.w j).length (delta M Γ C (uRow M C [W.f]) j))
    (fun j _ h => by simp [min_eq_left h.le])
  have hρ' : ∑ j ∈ range (ctrlD Γ W.w + 1), ((blk Γ W.w j).length -
      min (blk Γ W.w j).length (delta M Γ C (uRow M C [W.f]) j)) =
      ∑ i ∈ range (D.q + 1), (D.ρ i).length := by
    rw [hρ]
    refine sum_congr rfl fun i hi => ?_
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [D.block i hi', List.length_append, ← D.η_len i hi',
      Nat.min_eq_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hsplit : ∑ j ∈ range (ctrlD Γ W.w + 1), (blk Γ W.w j).length =
      ∑ j ∈ range (ctrlD Γ W.w + 1),
        min (blk Γ W.w j).length (delta M Γ C (uRow M C [W.f]) j) +
      ∑ j ∈ range (ctrlD Γ W.w + 1), ((blk Γ W.w j).length -
        min (blk Γ W.w j).length (delta M Γ C (uRow M C [W.f]) j)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => (Nat.add_sub_of_le (min_le_left _ _)).symm
  rw [Slots.F, sum_add_distrib] at *
  rw [sum_add_distrib] at hw
  omega

omit [Fintype G] [DecidableEq G] in
/-- **(5.8)** `F ≤ 1 + q + Σ_j δ_j ≤ 1 + q + n − m`. -/
theorem five_eight (hR : IsRegularCluster M Γ C G e φ s) (D : Slots M Γ C s W) :
    D.F ≤ 1 + D.q + (Fintype.card σ - C.card) := by
  have h7 := five_seven D
  obtain ⟨hsum, hle⟩ := four_three hR (uC_mem_zeroSum (M := M) (C := C) W.f) (ctrlD Γ W.w)
  have hcnt := D.sum_long (fun j =>
      if delta M Γ C (uRow M C [W.f]) j ≤ (blk Γ W.w j).length then 1 else 0)
    (fun j _ h => by simp [not_le.mpr h])
  have hcnt' : (∑ j ∈ range (ctrlD Γ W.w + 1),
      if delta M Γ C (uRow M C [W.f]) j ≤ (blk Γ W.w j).length then 1 else 0) = D.q + 1 := by
    rw [hcnt, sum_congr rfl fun i hi => by
      rw [ite_eq_left ((D.long_iff _ (D.k_le_ctrl i (Nat.lt_succ_iff.mp (mem_range.mp hi)))).mpr
        ⟨i, Nat.lt_succ_iff.mp (mem_range.mp hi), rfl⟩)]]
    simp
  have hpt : ∑ j ∈ range (ctrlD Γ W.w + 1),
      (min (blk Γ W.w j).length (delta M Γ C (uRow M C [W.f]) j) + 1) ≤
      ∑ j ∈ range (ctrlD Γ W.w + 1), (delta M Γ C (uRow M C [W.f]) j +
        if delta M Γ C (uRow M C [W.f]) j ≤ (blk Γ W.w j).length then 1 else 0) := by
    apply sum_le_sum
    intro j _
    split_ifs with h
    · simp [min_eq_right h]
    · simp; omega
  rw [sum_add_distrib, sum_add_distrib, hcnt'] at hpt
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at hpt
  change ∑ j ∈ range (ctrlD Γ W.w + 1), delta M Γ C (uC M C W.f) j = _ at hsum
  change _ ≤ ∑ j ∈ range (ctrlD Γ W.w + 1), delta M Γ C (uC M C W.f) j + _ at hpt
  omega

omit [DecidableEq α] in
/-- `|flatMap f [0, …, q]| = Σ_{i ≤ q} |f i|`. -/
theorem length_flatMap_range (f : ℕ → List α) (q : ℕ) :
    ((List.range (q + 1)).flatMap f).length = ∑ i ∈ range (q + 1), (f i).length := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      Finset.sum_range_succ _ (q + 1)]
    simp

omit [Fintype G] [DecidableEq G] in
/-- **(5.10)** `N ≥ 1`, `N ≥ m − 1 − q` and `Σ_i |ρ_i| = |f w| − F ≤ N − 1`. -/
theorem five_ten (hR : IsRegularCluster M Γ C G e φ s) (D : Slots M Γ C s W) :
    1 ≤ D.N ∧ C.card ≤ D.N + D.q + 1 ∧ ∑ i ∈ range (D.q + 1), (D.ρ i).length + 1 ≤ D.N := by
  have h58 := five_eight hR D
  have h39 := W.three_nine hR
  have hw : W.w.length = D.F - 1 + ∑ i ∈ range (D.q + 1), (D.ρ i).length := by
    have := congrArg List.length D.eq
    rw [List.length_append, length_flatMap_range] at this
    simp only [List.length_append] at this
    rw [Finset.sum_add_distrib] at this
    unfold Slots.F
    omega
  have hmn : C.card ≤ Fintype.card σ := Finset.card_le_univ _
  have hF : 1 ≤ D.F := by unfold Slots.F; omega
  unfold Slots.N
  omega

/-- **§5.3** Replacing the slots: `|f · asm(a)| = F + Σ_i |a_i|`. -/
theorem Slots.length_asm (D : Slots M Γ C s W) (a : ℕ → List α) :
    (W.f :: D.asm a).length = D.F + ∑ i ∈ range (D.q + 1), (a i).length := by
  rw [List.length_cons, Slots.asm, List.length_append, length_flatMap_range, Slots.F]
  simp only [List.length_append, sum_add_distrib]
  omega

/-- **§6.5** Every word `asm(a)` with free slots has exactly `r` controls. -/
theorem Slots.ctrl_asm (D : Slots M Γ C s W) {a : ℕ → List α}
    (ha : ∀ i ≤ D.q, IsGWord Γ (a i)) : ctrlD Γ (D.asm a) = ctrlD Γ W.w := by
  rw [Slots.asm, ctrlD_append, ctrlD_flatMap_range, sum_congr rfl fun i hi => by
    rw [ctrlD_append, ctrlD_append,
      ctrlD_of_forall_mem (D.η_free i (Nat.lt_succ_iff.mp (mem_range.mp hi))),
      ctrlD_of_forall_mem (ha i (Nat.lt_succ_iff.mp (mem_range.mp hi))), add_zero, add_zero],
    D.ctrl_υ]
  have htel : ∀ p ≤ D.q, ∑ i ∈ range (p + 1), ctrlD Γ (D.Cw i) = D.k p := by
    intro p hp
    induction p with
    | zero => simp [D.ctrl_C0]
    | succ p ih =>
      rw [sum_range_succ, ih (by omega), D.ctrl_C p (by omega)]
      have := D.k_strict p (by omega); omega
  rw [htel D.q le_rfl]
  have := D.k_le; omega

/-- The original slots reassemble `w`. -/
theorem Slots.asm_ρ (D : Slots M Γ C s W) : D.asm D.ρ = W.w := D.eq.symm

/-- The slots `ρ_i` are free words. -/
theorem Slots.ρ_free (D : Slots M Γ C s W) : ∀ i ≤ D.q, IsGWord Γ (D.ρ i) := by
  intro i hi c hc
  apply blk_isGWord W.w (D.k i)
  rw [D.block i hi]
  exact List.mem_append_right _ hc

end Slots

/-! ## §6. A relation among the free slots -/

section Relation

variable (M Γ C) in
/-- `V ∩ L_k`. -/
def VL (u : σ → ℚ) (k : ℕ) : Submodule ℚ (σ → ℚ) := RC C ⊓ Lv M Γ u k

variable (M Γ C) in
/-- `V ∩ L_{k−1}`. -/
def VLm (u : σ → ℚ) (k : ℕ) : Submodule ℚ (σ → ℚ) := RC C ⊓ OneCluster.Lm (Lv M Γ u) k

variable (M Γ C) in
/-- **(6.1)** `E = (V ∩ L_k)/(V ∩ L_{k−1})`; `E_i = Equo (k_i)`. -/
abbrev Equo (u : σ → ℚ) (k : ℕ) : Type _ :=
  VL M Γ C u k ⧸ (VLm M Γ C u k).comap (VL M Γ C u k).subtype

/-- The class of a row of `V ∩ L_k` in `E`. -/
abbrev mkE (u : σ → ℚ) (k : ℕ) (y : VL M Γ C u k) : Equo M Γ C u k := Submodule.Quotient.mk y

/-- **(6.1)** `E_i ≅ (L_{k_i−1} + (V ∩ L_{k_i}))/L_{k_i−1}`. -/
theorem six_one (u : σ → ℚ) (k : ℕ) :
    Nonempty (Equo M Γ C u k ≃ₗ[ℚ]
      ((OneCluster.Lm (Lv M Γ u) k ⊔ VL M Γ C u k : Submodule ℚ (σ → ℚ)) ⧸
        (OneCluster.Lm (Lv M Γ u) k).comap
          (OneCluster.Lm (Lv M Γ u) k ⊔ VL M Γ C u k).subtype)) := by
  have hmono : ∀ i, Lv M Γ u i ≤ Lv M Γ u (i + 1) := fun i =>
    Submodule.span_mono fun _ ⟨v, hv, h⟩ => ⟨v, by omega, h⟩
  have hle : OneCluster.Lm (Lv M Γ u) k ≤ Lv M Γ u k := OneCluster.Lm_le hmono k
  have h : VLm M Γ C u k = VL M Γ C u k ⊓ OneCluster.Lm (Lv M Γ u) k := by
    simp only [VLm, VL]
    rw [inf_assoc, inf_eq_right.mpr hle]
  change Nonempty ((VL M Γ C u k ⧸ (VLm M Γ C u k).comap (VL M Γ C u k).subtype) ≃ₗ[ℚ] _)
  rw [h, sup_comm]
  exact ⟨LinearMap.quotientInfEquivSupQuotient _ _⟩

omit [DecidableEq G] in
/-- **§6.1** `V ∩ L_j` is invariant under every `T_g`. -/
theorem VL_Pt (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (k : ℕ) (g : G) :
    VL M Γ C u k ≤ (VL M Γ C u k).comap (Pt e g) ∧
      VLm M Γ C u k ≤ (VLm M Γ C u k).comap (Pt e g) := by
  obtain ⟨ρ, hρ, -, hρg⟩ := exists_short_gword hR.gen g
  have key : ∀ k', ∀ y ∈ RC C ⊓ Lv M Γ u k', Pt e g y ∈ RC C ⊓ Lv M Γ u k' := by
    intro k' y hy
    rw [Submodule.mem_inf] at hy ⊢
    rw [← hρg, ← vecMul_gword_eq_Pt hR hρ hy.1.1]
    refine ⟨vecMul_mem_RC_of_gword hR.isGammaPerm hy.1 hρ, ?_⟩
    have := four_five k' hy.2 ρ
    rwa [Cerny.Core.ctrlD_of_forall_mem hρ, add_zero] at this
  refine ⟨fun y hy => key k y hy, fun y hy => ?_⟩
  cases k with
  | zero =>
    have h0 : y = 0 := by
      have := (Submodule.mem_inf.mp hy).2
      rwa [OneCluster.Lm, Submodule.mem_bot] at this
    rw [Submodule.mem_comap, h0, map_zero]
    exact Submodule.zero_mem _
  | succ k => exact key k y hy

omit [Fintype G] [DecidableEq G] in
/-- **§6.1** `V ∩ L_j` is invariant under `A = Σ_{a ∈ Γ} P_a`. -/
theorem VL_A (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (k : ℕ) :
    VL M Γ C u k ≤ (VL M Γ C u k).comap (Aop M Γ) ∧
      VLm M Γ C u k ≤ (VLm M Γ C u k).comap (Aop M Γ) := by
  have key : ∀ k', ∀ y ∈ RC C ⊓ Lv M Γ u k', Aop M Γ y ∈ RC C ⊓ Lv M Γ u k' := by
    intro k' y hy
    rw [Aop_apply]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [Submodule.mem_inf] at hy ⊢
    refine ⟨RC_Tb hR.isGammaPerm ha hy.1, ?_⟩
    have := four_five k' hy.2 [a]
    simpa [Cerny.Core.ctrlD, ha, OneCluster.Tb] using this
  refine ⟨fun y hy => key k y hy, fun y hy => ?_⟩
  cases k with
  | zero =>
    have h0 : y = 0 := by
      have := (Submodule.mem_inf.mp hy).2
      rwa [OneCluster.Lm, Submodule.mem_bot] at this
    rw [Submodule.mem_comap, h0, map_zero]
    exact Submodule.zero_mem _
  | succ k => exact key k y hy

/-- The operator `T_g^{(i)}` induced by `T_g` on `E`. -/
noncomputable def Tq (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (k : ℕ) (g : G) :
    Module.End ℚ (Equo M Γ C u k) :=
  ((VLm M Γ C u k).comap (VL M Γ C u k).subtype).mapQ _
    (OneCluster.res (Pt e g) (VL M Γ C u k) (VL_Pt hR u k g).1)
    (OneCluster.comap_subtype_stable (Pt e g) (VL_Pt hR u k g).2 (VL_Pt hR u k g).1)

/-- The operator `A_i` induced by `A` on `E`. -/
noncomputable def Aq (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (k : ℕ) :
    Module.End ℚ (Equo M Γ C u k) :=
  ((VLm M Γ C u k).comap (VL M Γ C u k).subtype).mapQ _
    (OneCluster.res (Aop M Γ) (VL M Γ C u k) (VL_A hR u k).1)
    (OneCluster.comap_subtype_stable (Aop M Γ) (VL_A hR u k).2 (VL_A hR u k).1)

/-- `g_i` for `i ≤ q` from a tuple `g : Fin (q + 1) → G`, and `1` beyond. -/
def gext {q : ℕ} (g : Fin (q + 1) → G) (i : ℕ) : G := if h : i < q + 1 then g ⟨i, h⟩ else 1

variable {S : Finset σ} {W : MinWitness M Γ C s S}

/-- `L_{a−1} P_z ⊆ L_{b−1}` when `a + ctrl(z) ≤ b`: (4.5) one level down. -/
theorem Lm_vecMul {u : σ → ℚ} {a b : ℕ} {y : σ → ℚ} (hy : y ∈ OneCluster.Lm (Lv M Γ u) a)
    (z : List α) (hab : a + ctrlD Γ z ≤ b) :
    y ᵥ* M.wordMatrix ℚ z ∈ OneCluster.Lm (Lv M Γ u) b := by
  rcases a with _ | a
  · rw [OneCluster.Lm, Submodule.mem_bot] at hy
    rw [hy, Matrix.zero_vecMul]
    exact Submodule.zero_mem _
  · rcases b with _ | b
    · omega
    · have h := four_five a hy z
      refine Submodule.span_mono ?_ h
      rintro x ⟨v, hv, hx⟩
      exact ⟨v, by omega, hx⟩

omit [Fintype σ] [DecidableEq σ] in
/-- **(6.1)**, the second isomorphism theorem in the form used: `[v] ↦ [v]` is an isomorphism
`V'/(R ∩ L) → (V' + L)/L` when `V' ≤ R`. -/
theorem exists_quot_equiv (R L V : Submodule ℚ (σ → ℚ)) (hV : V ≤ R) :
    ∃ ψ : (V ⧸ (R ⊓ L).comap V.subtype) ≃ₗ[ℚ]
        ((V ⊔ L : Submodule ℚ (σ → ℚ)) ⧸ L.comap (V ⊔ L).subtype),
      ∀ v : V, ψ (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk ⟨v, Submodule.mem_sup_left v.2⟩ := by
  have hc : (R ⊓ L).comap V.subtype = V.comap V.subtype ⊓ L.comap V.subtype := by
    ext x
    simp only [Submodule.mem_comap, Submodule.mem_inf, Submodule.coe_subtype]
    exact ⟨fun h => ⟨x.2, h.2⟩, fun h => ⟨hV x.2, h.2⟩⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ hc).trans (LinearMap.quotientInfEquivSupQuotient V L),
    fun v => ?_⟩
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotientInfEquivSupQuotient_apply_mk]
  rfl

omit [Fintype G] [DecidableEq G] in
/-- **§6.1** The bundle map `D_i : E_{i−1} → E_i`: `[y] D_i = [v]` whenever `y P_{B_i} = e + v`
with `e ∈ L_{k_i−1}`, `v ∈ V ∩ L_{k_i}` (here `i + 1`, `i < q`). -/
theorem exists_D (hR : IsRegularCluster M Γ C G e φ s) (D : Slots M Γ C s W) (i : ℕ) :
    ∃ Dm : Equo M Γ C (uRow M C [W.f]) (D.k i) →ₗ[ℚ]
        Equo M Γ C (uRow M C [W.f]) (D.k (i + 1)),
      i < D.q → ∀ (y : VL M Γ C (uRow M C [W.f]) (D.k i)) (x : σ → ℚ)
        (v : VL M Γ C (uRow M C [W.f]) (D.k (i + 1))),
        x ∈ OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1)) →
        (y : σ → ℚ) ᵥ* M.wordMatrix ℚ (D.Cw (i + 1) ++ D.η (i + 1)) = x + v →
        Dm (mkE _ _ y) = mkE _ _ v := by
  by_cases hi : i < D.q
  swap
  · exact ⟨0, fun h => absurd h hi⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Equo M Γ C (uRow M C [W.f]) (D.k (i + 1)) ≃ₗ[ℚ]
      ((VL M Γ C (uRow M C [W.f]) (D.k (i + 1)) ⊔
        OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1)) : Submodule ℚ (σ → ℚ)) ⧸
        (OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1))).comap
          (VL M Γ C (uRow M C [W.f]) (D.k (i + 1)) ⊔
            OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1))).subtype),
      ∀ v : VL M Γ C (uRow M C [W.f]) (D.k (i + 1)), ψ (mkE _ _ v) =
        Submodule.Quotient.mk (⟨v, Submodule.mem_sup_left v.2⟩ :
          (VL M Γ C (uRow M C [W.f]) (D.k (i + 1)) ⊔
            OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1)) : Submodule ℚ (σ → ℚ))) :=
    exists_quot_equiv (RC C) (OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1)))
      (VL M Γ C (uRow M C [W.f]) (D.k (i + 1))) inf_le_left
  let Bm : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) :=
    Matrix.vecMulLinear (M.wordMatrix ℚ (D.Cw (i + 1) ++ D.η (i + 1)))
  have hmem : ∀ y : VL M Γ C (uRow M C [W.f]) (D.k i),
      (Bm ∘ₗ (VL M Γ C (uRow M C [W.f]) (D.k i)).subtype) y ∈
        VL M Γ C (uRow M C [W.f]) (D.k (i + 1)) ⊔
          OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1)) := by
    intro y
    rw [sup_comm]
    exact five_six hR D hi (Submodule.mem_inf.mp y.2).2
  let φ0 := (Submodule.mkQ ((OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1))).comap
    (VL M Γ C (uRow M C [W.f]) (D.k (i + 1)) ⊔
      OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1))).subtype)) ∘ₗ
    (LinearMap.codRestrict _ _ hmem)
  have hker : (VLm M Γ C (uRow M C [W.f]) (D.k i)).comap
      (VL M Γ C (uRow M C [W.f]) (D.k i)).subtype ≤ LinearMap.ker φ0 := by
    intro y hy
    rw [LinearMap.mem_ker]
    simp only [φ0, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.codRestrict_apply]
    have hk := D.k_strict i hi
    exact Lm_vecMul (Submodule.mem_inf.mp hy).2 _ (by
      rw [ctrlD_append, D.ctrl_C i hi, ctrlD_of_forall_mem (D.η_free (i + 1) hi)]; omega)
  refine ⟨ψ.symm.toLinearMap ∘ₗ (Submodule.liftQ _ φ0 hker), fun _ y x v hx hyv => ?_⟩
  rw [LinearMap.comp_apply, mkE, Submodule.liftQ_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_eq, hψ]
  simp only [φ0, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
  apply (Submodule.Quotient.eq _).mpr
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
    LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply, Bm,
    Matrix.coe_vecMulLinear]
  rw [hyv, add_sub_cancel_right]
  exact hx

omit [Fintype G] [DecidableEq G] in
/-- **§6.1** The initial class `α ∈ E_0`: `u P_h = e + v`, `e ∈ L_{k_0−1}`, `α = [v]`. -/
theorem exists_alpha (hR : IsRegularCluster M Γ C G e φ s) (D : Slots M Γ C s W) :
    ∃ (x : σ → ℚ) (v : VL M Γ C (uRow M C [W.f]) (D.k 0)),
      x ∈ OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k 0) ∧
        uRow M C [W.f] ᵥ* M.wordMatrix ℚ (D.Cw 0 ++ D.η 0) = x + v := by
  obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.mp (five_five hR D)
  exact ⟨x, ⟨z, hz⟩, hx, hxz.symm⟩

/-- **§6.1** The final functional `λ : E_q → ℚ`, `[y] ↦ y P_υ x_τ`, well defined by (4.7). -/
theorem exists_lambda (D : Slots M Γ C s W) :
    ∃ lam : Module.Dual ℚ (Equo M Γ C (uRow M C [W.f]) (D.k D.q)),
      ∀ y : VL M Γ C (uRow M C [W.f]) (D.k D.q),
        lam (mkE _ _ y) = ((y : σ → ℚ) ᵥ* M.wordMatrix ℚ D.υ) ⬝ᵥ zS M W.τ S := by
  let f0 : VL M Γ C (uRow M C [W.f]) (D.k D.q) →ₗ[ℚ] ℚ :=
    { toFun := fun y => ((y : σ → ℚ) ᵥ* M.wordMatrix ℚ D.υ) ⬝ᵥ zS M W.τ S
      map_add' := by intro a b; simp [Matrix.add_vecMul, add_dotProduct]
      map_smul' := by intro c a; simp [Matrix.smul_vecMul, smul_dotProduct] }
  refine ⟨((VLm M Γ C (uRow M C [W.f]) (D.k D.q)).comap
    (VL M Γ C (uRow M C [W.f]) (D.k D.q)).subtype).liftQ f0 ?_, fun y => rfl⟩
  intro y hy
  rw [Submodule.mem_comap] at hy
  rw [LinearMap.mem_ker]
  exact four_seven W D.k_le (Submodule.mem_inf.mp hy).2 (by rw [D.ctrl_υ]) W.hτ

omit [DecidableEq G] in
/-- **(6.3)** After the `i`-th free slot, `u P_{h a_0 B_1 a_1 ⋯ B_i a_i} = e_i + v_i` with
`e_i ∈ L_{k_i−1}`, `v_i ∈ V ∩ L_{k_i}` and `[v_i] = α T_{g_0}^{(0)} D_1 ⋯ D_i T_{g_i}^{(i)}`. -/
theorem six_three (hR : IsRegularCluster M Γ C G e φ s) (D : Slots M Γ C s W)
    (Dm : ∀ i, Equo M Γ C (uRow M C [W.f]) (D.k i) →ₗ[ℚ]
      Equo M Γ C (uRow M C [W.f]) (D.k (i + 1)))
    (hDm : ∀ i < D.q, ∀ (y : VL M Γ C (uRow M C [W.f]) (D.k i)) (x : σ → ℚ)
        (v : VL M Γ C (uRow M C [W.f]) (D.k (i + 1))),
        x ∈ OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1)) →
        (y : σ → ℚ) ᵥ* M.wordMatrix ℚ (D.Cw (i + 1) ++ D.η (i + 1)) = x + v →
        Dm i (mkE _ _ y) = mkE _ _ v)
    (x0 : σ → ℚ) (v0 : VL M Γ C (uRow M C [W.f]) (D.k 0))
    (hx0 : x0 ∈ OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k 0))
    (h0 : uRow M C [W.f] ᵥ* M.wordMatrix ℚ (D.Cw 0 ++ D.η 0) = x0 + v0)
    {a : ℕ → List α} (ha : ∀ i ≤ D.q, IsGWord Γ (a i)) :
    ∀ i ≤ D.q, ∃ (x : σ → ℚ) (v : VL M Γ C (uRow M C [W.f]) (D.k i)),
      x ∈ OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k i) ∧
      uRow M C [W.f] ᵥ* M.wordMatrix ℚ (D.pre a i) = x + v ∧
      mkE _ _ v = chainVec (E := fun i => Equo M Γ C (uRow M C [W.f]) (D.k i))
        (fun i => Tq hR _ (D.k i) (gext (fun j : Fin (D.q + 1) => ((a j).map φ).prod) i))
        Dm (mkE _ _ v0) i := by
  have hsupp : ∀ {k : ℕ} (y : VL M Γ C (uRow M C [W.f]) k), ∀ q, q ∉ C → (y : σ → ℚ) q = 0 :=
    fun y q hq => (Submodule.mem_inf.mp y.2).1.1 q hq
  have hg : ∀ i ≤ D.q,
      gext (fun j : Fin (D.q + 1) => ((a j).map φ).prod) i = ((a i).map φ).prod := by
    intro i hi
    simp [gext, Nat.lt_succ_of_le hi]
  intro i hi
  induction i with
  | zero =>
    have hpre : D.pre a 0 = (D.Cw 0 ++ D.η 0) ++ a 0 := by simp [Slots.pre]
    refine ⟨x0 ᵥ* M.wordMatrix ℚ (a 0),
      ⟨Pt e (((a 0).map φ).prod) v0, (VL_Pt hR _ _ _).1 v0.2⟩, ?_, ?_, ?_⟩
    · exact Lm_vecMul hx0 _ (by rw [ctrlD_of_forall_mem (ha 0 hi)]; omega)
    · rw [hpre, DFA.wordMatrix_append, ← Matrix.vecMul_vecMul, h0, Matrix.add_vecMul,
        vecMul_gword_eq_Pt hR (ha 0 hi) (hsupp v0)]
    · show _ = Tq hR _ (D.k 0) (gext _ 0) (mkE _ _ v0)
      rw [hg 0 hi]
      rfl
  | succ i ih =>
    obtain ⟨x, v, hx, hxv, hcv⟩ := ih (by omega)
    have hiq : i < D.q := by omega
    obtain ⟨x', hx', v', hv', hxv'⟩ :=
      Submodule.mem_sup.mp (five_six hR D hiq (Submodule.mem_inf.mp v.2).2)
    have hD := hDm i hiq v x' ⟨v', hv'⟩ hx' hxv'.symm
    have hk := D.k_strict i hiq
    have hpre : D.pre a (i + 1) = D.pre a i ++ (D.Cw (i + 1) ++ D.η (i + 1)) ++ a (i + 1) := by
      simp [Slots.pre, List.range_succ]
    refine ⟨(x ᵥ* M.wordMatrix ℚ (D.Cw (i + 1) ++ D.η (i + 1)) + x') ᵥ*
        M.wordMatrix ℚ (a (i + 1)),
      ⟨Pt e (((a (i + 1)).map φ).prod) v', (VL_Pt hR _ _ _).1 hv'⟩, ?_, ?_, ?_⟩
    · refine Lm_vecMul (add_mem (Lm_vecMul hx _ ?_) hx') _ ?_
      · rw [ctrlD_append, D.ctrl_C i hiq, ctrlD_of_forall_mem (D.η_free (i + 1) hiq)]
        omega
      · rw [ctrlD_of_forall_mem (ha _ hi), add_zero]
    · rw [hpre, DFA.wordMatrix_append, DFA.wordMatrix_append, ← Matrix.vecMul_vecMul,
        ← Matrix.vecMul_vecMul, hxv, Matrix.add_vecMul, ← hxv', ← add_assoc, Matrix.add_vecMul,
        vecMul_gword_eq_Pt hR (ha _ hi) (fun q hq => (Submodule.mem_inf.mp hv').1.1 q hq)]
    · rw [chainVec, ← hcv, hD, hg (i + 1) hi]
      rfl

omit [DecidableEq G] in
/-- **Lemma 6.1, (6.2)** For free words `a_0, …, a_q` with `g_i = φ(a_i)`:
`u P_{h a_0 B_1 a_1 ⋯ B_q a_q υ} x_τ = α T_{g_0}^{(0)} D_1 T_{g_1}^{(1)} ⋯ D_q T_{g_q}^{(q)} λ`. -/
theorem lemma_6_1 (hR : IsRegularCluster M Γ C G e φ s) (D : Slots M Γ C s W)
    (Dm : ∀ i, Equo M Γ C (uRow M C [W.f]) (D.k i) →ₗ[ℚ]
      Equo M Γ C (uRow M C [W.f]) (D.k (i + 1)))
    (hDm : ∀ i < D.q, ∀ (y : VL M Γ C (uRow M C [W.f]) (D.k i)) (x : σ → ℚ)
        (v : VL M Γ C (uRow M C [W.f]) (D.k (i + 1))),
        x ∈ OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k (i + 1)) →
        (y : σ → ℚ) ᵥ* M.wordMatrix ℚ (D.Cw (i + 1) ++ D.η (i + 1)) = x + v →
        Dm i (mkE _ _ y) = mkE _ _ v)
    (x0 : σ → ℚ) (v0 : VL M Γ C (uRow M C [W.f]) (D.k 0))
    (hx0 : x0 ∈ OneCluster.Lm (Lv M Γ (uRow M C [W.f])) (D.k 0))
    (h0 : uRow M C [W.f] ᵥ* M.wordMatrix ℚ (D.Cw 0 ++ D.η 0) = x0 + v0)
    (lam : Module.Dual ℚ (Equo M Γ C (uRow M C [W.f]) (D.k D.q)))
    (hlam : ∀ y : VL M Γ C (uRow M C [W.f]) (D.k D.q),
        lam (mkE _ _ y) = ((y : σ → ℚ) ᵥ* M.wordMatrix ℚ D.υ) ⬝ᵥ zS M W.τ S)
    {a : ℕ → List α} (ha : ∀ i ≤ D.q, IsGWord Γ (a i)) :
    pair M C S W.f (D.asm a) W.τ =
      lam (chainVec (E := fun i => Equo M Γ C (uRow M C [W.f]) (D.k i))
        (fun i => Tq hR _ (D.k i) (gext (fun j : Fin (D.q + 1) => ((a j).map φ).prod) i))
        Dm (mkE _ _ v0) D.q) := by
  obtain ⟨x, v, hx, hxv, hcv⟩ := six_three hR D Dm hDm x0 v0 hx0 h0 ha D.q le_rfl
  have hasm : D.asm a = D.pre a D.q ++ D.υ := rfl
  unfold pair
  rw [hasm, DFA.wordMatrix_append, ← Matrix.vecMul_vecMul, hxv, Matrix.add_vecMul,
    add_dotProduct, four_seven W D.k_le hx (by rw [D.ctrl_υ]) W.hτ, zero_add, ← hlam, hcv]

/-- `chainCoeff` is the coefficient sequence `chain` of `Algebra.lean`. -/
theorem chainCoeff_eq_chain_alg {K : Type*} [Field K] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] (A : ∀ i, Module.End K (E i))
    (Dm : ∀ i, E i →ₗ[K] E (i + 1)) (al : E 0) :
    ∀ i N, chainCoeff A Dm al i N = chain A Dm al i N := by
  intro i
  induction i with
  | zero =>
    intro N
    simp only [chainCoeff, chain, cv, rs, dlt]
    rw [Finset.sum_eq_single (N, 0)]
    · simp
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have : x.2 ≠ 0 := fun h => hne (Prod.ext (by omega) h)
      simp [this]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h
  | succ i ih =>
    intro N
    simp only [chainCoeff, chain, cv, rs]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun h _ => by rw [ih]

/-- **Lemma 6.2, (6.4)** (A product of resolvents). If `p = H ∏_{i ≤ q} p_i` with
`p_i = det(I − tA_i)` and `deg H ≤ D − Σ d_i`, then
`[t^N] p(t) α(I − tA_0)⁻¹ D_1 ⋯ D_q (I − tA_q)⁻¹ λ = 0` for `N ≥ D − q`.

Proved from `resolvent_product_series` (`Algebra.lean`), the adjugate degree
count. -/
theorem lemma_6_2 {K : Type*} [Field K] {E : ℕ → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)] (A : ∀ i, Module.End K (E i))
    (Dm : ∀ i, E i →ₗ[K] E (i + 1)) (al : E 0) (q : ℕ) (lam : Module.Dual K (E q))
    (p H : K[X]) (D : ℕ) (hp : p = H * ∏ i ∈ range (q + 1), (A i).charpoly.reverse)
    (hdeg : H.natDegree + ∑ i ∈ range (q + 1), Module.finrank K (E i) ≤ D) :
    ∀ N, D - q ≤ N →
      PowerSeries.coeff N ((p : PowerSeries K) * resolventChain A Dm al q lam) = 0 := by
  intro N hN
  have h := resolvent_product_series A Dm al q lam H p hp D hdeg N (by omega)
  rw [resolventChain]
  simp only [chainCoeff_eq_chain_alg]
  exact h

omit [Fintype G] [DecidableEq G] in
/-- **(6.5)** The flag `0 = V ∩ L_{−1} ⊆ V ∩ L_0 ⊆ ⋯ ⊆ V ∩ L_r ⊆ V` is invariant under `A`. -/
theorem six_five (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (j : ℕ) :
    VLm M Γ C u j ≤ VL M Γ C u j ∧ VL M Γ C u j ≤ VLm M Γ C u (j + 1) ∧
      VL M Γ C u j ≤ RC C ∧ VL M Γ C u j ≤ (VL M Γ C u j).comap (Aop M Γ) := by
  have hmono : ∀ i, Lv M Γ u i ≤ Lv M Γ u (i + 1) := fun i =>
    Submodule.span_mono fun _ ⟨v, hv, h⟩ => ⟨v, by omega, h⟩
  exact ⟨inf_le_inf_left _ (OneCluster.Lm_le hmono j), le_rfl, inf_le_left, (VL_A hR u j).1⟩

/-- `L_j ⊆ L_{j'}` for `j ≤ j'`. -/
theorem Lv_mono (u : σ → ℚ) {j j' : ℕ} (h : j ≤ j') : Lv M Γ u j ≤ Lv M Γ u j' :=
  Submodule.span_mono fun _y ⟨v, hv, hy⟩ => ⟨v, hv.trans h, hy⟩

/-- `V ∩ L_j ⊆ V ∩ L_{j'−1}` for `j < j'`. -/
theorem VL_le_VLm (u : σ → ℚ) {j j' : ℕ} (h : j < j') :
    VL M Γ C u j ≤ VLm M Γ C u j' := by
  obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by omega⟩
  exact inf_le_inf_left _ (Lv_mono u (by omega))

/-- For invariant subspaces `A ≤ B`, the characteristic polynomial on `A` divides that on `B`. -/
theorem charpoly_res_dvd {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) {A B : Submodule K V} (hAB : A ≤ B)
    (hA : A ≤ A.comap T) (hB : B ≤ B.comap T) :
    (OneCluster.res T A hA).charpoly ∣ (OneCluster.res T B hB).charpoly :=
  ⟨_, OneCluster.charpoly_restrict_mul T hAB hA hB⟩

omit [Fintype G] [DecidableEq G] in
/-- `χ_{V ∩ L_k} = χ_{V ∩ L_{k−1}} · χ_{E}`. -/
theorem charpoly_Aq (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (k : ℕ) :
    (OneCluster.res (Aop M Γ) (VL M Γ C u k) (VL_A hR u k).1).charpoly =
      (OneCluster.res (Aop M Γ) (VLm M Γ C u k) (VL_A hR u k).2).charpoly *
        (Aq hR u k).charpoly :=
  OneCluster.charpoly_restrict_mul _ (six_five hR u k).1 _ _

omit [Fintype G] [DecidableEq G] in
/-- The characteristic polynomials of `A_0, …, A_q` together divide that of `A` on
`V ∩ L_{k_q}`. -/
theorem flag_dvd (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (k : ℕ → ℕ) :
    ∀ q, (∀ i < q, k i < k (i + 1)) →
      ∏ i ∈ range (q + 1), (Aq hR u (k i)).charpoly ∣
        (OneCluster.res (Aop M Γ) (VL M Γ C u (k q)) (VL_A hR u (k q)).1).charpoly := by
  intro q
  induction q with
  | zero =>
    intro _
    rw [Finset.prod_range_one, charpoly_Aq hR u (k 0)]
    exact dvd_mul_left _ _
  | succ q ih =>
    intro hk
    rw [Finset.prod_range_succ, charpoly_Aq hR u (k (q + 1))]
    exact mul_dvd_mul ((ih fun i hi => hk i (by omega)).trans
      (charpoly_res_dvd (Aop M Γ)
        (VL_le_VLm (M := M) (Γ := Γ) (C := C) u (hk q (by omega))) _ _)) dvd_rfl

/-- `reverse` commutes with finite products over a domain. -/
theorem reverse_finset_prod {R ι : Type*} [CommRing R] [IsDomain R] (t : Finset ι)
    (f : ι → R[X]) : (∏ i ∈ t, f i).reverse = ∏ i ∈ t, (f i).reverse := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, reverse_C]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih]

/-- **(6.6)** `p(t) = det(I − tA|_V) = H(t) ∏_{i ≤ q} p_i(t)` with
`deg H ≤ (m − 1) − Σ_i d_i`, for levels `k_0 < ⋯ < k_q`. -/
theorem six_six (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (q : ℕ) (k : ℕ → ℕ)
    (hk : ∀ i < q, k i < k (i + 1)) :
    ∃ H : ℚ[X], pPoly Γ φ = H * ∏ i ∈ range (q + 1), (Aq hR u (k i)).charpoly.reverse ∧
      H.natDegree + ∑ i ∈ range (q + 1), Module.finrank ℚ (Equo M Γ C u (k i)) ≤
        Fintype.card G - 1 := by
  classical
  set P := ∏ i ∈ range (q + 1), (Aq hR u (k i)).charpoly with hP
  have hchi : (OneCluster.res (Aop M Γ) (RC C) (RC_stable_A hR.isGammaPerm)).charpoly =
      chiZC Γ φ := charpoly_RC hR
  have hdvd : P ∣ chiZC Γ φ := by
    rw [← hchi]
    exact (flag_dvd hR u k q hk).trans (charpoly_res_dvd (Aop M Γ) (six_five hR u (k q)).2.2.1 _ _)
  obtain ⟨H0, hH0⟩ := hdvd
  have hPm : P.Monic := monic_prod_of_monic _ _ fun i _ => LinearMap.charpoly_monic _
  have hchim : (chiZC Γ φ).Monic := hchi ▸ LinearMap.charpoly_monic _
  have hH0m : H0.Monic := hPm.of_mul_monic_left (hH0 ▸ hchim)
  have hp : pPoly Γ φ = (chiZC Γ φ).reverse := by
    rw [pPoly, Polynomial.reverse, natDegree_chiZC]
  refine ⟨H0.reverse, ?_, ?_⟩
  · rw [hp, hH0, reverse_mul_of_domain, hP, reverse_finset_prod, mul_comm]
  · have hdeg : (chiZC Γ φ).natDegree = P.natDegree + H0.natDegree := by
      rw [hH0, hPm.natDegree_mul hH0m]
    have hPd : P.natDegree = ∑ i ∈ range (q + 1), Module.finrank ℚ (Equo M Γ C u (k i)) := by
      rw [hP, natDegree_prod_of_monic (range (q + 1)) (fun i => (Aq hR u (k i)).charpoly)
        (fun i _ => LinearMap.charpoly_monic _)]
      exact Finset.sum_congr rfl fun i _ => LinearMap.charpoly_natDegree _
    have hrev := reverse_natDegree_le H0
    rw [natDegree_chiZC] at hdeg
    omega

/-- **(6.7)** `[t^N] p(t) α R_0(t) D_1 R_1(t) ⋯ D_q R_q(t) λ = 0` for `N ≥ m − 1 − q`. -/
theorem six_seven (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (q : ℕ) (k : ℕ → ℕ)
    (hk : ∀ i < q, k i < k (i + 1))
    (Dm : ∀ i, Equo M Γ C u (k i) →ₗ[ℚ] Equo M Γ C u (k (i + 1))) (al : Equo M Γ C u (k 0))
    (lam : Module.Dual ℚ (Equo M Γ C u (k q))) (N : ℕ) (hN : Fintype.card G ≤ N + q + 1) :
    PowerSeries.coeff N ((pPoly Γ φ : PowerSeries ℚ) *
      resolventChain (E := fun i => Equo M Γ C u (k i)) (fun i => Aq hR u (k i)) Dm al q lam) =
        0 := by
  obtain ⟨H, hH, hdeg⟩ := six_six hR u q k hk
  have h := lemma_6_2 (K := ℚ) (E := fun i => Equo M Γ C u (k i)) (fun i => Aq hR u (k i)) Dm al q
    lam (pPoly Γ φ) H (Fintype.card G - 1) (by convert hH using 4) (by convert hdeg using 4)
  exact h N (by omega)

omit [DecidableEq G] in
/-- **§6.4** `A_i = Σ_{a ∈ Γ} T_{φ(a)}^{(i)}`, so `A_i^h = Σ_{a ∈ Γ^h} T_{φ(a)}^{(i)}`. -/
theorem Aq_eq_sum (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (k : ℕ) :
    Aq hR u k = ∑ a ∈ Γ, Tq hR u k (φ a) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
  have hy : ∀ q, q ∉ C → (y : σ → ℚ) q = 0 := (Submodule.mem_inf.mp y.2).1.1
  have hval : OneCluster.res (Aop M Γ) (VL M Γ C u k) (VL_A hR u k).1 y =
      ∑ a ∈ Γ, OneCluster.res (Pt e (φ a)) (VL M Γ C u k) (VL_Pt hR u k (φ a)).1 y := by
    apply Subtype.ext
    simp only [OneCluster.res, LinearMap.restrict_apply, Submodule.coe_sum, Aop_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [OneCluster.Tb, Matrix.vecMulLinear_apply, vecMul_letter_eq_Pt hR ha hy]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Aq, Tq, Submodule.mapQ_apply, hval,
    LinearMap.sum_apply]
  exact map_sum (Submodule.mkQ _) _ _

omit [DecidableEq G] in
/-- `T_g^{(i)}` on a class. -/
theorem Tq_mk (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (k : ℕ) (g : G)
    (y : VL M Γ C u k) :
    Tq hR u k g (mkE u k y) = mkE u k ⟨Pt e g y, (VL_Pt hR u k g).1 y.2⟩ := rfl

omit [DecidableEq G] in
/-- `T_g^{(i)} T_h^{(i)} = T_{gh}^{(i)}` (operators act on the right). -/
theorem Tq_mul (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (k : ℕ) (g h : G) :
    Tq hR u k h * Tq hR u k g = Tq hR u k (g * h) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Tq hR u k h (Tq hR u k g (mkE u k y)) = Tq hR u k (g * h) (mkE u k y)
  rw [Tq_mk, Tq_mk, Tq_mk]
  congr 1
  exact Subtype.ext (Pt_mul g h _)

omit [DecidableEq G] in
/-- `T_1^{(i)} = 1`. -/
theorem Tq_one (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (k : ℕ) :
    Tq hR u k 1 = 1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Tq hR u k 1 (mkE u k y) = mkE u k y
  rw [Tq_mk]
  congr 1
  exact Subtype.ext (Pt_one _)

omit [DecidableEq α] [Group G] in
/-- A sum weighted by `w(g) = #{a ∈ Γ : φ a = g}` is a sum over `Γ`. -/
theorem sum_wts_smul {N : Type*} [AddCommGroup N] [Module ℚ N] (F : G → N) :
    ∑ x : G, (GroupDubuc.wts Γ φ x : ℚ) • F x = ∑ a ∈ Γ, F (φ a) := by
  rw [← Finset.sum_fiberwise Γ φ (fun a => F (φ a))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.1 ha).2]), Finset.sum_const,
    GroupDubuc.wts, Nat.cast_smul_eq_nsmul]

/-- `[t^0] R_g = δ_{g,1}`. -/
theorem coeff_zero_Rq (w : G → ℕ) (g : G) :
    PowerSeries.coeff 0 (Rq w g) = if g = 1 then 1 else 0 := by
  rw [Rq, PowerSeries.coeff_map, R, PowerSeries.coeff_mk, pow_zero, Matrix.one_apply]
  by_cases hg : g = 1
  · simp [hg]
  · simp [hg, Ne.symm hg]

/-- `[t^{h+1}] R_{g'} = Σ_g [t^h] R_g · w(g⁻¹ g')`. -/
theorem coeff_succ_Rq (w : G → ℕ) (h : ℕ) (g' : G) :
    PowerSeries.coeff (h + 1) (Rq w g') =
      ∑ g : G, PowerSeries.coeff h (Rq w g) * (w (g⁻¹ * g') : ℚ) := by
  simp only [Rq, PowerSeries.coeff_map, R, PowerSeries.coeff_mk]
  rw [pow_succ, Matrix.mul_apply]
  simp [cayleyMat]

/-- **(6.8)** `(I − tA_i)⁻¹ = Σ_g R_g(t) T_g^{(i)}`, coefficientwise:
`A_i^h = Σ_g #{a ∈ Γ^h : φ(a) = g} T_g^{(i)}`. -/
theorem six_eight (hR : IsRegularCluster M Γ C G e φ s) (u : σ → ℚ) (k h : ℕ) :
    Aq hR u k ^ h =
      ∑ g : G, (PowerSeries.coeff h (Rq (GroupDubuc.wts Γ φ) g)) • Tq hR u k g := by
  induction h with
  | zero =>
    rw [pow_zero]
    simp only [coeff_zero_Rq, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Tq_one]
  | succ h ih =>
    rw [pow_succ', ih, Aq_eq_sum, Finset.sum_mul]
    have hL : ∀ a : α, Tq hR u k (φ a) *
        ∑ g : G, PowerSeries.coeff h (Rq (GroupDubuc.wts Γ φ) g) • Tq hR u k g =
        ∑ g : G, PowerSeries.coeff h (Rq (GroupDubuc.wts Γ φ) g) • Tq hR u k (g * φ a) := by
      intro a
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [mul_smul_comm, Tq_mul]
    have hRr : ∀ g' : G, PowerSeries.coeff (h + 1) (Rq (GroupDubuc.wts Γ φ) g') • Tq hR u k g' =
        ∑ g : G, (PowerSeries.coeff h (Rq (GroupDubuc.wts Γ φ) g) *
          (GroupDubuc.wts Γ φ (g⁻¹ * g') : ℚ)) • Tq hR u k g' := by
      intro g'
      rw [coeff_succ_Rq, Finset.sum_smul]
    simp only [hL, hRr]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.smul_sum,
      ← sum_wts_smul (Γ := Γ) (φ := φ) (fun x => Tq hR u k (g * x)), Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => ?_
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_smul]

/-- `α T_0 D_1 ⋯ D_i T_i` depends only on `T_0, …, T_i`. -/
theorem chainVec_congr {K : Type*} [Field K] {E : ℕ → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module K (E i)] (T T' : ∀ i, Module.End K (E i)) (Dm : ∀ i, E i →ₗ[K] E (i + 1))
    (al : E 0) (i : ℕ) (h : ∀ j ≤ i, T j = T' j) :
    chainVec T Dm al i = chainVec T' Dm al i := by
  induction i with
  | zero => simp only [chainVec, h 0 le_rfl]
  | succ i ih =>
    simp only [chainVec]
    rw [ih fun j hj => h j (by omega), h (i + 1) le_rfl]

/-- `gext` of a tuple extended by `Fin.snoc`. -/
theorem gext_snoc {G : Type*} [Group G] {i : ℕ} (g : Fin (i + 1) → G) (x : G) (j : ℕ) :
    gext (Fin.snoc g x : Fin (i + 2) → G) j = if j = i + 1 then x else gext g j := by
  unfold gext
  by_cases h1 : j < i + 1
  · rw [dite_eq_left (by omega), ite_eq_right (by omega), dite_eq_left h1]
    simp [Fin.snoc, h1]
  · by_cases h2 : j = i + 1
    · subst h2
      rw [dite_eq_left (by omega), ite_eq_left rfl]
      simp [Fin.snoc]
    · rw [dite_eq_right (by omega), ite_eq_right h2, dite_eq_right h1]

/-- **(6.8) applied to the chain.** If `A_i^h = Σ_x [t^h]R_x · T_x^{(i)}` then the coefficient
`[t^N] α R_0 D_1 ⋯ D_i R_i` is `Σ_g [t^N](∏_j R_{g_j}) · α T_{g_0} D_1 ⋯ D_i T_{g_i}`. -/
theorem chainCoeff_expand {K : Type*} [Field K] {E : ℕ → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module K (E i)] {G : Type*} [Group G] [Fintype G] (R : G → PowerSeries K)
    (A : ∀ i, Module.End K (E i)) (T : G → ∀ i, Module.End K (E i))
    (hA : ∀ i h, A i ^ h = ∑ x, PowerSeries.coeff h (R x) • T x i)
    (Dm : ∀ i, E i →ₗ[K] E (i + 1)) (al : E 0) (i N : ℕ) :
    chainCoeff A Dm al i N = ∑ g : Fin (i + 1) → G,
      PowerSeries.coeff N (∏ j, R (g j)) • chainVec (fun j => T (gext g j) j) Dm al i := by
  induction i generalizing N with
  | zero =>
    rw [chainCoeff, hA, LinearMap.sum_apply]
    rw [← (Equiv.funUnique (Fin 1) G).symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [chainVec, gext]
  | succ i ih =>
    have hcv : ∀ (x : G) (g : Fin (i + 1) → G),
        chainVec (fun j => T (gext (Fin.snoc g x : Fin (i + 2) → G) j) j) Dm al (i + 1) =
          T x (i + 1) (Dm i (chainVec (fun j => T (gext g j) j) Dm al i)) := by
      intro x g
      simp only [chainVec]
      rw [chainVec_congr _ (fun j => T (gext g j) j) Dm al i fun j hj => by
        rw [gext_snoc, ite_eq_right (by omega)], gext_snoc, ite_eq_left rfl]
    have key : ∀ (x : G) (g : Fin (i + 1) → G),
        PowerSeries.coeff N ((∏ j, R (g j)) * R x) •
            T x (i + 1) (Dm i (chainVec (fun j => T (gext g j) j) Dm al i)) =
          ∑ h ∈ range (N + 1), (PowerSeries.coeff (N - h) (∏ j, R (g j)) *
            PowerSeries.coeff h (R x)) •
              T x (i + 1) (Dm i (chainVec (fun j => T (gext g j) j) Dm al i)) := by
      intro x g
      rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (R x) * PowerSeries.coeff b (∏ j, R (g j))),
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [mul_comm]
    rw [chainCoeff]
    simp only [ih, hA, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type]
    have hprod : ∀ (x : G) (g : Fin (i + 1) → G),
        ∏ j : Fin (i + 2), R ((Fin.snoc g x : Fin (i + 2) → G) j) = (∏ j, R (g j)) * R x := by
      intro x g
      rw [Fin.prod_univ_castSucc]
      simp
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, hprod, hcv, key]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_comm

/-- **(6.9)** `Σ_{g ∈ G^{q+1}} K_{q,N}(g) α T_{g_0}^{(0)} D_1 ⋯ D_q T_{g_q}^{(q)} λ = 0` for
`N ≥ m − 1 − q`. -/
theorem six_nine (hR : IsRegularCluster M Γ C G e φ s) (hΓ : Γ.Nonempty) (u : σ → ℚ) (q : ℕ)
    (k : ℕ → ℕ) (hk : ∀ i < q, k i < k (i + 1))
    (Dm : ∀ i, Equo M Γ C u (k i) →ₗ[ℚ] Equo M Γ C u (k (i + 1))) (al : Equo M Γ C u (k 0))
    (lam : Module.Dual ℚ (Equo M Γ C u (k q))) (N : ℕ) (hN : Fintype.card G ≤ N + q + 1) :
    ∑ g : Fin (q + 1) → G, (KN (GroupDubuc.wts Γ φ) q N g : ℚ) *
      lam (chainVec (E := fun i => Equo M Γ C u (k i)) (fun i => Tq hR u (k i) (gext g i))
        Dm al q) = 0 := by
  have hexp := fun n => chainCoeff_expand (E := fun i => Equo M Γ C u (k i))
    (Rq (GroupDubuc.wts Γ φ)) (fun i => Aq hR u (k i)) (fun x i => Tq hR u (k i) x)
    (fun i h => six_eight hR u (k i) h) Dm al q n
  have hser : resolventChain (E := fun i => Equo M Γ C u (k i)) (fun i => Aq hR u (k i)) Dm al q
      lam = ∑ g : Fin (q + 1) → G, PowerSeries.C (lam (chainVec
        (E := fun i => Equo M Γ C u (k i)) (fun i => Tq hR u (k i) (gext g i)) Dm al q)) *
          ∏ j, Rq (GroupDubuc.wts Γ φ) (g j) := by
    ext n
    rw [resolventChain, PowerSeries.coeff_mk, hexp n, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, smul_eq_mul, PowerSeries.coeff_C_mul, mul_comm]
  have h7 := six_seven hR u q k hk Dm al lam N hN
  rw [hser, Finset.mul_sum, map_sum] at h7
  rw [← h7]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_left_comm, PowerSeries.coeff_C_mul, ← (lemma_2_1 hR.gen hΓ q N g).1, mul_comm]

/-- The word `z_g = h ĝ_0 B_1 ĝ_1 ⋯ B_q ĝ_q υ`, `ĝ` a choice of shortest representatives. -/
def zg (D : Slots M Γ C s W) (hat : G → List α) {q : ℕ} (g : Fin (q + 1) → G) : List α :=
  D.asm fun i => hat (gext g i)

end Relation

/-! ## §6.5 and Theorem 1.1 -/

section Main

variable {S : Finset σ}

/-- **(6.11)** If `K_{q,N}(g) > 0` then `|f z_g| ≤ n` and `u P_{z_g} x_τ ≤ 0`. -/
theorem six_eleven (hR : IsRegularCluster M Γ C G e φ s) (hΓ : Γ.Nonempty) (hS : S ⊆ C)
    (hNo : NoExt M Γ C s S) (W : MinWitness M Γ C s S) (D : Slots M Γ C s W)
    (hat : G → List α) (hhat : ∀ g, IsGWord Γ (hat g) ∧ (hat g).length = ellG Γ φ g)
    (g : Fin (D.q + 1) → G) (hK : 0 < KN (GroupDubuc.wts Γ φ) D.q D.N g) :
    pair M C S W.f (zg D hat g) W.τ ≤ 0 := by
  have hgen := hR.gen
  obtain ⟨hN1, hNq, -⟩ := five_ten hR D
  have hcard : Fintype.card G = C.card := by
    rw [← Fintype.card_coe C]; exact (Fintype.card_congr e).symm
  have hpos := ((lemma_2_1 hgen hΓ D.q D.N g).2 (by omega)).2.1 hK
  have hfree : ∀ i ≤ D.q, IsGWord Γ (hat (gext g i)) := fun i _ => (hhat _).1
  have hlen : (W.f :: zg D hat g).length ≤ Fintype.card σ := by
    rw [zg, D.length_asm]
    have hsum : ∑ i ∈ range (D.q + 1), (hat (gext g i)).length = ∑ i, ellG Γ φ (g i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => (hat (gext g i)).length)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hhat _).2, gext, dite_eq_left i.2]
    rw [hsum]
    have : D.F + D.N = Fintype.card σ := by
      have h1 := hN1
      unfold Slots.N at h1 ⊢
      omega
    omega
  rw [three_four, W.three_seven hR hS W.hτ (zg D hat g) (by rw [zg, D.ctrl_asm hfree])]
  have := hNo W.τ W.hτ (W.f :: zg D hat g) hlen
  have h2 : (nu M C W.τ S (W.f :: zg D hat g) : ℚ) ≤ S.card := by exact_mod_cast this
  linarith

/-- **(6.10)** `Σ_{g ∈ G^{q+1}} K_{q,N}(g) u P_{z_g} x_τ = 0`. -/
theorem six_ten (hR : IsRegularCluster M Γ C G e φ s) (hΓ : Γ.Nonempty) (_hS : S ⊆ C)
    (W : MinWitness M Γ C s S) (D : Slots M Γ C s W)
    (hat : G → List α) (hhat : ∀ g, IsGWord Γ (hat g) ∧ ((hat g).map φ).prod = g) :
    ∑ g : Fin (D.q + 1) → G,
      (KN (GroupDubuc.wts Γ φ) D.q D.N g : ℚ) * pair M C S W.f (zg D hat g) W.τ = 0 := by
  have hgen := hR.gen
  obtain ⟨hN1, hNq, -⟩ := five_ten hR D
  have hcard : Fintype.card G = C.card := by
    rw [← Fintype.card_coe C]; exact (Fintype.card_congr e).symm
  choose Dm hDm using exists_D hR D
  obtain ⟨x0, v0, hx0, h0⟩ := exists_alpha hR D
  obtain ⟨lam, hlam⟩ := exists_lambda D
  have key := six_nine hR hΓ (uRow M C [W.f]) D.q D.k D.k_strict Dm (mkE _ _ v0) lam D.N
    (by omega)
  rw [← key]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  rw [zg, lemma_6_1 hR D Dm (fun i hi => hDm i hi) x0 v0 hx0 h0 lam hlam
    (fun i _ => (hhat _).1)]
  congr 2
  funext i
  congr 1
  unfold gext
  split_ifs with h
  · simp only [dite_eq_left h, (hhat _).2]
  · rfl

/-- **§6.5** If some block is long, the relation (6.10) has nonpositive terms and one strictly
negative term: a contradiction. -/
theorem long_case (hR : IsRegularCluster M Γ C G e φ s) (hΓ : Γ.Nonempty) (hS : S ⊆ C)
    (hNo : NoExt M Γ C s S) (W : MinWitness M Γ C s S) (D : Slots M Γ C s W) : False := by
  have hgen := hR.gen
  obtain ⟨hN1, hNq, hρ⟩ := five_ten hR D
  have hcard : Fintype.card G = C.card := by
    rw [← Fintype.card_coe C]; exact (Fintype.card_congr e).symm
  choose hat hhat using fun g : G => exists_shortest (Γ := Γ) hgen g
  have hrel := six_ten hR hΓ hS W D hat fun g => ⟨(hhat g).1, (hhat g).2.2⟩
  -- the witness tuple `g* = (φ(ρ_0), …, φ(ρ_q))`
  set gs : Fin (D.q + 1) → G := fun i => ((D.ρ i).map φ).prod with hgs
  have hKpos : 0 < KN (GroupDubuc.wts Γ φ) D.q D.N gs := by
    refine ((lemma_2_1 hgen hΓ D.q D.N gs).2 (by omega)).2.2 ?_
    have h1 : ∑ i, ellG Γ φ (gs i) ≤ ∑ i : Fin (D.q + 1), (D.ρ i).length :=
      Finset.sum_le_sum fun i _ => ellG_le (D.ρ_free i (Nat.lt_succ_iff.mp i.2))
    rw [Fin.sum_univ_eq_sum_range (fun i => (D.ρ i).length)] at h1
    omega
  -- the witness term equals `u P_w x_τ < 0` (Lemma 6.1 applied twice)
  have hwit : pair M C S W.f (zg D hat gs) W.τ = pair M C S W.f W.w W.τ := by
    choose Dm hDm using exists_D hR D
    obtain ⟨x0, v0, hx0, h0⟩ := exists_alpha hR D
    obtain ⟨lam, hlam⟩ := exists_lambda D
    rw [zg, lemma_6_1 hR D Dm (fun i hi => hDm i hi) x0 v0 hx0 h0 lam hlam
      (fun i _ => (hhat _).1), ← D.asm_ρ,
      lemma_6_1 hR D Dm (fun i hi => hDm i hi) x0 v0 hx0 h0 lam hlam D.ρ_free]
    congr 2
    funext i
    congr 1
    unfold gext
    split_ifs with h
    · simp only [dite_eq_left h, (hhat _).2.2, hgs]
    · rfl
  have hneg := (W.three_ten hR hS hNo).2
  -- every term is `≤ 0`, the witness term is `< 0`
  have hterm : ∀ g ∈ (Finset.univ : Finset (Fin (D.q + 1) → G)),
      (KN (GroupDubuc.wts Γ φ) D.q D.N g : ℚ) * pair M C S W.f (zg D hat g) W.τ ≤ 0 := by
    intro g _
    rcases (((lemma_2_1 hgen hΓ D.q D.N g).2 (by omega)).1).lt_or_eq with hK | hK
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hK.le)
        (six_eleven hR hΓ hS hNo W D hat (fun g => ⟨(hhat g).1, (hhat g).2.1⟩) g hK)
    · rw [← hK]; simp
  set F : (Fin (D.q + 1) → G) → ℚ := fun g =>
    (KN (GroupDubuc.wts Γ φ) D.q D.N g : ℚ) * pair M C S W.f (zg D hat g) W.τ with hF
  have hsplit := Finset.add_sum_erase (s := Finset.univ) F (Finset.mem_univ gs)
  have hrest : ∑ g ∈ Finset.univ.erase gs, F g ≤ 0 :=
    Finset.sum_nonpos fun g _ => hterm g (Finset.mem_univ g)
  have hgs' : F gs < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hKpos) (hwit ▸ hneg)
  linarith

/-- **Theorem 1.1** (Relative extension). If `M` is synchronizing and has a regular cluster,
then for every nonempty proper `S ⊂ C` there are a word `v` with `|v| ≤ n` and a tail `τ` with
`|{c ∈ C : c · v τ ∈ S}| > |S|`. -/
theorem theorem_1_1 (hR : IsRegularCluster M Γ C G e φ s) (hΓ : Γ.Nonempty)
    (hM : M.IsSynchronizing) {S : Finset σ} (hS : S ⊆ C) (hS0 : S.Nonempty) (hS1 : S ≠ C) :
    ∃ v : List α, v.length ≤ Fintype.card σ ∧ ∃ τ ∈ tailSet Γ s, S.card < nu M C τ S v := by
  by_contra hcon
  have hNo : NoExt M Γ C s S := by
    intro τ hτ v hv
    by_contra h
    exact hcon ⟨v, hv, τ, hτ, by omega⟩
  obtain ⟨W⟩ := exists_minWitness hR hΓ hM hS hS0 hS1
  by_cases hlong : ∃ j ≤ ctrlD Γ W.w, delta M Γ C (uRow M C [W.f]) j ≤ (blk Γ W.w j).length
  · obtain ⟨D⟩ := exists_slots W hlong
    exact long_case hR hΓ hS hNo W D
  · push Not at hlong
    exact short_case hR hS hNo W hlong

end Main

/-! ## §7. From relative extension to a reset word -/

section Reset

omit [Fintype G] [DecidableEq G] in
/-- **Lemma 7.1** If `m ≥ 2` and `τ` is a tail, some word `w_0` with `|w_0| ≤ n − m + 1` makes
`w_0 τ : C → C` non-injective.

Proved by `RegularCluster.init` (`Support/Bridge.lean`), whose statement agrees. -/
theorem lemma_7_1 (hR : IsRegularCluster M Γ C G e φ s) (hM : M.IsSynchronizing)
    (hm : 2 ≤ C.card) {τ : List α} (hτ : τ ∈ tailSet Γ s) :
    ∃ w₀ : List α, w₀.length ≤ Fintype.card σ - C.card + 1 ∧ ∃ c₁ ∈ C, ∃ c₂ ∈ C,
      c₁ ≠ c₂ ∧ M.evalFrom c₁ (w₀ ++ τ) = M.evalFrom c₂ (w₀ ++ τ) := by
  exact init hR.isGammaPerm hτ.1 (hR.tail τ hτ.1 hτ.2) hm hM

/-- **§7.2** Iterating Theorem 1.1 from `S ⊆ C`: a word `z` with `C z ⊆ S` and
`|z| ≤ (m − |S|)(n + s)`.

Proved from `theorem_1_1` by the iteration `grow_of_ext` (`Support/Layers.lean`). -/
theorem iterate_extension (hR : IsRegularCluster M Γ C G e φ s) (hΓ : Γ.Nonempty)
    (hM : M.IsSynchronizing) {S : Finset σ} (hS : S ⊆ C) (hS0 : S.Nonempty) :
    ∃ z : List α, z.length ≤ (C.card - S.card) * (Fintype.card σ + s) ∧
      ∀ c ∈ C, M.evalFrom c z ∈ S := by
  by_cases hSC : S = C
  · exact ⟨[], by simp, fun c hc => by simpa [hSC] using hc⟩
  · obtain ⟨v, hv, hvS⟩ := grow_of_ext hR.isTailSet (fun S' hS' hS'0 hS'1 => by
      obtain ⟨v, hv, τ, hτ, hlt⟩ := theorem_1_1 hR hΓ hM hS' hS'0 hS'1
      exact ⟨τ, hτ, v, hv, hlt⟩) (C.card - S.card) S hS hS0 rfl
    exact ⟨v, hv, hvS⟩

omit [Fintype G] [DecidableEq G] in
/-- **§7.3** (The universal tail bound). Every free word of length `n − m` sends `Q` into `C`,
so `C` is a regular cluster with `s = n − m`.

Proved by `IsRegularCluster.of_card_sub` (`Support/Cluster.lean`), whose statement agrees. -/
theorem universal_tail (hR : IsRegularCluster M Γ C G e φ s) (hΓ : Γ.Nonempty) :
    IsRegularCluster M Γ C G e φ (Fintype.card σ - C.card) := by
  exact hR.of_card_sub hΓ

/-- **§7.2** The reset estimate `rt ≤ (m − 1)(n − 1) + m s`. -/
theorem reset_estimate (hR : IsRegularCluster M Γ C G e φ s) (hΓ : Γ.Nonempty)
    (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (C.card - 1) * (Fintype.card σ - 1) + C.card * s := by
  obtain ⟨a, ha⟩ := hΓ
  set τ := List.replicate s a with hτdef
  have hτ : τ ∈ tailSet Γ s :=
    ⟨fun b hb => by rw [List.eq_of_mem_replicate hb]; exact ha, List.length_replicate⟩
  have hτC : ∀ q, M.evalFrom q τ ∈ C := hR.tail τ hτ.1 hτ.2
  have hm1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨_, (e.symm 1).2⟩
  have hmn : C.card ≤ Fintype.card σ := Finset.card_le_univ _
  rcases Nat.lt_or_ge C.card 2 with hm | hm
  · -- `m = 1`: the tail itself is a reset word
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by omega : C.card = 1)
    refine ⟨τ, ⟨c, fun q => by simpa [hc] using hτC q⟩, ?_⟩
    rw [hc, Finset.card_singleton, List.length_replicate]
    simp
  · obtain ⟨w₀, hw₀, c₁, hc₁, c₂, hc₂, hne, heq⟩ := lemma_7_1 hR hM hm hτ
    set y := M.evalFrom c₁ (w₀ ++ τ)
    set S₁ := C.filter fun c => M.evalFrom c (w₀ ++ τ) = y
    have hS₁C : S₁ ⊆ C := Finset.filter_subset _ _
    have hS₁2 : 2 ≤ S₁.card := by
      have : ({c₁, c₂} : Finset σ) ⊆ S₁ := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact Finset.mem_filter.mpr ⟨hc₁, rfl⟩
        · rw [Finset.mem_singleton.mp hc]; exact Finset.mem_filter.mpr ⟨hc₂, heq.symm⟩
      calc 2 = ({c₁, c₂} : Finset σ).card := (Finset.card_pair hne).symm
        _ ≤ S₁.card := Finset.card_le_card this
    obtain ⟨z, hz, hzS⟩ := iterate_extension hR ⟨a, ha⟩ hM hS₁C
      (Finset.card_pos.mp (by omega))
    refine ⟨τ ++ z ++ w₀ ++ τ, ⟨y, fun q => ?_⟩, ?_⟩
    · have h1 := (Finset.mem_filter.mp (hzS _ (hτC q))).2
      simp only [DFA.evalFrom_of_append] at h1 ⊢
      exact h1
    · have hτl : τ.length = s := List.length_replicate
      simp only [List.length_append, hτl]
      have hz' : z.length ≤ (C.card - 2) * (Fintype.card σ + s) :=
        hz.trans (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨m', hm'⟩ : ∃ m', C.card = m' + 2 := ⟨C.card - 2, by omega⟩
      rw [hm'] at hz' hw₀ ⊢
      simp only [Nat.add_sub_cancel] at hz'
      obtain ⟨n', hn'⟩ : ∃ n', Fintype.card σ = n' + m' + 2 := ⟨Fintype.card σ - C.card, by omega⟩
      rw [hn'] at hz' hw₀ ⊢
      have e1 : n' + m' + 2 - (m' + 2) + 1 = n' + 1 := by omega
      have e2 : m' + 2 - 1 = m' + 1 := by omega
      have e3 : n' + m' + 2 - 1 = n' + m' + 1 := by omega
      rw [e1] at hw₀
      rw [e2, e3]
      nlinarith

/-- **Theorem 1.2** (Reset bound). If `M` is synchronizing and has a regular cluster, then
`rt(M) ≤ (m − 1)(n − 1) + m s`. Moreover every free word of length `n − m` sends `Q` into `C`;
consequently `rt(M) ≤ (m − 1)(n − 1) + m(n − m) = (n − 1)² − (n − m)(n − m − 1) ≤ (n − 1)²`. -/
theorem theorem_1_2 (hR : IsRegularCluster M Γ C G e φ s) (hΓ : Γ.Nonempty)
    (hM : M.IsSynchronizing) :
    (∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (C.card - 1) * (Fintype.card σ - 1) + C.card * s) ∧
    (∀ u : List α, IsGWord Γ u → u.length = Fintype.card σ - C.card →
      ∀ q, M.evalFrom q u ∈ C) ∧
    (C.card - 1) * (Fintype.card σ - 1) + C.card * (Fintype.card σ - C.card) =
      (Fintype.card σ - 1) ^ 2 -
        (Fintype.card σ - C.card) * (Fintype.card σ - C.card - 1) ∧
    (∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (C.card - 1) * (Fintype.card σ - 1) + C.card * (Fintype.card σ - C.card) ∧
      w.length ≤ (Fintype.card σ - 1) ^ 2) := by
  have hR' := universal_tail hR hΓ
  have hm1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨_, (e.symm 1).2⟩
  have hmn : C.card ≤ Fintype.card σ := Finset.card_le_univ _
  have harith : (C.card - 1) * (Fintype.card σ - 1) + C.card * (Fintype.card σ - C.card) =
      (Fintype.card σ - 1) ^ 2 -
        (Fintype.card σ - C.card) * (Fintype.card σ - C.card - 1) := by
    obtain ⟨m', hm'⟩ : ∃ m', C.card = m' + 1 := ⟨C.card - 1, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, Fintype.card σ = d + m' + 1 := ⟨Fintype.card σ - C.card, by omega⟩
    rw [hm', hd]
    simp only [Nat.add_sub_cancel, show d + m' + 1 - (m' + 1) = d by omega]
    rcases d with _ | d
    · simp [sq]
    · simp only [Nat.add_sub_cancel]
      have : (d + 1 + m') ^ 2 = m' * (d + 1 + m') + (m' + 1) * (d + 1) + (d + 1) * d := by ring
      omega
  obtain ⟨w, hw, hwl⟩ := reset_estimate hR' hΓ hM
  refine ⟨reset_estimate hR hΓ hM, fun u hu hl q => hR'.tail u hu hl q, harith, w, hw, hwl, ?_⟩
  rw [harith] at hwl
  exact hwl.trans (Nat.sub_le _ _)

end Reset

end Cerny.RegularClusters
