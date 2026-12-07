/-
Copyright (c) 2026 Jonathan Hanke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Hanke
-/
import QuadFormsKB.Tamagawa.SiegelLat
import QuadFormsKB.Tamagawa.LatCovolNF
import QuadFormsKB.Tamagawa.QuatEpsteinNF
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula


open NumberField IsDedekindDomain Module Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.Tamagawa.SiegelSpace

open QuadFormsKB.Lattices QuadFormsKB.LocalDensity QuadFormsKB.QuadForm QuadFormsKB.HilbertModular QuadFormsKB.NFEuler
open QuadFormsKB.Tamagawa.SiegelLat

variable {F : Type} [Field F] [NumberField F] {N : ℕ}

/-! ### The local index and the classical local density -/

section Local

variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- Two global matrices with the same local lattice at $\mathfrak p$ differ by $\mathrm{GL}_N(\mathfrak o_\mathfrak p)$. -/
theorem exists_GL_o_of_loc_eq {A₁ A₂ : GL (Fin N) F}
    (he : loc v (Lattices.latOf A₁) = loc v (Lattices.latOf A₂)) :
    ∃ U : GL (Fin N) 𝔬, U.val.map (algebraMap 𝔬 Fv) =
      ((Matrix.GeneralLinearGroup.map (algebraMap F Fv) A₁)⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F Fv) A₂).val := by
  have hstd : locAct v ((Matrix.GeneralLinearGroup.map (algebraMap F Fv) A₁)⁻¹ *
      Matrix.GeneralLinearGroup.map (algebraMap F Fv) A₂) (std v) = std v := by
    have h := he
    rw [Lattices.latOf, Lattices.latOf, loc_glImage, loc_glImage, loc_intVec] at h
    rw [locAct_mul, ← h, locAct_inv_locAct]
  obtain ⟨U, hU⟩ := exists_GL_o_of_locAct_std v _ hstd
  exact ⟨U, congrArg Units.val hU⟩

/-- **$\|\det A\|_\mathfrak p$ depends only on the local lattice $(A\mathcal O_F^N)_\mathfrak p$.** -/
theorem norm_det_eq_of_loc_eq {A₁ A₂ : GL (Fin N) F}
    (he : loc v (Lattices.latOf A₁) = loc v (Lattices.latOf A₂)) :
    ‖algebraMap F Fv A₁.val.det‖ = ‖algebraMap F Fv A₂.val.det‖ := by
  obtain ⟨U, hUv⟩ := exists_GL_o_of_loc_eq v he
  set g₁ := Matrix.GeneralLinearGroup.map (algebraMap F Fv) A₁
  set g₂ := Matrix.GeneralLinearGroup.map (algebraMap F Fv) A₂
  have hdet : algebraMap F Fv A₂.val.det = algebraMap F Fv A₁.val.det * ((U.val.det : 𝔬) : Fv) := by
    have e1 : algebraMap F Fv A₂.val.det = g₂.val.det := by rw [RingHom.map_det]; rfl
    have e2 : algebraMap F Fv A₁.val.det = g₁.val.det := by rw [RingHom.map_det]; rfl
    have e3 : ((U.val.det : 𝔬) : Fv) = (g₁⁻¹ * g₂).val.det := by
      rw [← hUv, show ((U.val.det : 𝔬) : Fv) = algebraMap 𝔬 Fv U.val.det from rfl, RingHom.map_det]; rfl
    rw [e1, e2, e3, ← det_mul, ← Units.val_mul, mul_inv_cancel_left]
  have hU1 : ‖((U.val.det : 𝔬) : Fv)‖ = 1 := norm_coe_unit v (U.isUnit.map Matrix.detMonoidHom)
  rw [hdet, norm_mul, hU1, mul_one]

/-- Local free models exist in every rank (`exists_isLocModel`; rank $0$ is trivial). -/
theorem exists_isLocModel' (L : Lat F N) : ∃ A, IsLocModel v L A := by
  rcases N with _ | n
  · refine ⟨1, fun x _ => ?_, ?_⟩
    · rw [show x = 0 from Subsingleton.elim _ _]; exact L.1.zero_mem
    · ext x
      simp only [show x = 0 from Subsingleton.elim _ _, Submodule.zero_mem]
  · exact exists_isLocModel v L

open Classical in
/-- **The local index of $L$ at $\mathfrak p$**: $\|\det A\|_\mathfrak p$ for a local basis $A$ of $L_\mathfrak p$ (`IsLocModel`), i.e.
$\mathrm{vol}(L_\mathfrak p)/\mathrm{vol}(\mathfrak o_\mathfrak p^N) = N\mathfrak p^{-\mathrm{ord}_\mathfrak p\det A}$; independent of $A$
(`locIndex_eq`). -/
def locIndex (L : Lat F N) : ℝ :=
  if h : ∃ A, IsLocModel v L A then ‖algebraMap F Fv h.choose.val.det‖ else 0

theorem locIndex_eq {L : Lat F N} {A : GL (Fin N) F} (hA : loc v (Lattices.latOf A) = loc v L.1) :
    locIndex v L = ‖algebraMap F Fv A.val.det‖ := by
  classical
  have h : ∃ A, IsLocModel v L A := exists_isLocModel' v L
  rw [locIndex, dif_pos h]
  exact norm_det_eq_of_loc_eq v (h.choose_spec.2.trans hA.symm)

theorem locIndex_pos (L : Lat F N) : 0 < locIndex v L := by
  have h : ∃ A, IsLocModel v L A := exists_isLocModel' v L
  obtain ⟨A, hA⟩ := h
  rw [locIndex_eq v hA.2]
  exact norm_pos_iff.mpr ((map_ne_zero _).mpr (A.isUnit.map Matrix.detMonoidHom).ne_zero)

/-- $\mathrm{locIndex}_\mathfrak p(L) = 1$ where $L_\mathfrak p = \mathfrak o_\mathfrak p^N$. -/
theorem locIndex_eq_one {L : Lat F N} (h : loc v L.1 = std v) : locIndex v L = 1 := by
  rw [locIndex_eq v (A := 1) (by rw [Lattices.latOf, glImage_one, loc_intVec, h]), Units.val_one, det_one, map_one,
    norm_one]

end Local

theorem locIndex_hasFiniteMulSupport (L : Lat F N) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 F) => locIndex v L :=
  (Filter.eventually_cofinite.mp (loc_eventually_std L.2)).subset fun v hv h => hv (locIndex_eq_one v h)

/-- **The index of $L$ relative to $\mathcal O_F^N$**: $\mathrm{latIndex}(L) = \prod_\mathfrak p\|\det A_\mathfrak p\|_\mathfrak p = N(\mathfrak a_L)^{-1}$,
$\mathfrak a_L = \prod_\mathfrak p\mathfrak p^{\mathrm{ord}_\mathfrak p\det A_\mathfrak p}$ ($A_\mathfrak p$ a local basis of $L_\mathfrak p$; a finite product,
`locIndex_hasFiniteMulSupport`). For $L \subseteq \mathcal O_F^N$ it is $[\mathcal O_F^N : L]^{-1}$ (cf. O'Meara 1963, §81D, 81:11–81:12, pp. 214–216: invariant factors and the index $(L : K)$). -/
@[kb "omeara1963" "§81D, p. 216 (the index (L:K) = ∏(𝔬:𝔯_i) via invariant factors, 81:11–81:12)"]
def latIndex (L : Lat F N) : ℝ := ∏ᶠ v, locIndex v L


end QuadFormsKB.Tamagawa.SiegelSpace

open NumberField IsDedekindDomain Module Matrix
open scoped nonZeroDivisors

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.Tamagawa.SiegelSpace

open QuadFormsKB.Lattices QuadFormsKB.LatCovol QuadFormsKB.SphericalUnfold QuadFormsKB.IdeleClass
open QuadFormsKB.Tamagawa.SiegelLat

variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem latOf_mul (γ A : GL (Fin N) F) : Lattices.latOf (γ * A) = glImage γ (Lattices.latOf A) := by
  rw [Lattices.latOf, Lattices.latOf, glImage_mul]

/-! ### Diagonal and presented lattices -/

/-- **The diagonal lattice** $\bigoplus_i\mathfrak a_ie_i = \{\xi : \xi_i \in \mathfrak a_i\}$ for fractional ideals $\mathfrak a_i$. -/
def diagLat (𝔞 : Fin N → FracIdeal F) : Submodule (𝓞 F) (Fin N → F) where
  carrier := {ξ | LatMem 𝔞 ξ}
  add_mem' hξ hη i := Submodule.add_mem _ (hξ i) (hη i)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hξ i := Submodule.smul_mem ((𝔞 i : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) c (hξ i)

theorem mem_diagLat {𝔞 : Fin N → FracIdeal F} {ξ : Fin N → F} :
    ξ ∈ diagLat 𝔞 ↔ ∀ i, ξ i ∈ (𝔞 i : FractionalIdeal (𝓞 F)⁰ F) := Iff.rfl

/-- The presented lattice $P(\bigoplus_i\mathfrak a_ie_i)$ is LatCovol's `presGrp P 𝔞` as an additive group. -/
theorem glImage_diagLat_toAddSubgroup (P : GL (Fin N) F) (𝔞 : Fin N → FracIdeal F) :
    (glImage P (diagLat 𝔞)).toAddSubgroup = presGrp P.val 𝔞 := by
  ext y
  simp only [Submodule.mem_toAddSubgroup, mem_glImage, mem_presGrp]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩; exact ⟨ξ, hξ, rfl⟩
  · rintro ⟨ξ, hξ, rfl⟩; exact ⟨ξ, hξ, rfl⟩

/-! ### Generators of a fractional ideal -/

/-- **A fractional ideal is $c\cdot(x_1, \dots, x_k)$** with $c \ne 0$ and $x_j \in \mathcal O_F \setminus 0$, $k \ge 1$; then
$N(\mathfrak a) = |N_{F/\mathbb Q}(c)|\,N(x_1, \dots, x_k)$. -/
theorem exists_gens (𝔞 : FracIdeal F) :
    ∃ (c : F) (k : ℕ) (x : Fin k → 𝓞 F), c ≠ 0 ∧ 0 < k ∧ (∀ j, x j ≠ 0) ∧
      (∀ y : F, y ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) ↔
        ∃ r : Fin k → 𝓞 F, y = c * algebraMap (𝓞 F) F (∑ j, r j * x j)) ∧
      idealNorm F 𝔞 = |((Algebra.norm ℚ c : ℚ) : ℝ)| * ((Ideal.span (Set.range x)).absNorm : ℝ) := by
  classical
  obtain ⟨a, I, ha, h𝔞⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (𝔞 : FractionalIdeal (𝓞 F)⁰ F)
  have ha' : algebraMap (𝓞 F) F a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr ha
  have hI : I ≠ ⊥ := by
    rintro rfl; apply 𝔞.ne_zero; rw [h𝔞, FractionalIdeal.coeIdeal_bot, mul_zero]
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  set t := s.filter (· ≠ 0)
  have hts : Ideal.span (↑t : Set (𝓞 F)) = I := by
    rw [← hs]
    refine le_antisymm (Ideal.span_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      (Ideal.span_le.mpr fun z hz => ?_)
    by_cases h : z = 0
    · rw [h]; exact zero_mem _
    · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, h⟩))
  set x : Fin t.card → 𝓞 F := fun i => (t.equivFin.symm i : 𝓞 F)
  have hrange : Set.range x = ↑t := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩; exact (t.equivFin.symm i).2
    · intro hz; exact ⟨t.equivFin ⟨z, hz⟩, by simp [x]⟩
  have hspan : Ideal.span (Set.range x) = I := by rw [hrange, hts]
  have hk : 0 < t.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h => hI (by
    rw [← hts, h, Finset.coe_empty, Ideal.span_empty]))
  refine ⟨(algebraMap (𝓞 F) F a)⁻¹, t.card, x, inv_ne_zero ha', hk,
    fun j => (Finset.mem_filter.mp (t.equivFin.symm j).2).2, fun y => ?_, ?_⟩
  · rw [h𝔞, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨z, hz, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy'
      rw [← hspan, Ideal.mem_span_range_iff_exists_fun] at hz
      obtain ⟨r, rfl⟩ := hz
      exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩
      refine ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨_, ?_, rfl⟩, rfl⟩
      rw [← hspan, Ideal.mem_span_range_iff_exists_fun]
      exact ⟨r, rfl⟩
  · unfold idealNorm
    rw [h𝔞, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm, hspan]
    push_cast
    rfl

/-! ### The local index of a presented lattice -/

section Local

variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F

theorem exists_max_norm {k : ℕ} (hk : 0 < k) (x : Fin k → 𝓞 F) :
    ∃ j, ∀ j', ‖algebraMap F Fv (algebraMap (𝓞 F) F (x j'))‖ ≤ ‖algebraMap F Fv (algebraMap (𝓞 F) F (x j))‖ := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖algebraMap F Fv (algebraMap (𝓞 F) F (x j))‖) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  exact ⟨j, fun j' => hj j' (Finset.mem_univ _)⟩

/-- **The ultrametric bound**: every element of $c\cdot(x_1, \dots, x_k)$ has $\|y\|_\mathfrak p \le \|c\,x_j\|_\mathfrak p$ for $j$ maximizing
$\|x_j\|_\mathfrak p$. -/
theorem norm_le_of_mem_gens {k : ℕ} {c : F} {x : Fin k → 𝓞 F} {S : Set F}
    (hmem : ∀ y : F, y ∈ S ↔ ∃ r : Fin k → 𝓞 F, y = c * algebraMap (𝓞 F) F (∑ j, r j * x j)) {j : Fin k}
    (hj : ∀ j', ‖algebraMap F Fv (algebraMap (𝓞 F) F (x j'))‖ ≤ ‖algebraMap F Fv (algebraMap (𝓞 F) F (x j))‖)
    {y : F} (hy : y ∈ S) :
    ‖algebraMap F Fv y‖ ≤ ‖algebraMap F Fv (c * algebraMap (𝓞 F) F (x j))‖ := by
  obtain ⟨r, rfl⟩ := (hmem y).mp hy
  rw [map_mul, map_mul, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [map_sum, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [map_mul, map_mul, norm_mul]
  have hr : ‖algebraMap F Fv (algebraMap (𝓞 F) F (r i))‖ ≤ 1 := by
    rw [← IsScalarTower.algebraMap_apply]
    exact Valued.toNormedField.norm_le_one_iff.mpr (valued_int_le_one v (r i))
  calc _ ≤ 1 * ‖algebraMap F Fv (algebraMap (𝓞 F) F (x i))‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hj i

/-- **The local index of a presented lattice**: if $a_i \in \mathfrak a_i$ has maximal $\|\cdot\|_\mathfrak p$ on $\mathfrak a_i$, then
$P\,\mathrm{diag}(a_i)$ is a local basis of $L = P(\bigoplus_i\mathfrak a_ie_i)$ at $\mathfrak p$ and
$\mathrm{locIndex}_\mathfrak p(L) = \|\det P\|_\mathfrak p\prod_i\|a_i\|_\mathfrak p$. -/
theorem locIndex_glImage_diagLat (P : GL (Fin N) F) (𝔞 : Fin N → FracIdeal F) (L : Lat F N)
    (hL : L.1 = glImage P (diagLat 𝔞)) (a : Fin N → F) (ha0 : ∀ i, a i ≠ 0)
    (ha : ∀ i, a i ∈ (𝔞 i : FractionalIdeal (𝓞 F)⁰ F))
    (hmax : ∀ i, ∀ y ∈ (𝔞 i : FractionalIdeal (𝓞 F)⁰ F), ‖algebraMap F Fv y‖ ≤ ‖algebraMap F Fv (a i)‖) :
    locIndex v L = ‖algebraMap F Fv P.val.det‖ * ∏ i, ‖algebraMap F Fv (a i)‖ := by
  have hD : IsUnit (diagonal a).det := isUnit_iff_ne_zero.mpr (by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => ha0 i)
  set D : GL (Fin N) F := Matrix.nonsingInvUnit (diagonal a) hD
  have hDv : D.val = diagonal a := rfl
  have hloc : loc v (Lattices.latOf (P * D)) = loc v L.1 := by
    rw [hL, latOf_mul, loc_glImage, loc_glImage]
    congr 1
    apply le_antisymm
    · apply loc_mono
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_glImage.mp hy
      intro i
      rw [hDv, mulVec_diagonal]
      obtain ⟨w, hw⟩ := (mem_intVec.mp hz) i
      rw [← hw, mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ w (ha i)
    · rw [Lattices.latOf, loc_glImage, loc_intVec]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      refine mem_locAct.mpr ⟨fun i => algebraMap F Fv (ξ i) / algebraMap F Fv (a i), ?_, ?_⟩
      · rw [mem_ball]
        intro i
        have hai : 0 < ‖algebraMap F Fv (a i)‖ := norm_pos_iff.mpr ((map_ne_zero _).mpr (ha0 i))
        have h1 : ‖algebraMap F Fv (ξ i) / algebraMap F Fv (a i)‖ ≤ 1 := by
          rw [norm_div]; exact (div_le_one hai).mpr (hmax i _ (hξ i))
        have := Valued.toNormedField.norm_le_one_iff.mp h1
        simpa using this
      · funext i
        rw [show (Matrix.GeneralLinearGroup.map (algebraMap F Fv) D).val = (diagonal a).map (algebraMap F Fv) from rfl,
          diagonal_map (map_zero _), mulVec_diagonal, locVec_apply]
        field_simp [(map_ne_zero (algebraMap F Fv)).mpr (ha0 i)]
  rw [locIndex_eq v hloc, Units.val_mul, det_mul, map_mul, norm_mul, hDv, det_diagonal, map_prod, norm_prod]

end Local

/-! ### The global index -/

theorem norm_algebraMap_eq_mk (v : HeightOneSpectrum (𝓞 F)) (y : F) :
    ‖algebraMap F (v.adicCompletion F) y‖ = FinitePlace.equivHeightOneSpectrum.symm v y := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.embedding_apply]
  rfl

/-- **The index of a presented lattice** (cf. O'Meara 1963, §81D, p. 216): for $L = P(\bigoplus_i\mathfrak a_ie_i)$,
$$\mathrm{latIndex}(L) = \prod_\mathfrak p\|\det A_\mathfrak p\|_\mathfrak p = \Big(|N_{F/\mathbb Q}(\det P)|\prod_iN(\mathfrak a_i)\Big)^{-1} = N(\mathfrak a_L)^{-1},$$
$\mathfrak a_L = (\det P)\prod_i\mathfrak a_i$ the index ideal of $L$ relative to $\mathcal O_F^N$. -/
@[kb "omeara1963" "§81D, p. 216 ((L:K) via invariant factors); §103, 103:1, p. 305"]
theorem latIndex_eq_inv_covol (L : Lat F N) (P : GL (Fin N) F) (𝔞 : Fin N → FracIdeal F)
    (hL : L.1 = glImage P (diagLat 𝔞)) : latIndex L = (covol P.val 𝔞)⁻¹ := by
  classical
  choose c k x hc hk hx0 hmem hnorm using fun i => exists_gens (𝔞 i)
  choose J hJ using fun (v : HeightOneSpectrum (𝓞 F)) i => exists_max_norm v (hk i) (x i)
  set e := (FinitePlace.equivHeightOneSpectrum (K := F)).symm
  have hx0' : ∀ i j, algebraMap (𝓞 F) F (x i j) ≠ 0 := fun i j =>
    (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr (hx0 i j)
  have hdet : P.val.det ≠ 0 := (P.isUnit.map Matrix.detMonoidHom).ne_zero
  -- the local factors, as functions of the finite place
  have hloc : ∀ v, locIndex v L = e v P.val.det * ∏ i, (e v (c i) * ⨆ j, e v (algebraMap (𝓞 F) F (x i j))) := by
    intro v
    rw [locIndex_glImage_diagLat v P 𝔞 L hL (fun i => c i * algebraMap (𝓞 F) F (x i (J v i)))
      (fun i => mul_ne_zero (hc i) (hx0' i _))
      (fun i => (hmem i _).mpr ⟨Pi.single (J v i) 1, by simp [Pi.single_apply]⟩)
      (fun i y hy => norm_le_of_mem_gens v (hmem i) (hJ v i) hy)]
    rw [norm_algebraMap_eq_mk]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, norm_mul, norm_algebraMap_eq_mk, norm_algebraMap_eq_mk]
    congr 1
    refine le_antisymm (le_ciSup (f := fun j => e v (algebraMap (𝓞 F) F (x i j))) (Set.finite_range _).bddAbove (J v i)) ?_
    have : Nonempty (Fin (k i)) := ⟨⟨0, hk i⟩⟩
    exact ciSup_le fun j => by rw [← norm_algebraMap_eq_mk, ← norm_algebraMap_eq_mk]; exact hJ v i j
  have hf1 : Function.HasFiniteMulSupport fun w : FinitePlace F => w P.val.det :=
    FinitePlace.hasFiniteMulSupport hdet
  have hf2 : ∀ i, Function.HasFiniteMulSupport fun w : FinitePlace F => w (c i) :=
    fun i => FinitePlace.hasFiniteMulSupport (hc i)
  have hf3 : ∀ i, Function.HasFiniteMulSupport fun w : FinitePlace F => ⨆ j, w (algebraMap (𝓞 F) F (x i j)) := by
    intro i
    have : Nonempty (Fin (k i)) := ⟨⟨0, hk i⟩⟩
    exact Function.HasFiniteMulSupport.iSup fun j => FinitePlace.hasFiniteMulSupport (hx0' i j)
  have hsup : ∀ i, ∏ᶠ w : FinitePlace F, ⨆ j, w (algebraMap (𝓞 F) F (x i j)) =
      ((Ideal.span (Set.range (x i))).absNorm : ℝ)⁻¹ := by
    intro i
    have hne : x i ≠ 0 := fun h => hx0 i ⟨0, hk i⟩ (congrFun h _)
    exact eq_inv_of_mul_eq_one_right (absNorm_mul_finprod_finitePlace_eq_one hne)
  have hf23 : ∀ i, Function.HasFiniteMulSupport fun w : FinitePlace F =>
      w (c i) * ⨆ j, w (algebraMap (𝓞 F) F (x i j)) := fun i => (hf2 i).mul (hf3 i)
  have hf4 : Function.HasFiniteMulSupport fun w : FinitePlace F =>
      ∏ i, (w (c i) * ⨆ j, w (algebraMap (𝓞 F) F (x i j))) :=
    Function.HasFiniteMulSupport.prod (f := fun i (w : FinitePlace F) => w (c i) * ⨆ j, w (algebraMap (𝓞 F) F (x i j)))
      hf23 _
  unfold latIndex
  rw [finprod_congr hloc, finprod_comp_equiv e (f := fun w : FinitePlace F =>
      w P.val.det * ∏ i, (w (c i) * ⨆ j, w (algebraMap (𝓞 F) F (x i j)))),
    finprod_mul_distrib hf1 hf4,
    finprod_prod_comm _ (fun (w : FinitePlace F) i => w (c i) * ⨆ j, w (algebraMap (𝓞 F) F (x i j)))
      (fun i _ => hf23 i), FinitePlace.prod_eq_inv_abs_norm hdet]
  simp_rw [finprod_mul_distrib (hf2 _) (hf3 _), FinitePlace.prod_eq_inv_abs_norm (hc _), hsup]
  rw [covol, mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  · push_cast; rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [hnorm i, mul_inv]
    push_cast; rfl


end QuadFormsKB.Tamagawa.SiegelSpace
