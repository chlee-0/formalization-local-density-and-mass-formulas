import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BigCellTranslationsUnipotentParabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-! # The Levi retraction (background for Milne 17.61(a))

For a cocharacter `l` of `G = Spec H` over a commutative ring `R`, the limit `g ↦ lim_{t→0}
l(t) g l(t)⁻¹` is a retraction of the dynamic parabolic `P(l)` onto the Levi subgroup `Z(l)`
(`limit`, `limit_mem_levi`, `limit_of_mem_levi`). Its comorphism
`leviRetraction l : H ⧸ I(Z(l)) → H ⧸ I(P(l))` is the descent of the limit of the universal
point of `P(l)`; it satisfies `i* ∘ r* = id` for the closed embedding `i : Z(l) → P(l)`
(`leviInclusion_comp_leviRetraction`), so it is injective, and connectedness of `Spec O(P(l))`
passes to `Spec O(Z(l))` (`connectedSpace_quotient_levi_of_parabolic`). Whole defining ideals. No
field, smoothness or reductivity hypothesis.
-/

open WithConv TauCeti TauCeti.Cocharacter

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section Levi

variable {R : Type*} {H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- A point killing the whole defining ideal of `Z(l)` lies in `Z(l)`. -/
theorem mem_levi_of_forall_mem_eq_zero (l : H →ₐc[R] LaurentPolynomial R) {C : Type*}
    [CommRing C] [Algebra R C] (a : H →ₐ[R] C)
    (ha : ∀ x ∈ (leviDefiningHopfIdeal l).toIdeal, a x = 0) : toConv a ∈ levi C l := by
  have hq : toConv a ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
      (leviDefiningHopfIdeal l) (CommAlgCat.of R C) := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    exact ha x (HopfIdeal.mem_toIdeal.mpr hx)
  rwa [quotientPointsSubgroup_leviDefiningHopfIdeal] at hq

/-- A point of `Z(l)` kills the whole defining ideal of `Z(l)`. -/
theorem forall_mem_eq_zero_of_mem_levi (l : H →ₐc[R] LaurentPolynomial R) {C : Type*}
    [CommRing C] [Algebra R C] (a : H →ₐ[R] C) (ha : toConv a ∈ levi C l) :
    ∀ x ∈ (leviDefiningHopfIdeal l).toIdeal, a x = 0 := by
  have hq : toConv a ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
      (leviDefiningHopfIdeal l) (CommAlgCat.of R C) := by
    rw [quotientPointsSubgroup_leviDefiningHopfIdeal]
    exact ha
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hq
  intro x hx
  exact hq x (HopfIdeal.mem_toIdeal.mp hx)

/-- `I(P(l)) ≤ I(Z(l))`: the universal point of `Z(l)` lies in `P(l)`. -/
theorem parabolic_toIdeal_le_levi_toIdeal (l : H →ₐc[R] LaurentPolynomial R) :
    (parabolicDefiningHopfIdeal l).toIdeal ≤ (leviDefiningHopfIdeal l).toIdeal := by
  intro x hx
  have hZ : toConv (Ideal.Quotient.mkₐ R (leviDefiningHopfIdeal l).toIdeal) ∈
      levi (H ⧸ (leviDefiningHopfIdeal l).toIdeal) l :=
    mem_levi_of_forall_mem_eq_zero l _ fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have h0 := forall_mem_eq_zero_of_mem_parabolic l _ (levi_le_parabolic hZ) x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

/-- The comorphism `i* : O(P(l)) → O(Z(l))` of the inclusion `Z(l) ⊆ P(l)`. -/
noncomputable def leviInclusion (l : H →ₐc[R] LaurentPolynomial R) :
    H ⧸ (parabolicDefiningHopfIdeal l).toIdeal →ₐ[R]
      H ⧸ (leviDefiningHopfIdeal l).toIdeal :=
  Ideal.quotientMapₐ _ (AlgHom.id R H) (parabolic_toIdeal_le_levi_toIdeal l)

/-- The universal point of `P(l)`. -/
theorem mkₐ_mem_parabolic (l : H →ₐc[R] LaurentPolynomial R) :
    toConv (Ideal.Quotient.mkₐ R (parabolicDefiningHopfIdeal l).toIdeal) ∈
      parabolic (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) l :=
  mem_parabolic_of_forall_mem_eq_zero l _ fun _ hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hy

/-- The limit of the universal point of `P(l)`, a point of `Z(l)` with values in `O(P(l))`. -/
noncomputable def limitUniversal (l : H →ₐc[R] LaurentPolynomial R) :
    H →ₐ[R] H ⧸ (parabolicDefiningHopfIdeal l).toIdeal :=
  (limit (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) l ⟨_, mkₐ_mem_parabolic l⟩).ofConv

/-- **The Levi retraction** `r* : O(Z(l)) → O(P(l))`, comorphism of `lim : P(l) → Z(l)`. -/
noncomputable def leviRetraction (l : H →ₐc[R] LaurentPolynomial R) :
    H ⧸ (leviDefiningHopfIdeal l).toIdeal →ₐ[R]
      H ⧸ (parabolicDefiningHopfIdeal l).toIdeal :=
  Ideal.Quotient.liftₐ _ (limitUniversal l) fun x hx ↦
    forall_mem_eq_zero_of_mem_levi l (limitUniversal l)
      (by rw [limitUniversal, toConv_ofConv]; exact limit_mem_levi _) x hx

/-- **Retraction identity** `i* ∘ r* = id`, i.e. `lim ∘ incl = id` on `Z(l)`. -/
theorem leviInclusion_comp_leviRetraction (l : H →ₐc[R] LaurentPolynomial R) :
    (leviInclusion l).comp (leviRetraction l) = AlgHom.id R _ := by
  apply Ideal.Quotient.algHom_ext R
  have hmk : (leviInclusion l).comp
      (Ideal.Quotient.mkₐ R (parabolicDefiningHopfIdeal l).toIdeal) =
      Ideal.Quotient.mkₐ R (leviDefiningHopfIdeal l).toIdeal := AlgHom.ext fun _ ↦ rfl
  have hZ : toConv (Ideal.Quotient.mkₐ R (leviDefiningHopfIdeal l).toIdeal) ∈
      levi (H ⧸ (leviDefiningHopfIdeal l).toIdeal) l :=
    mem_levi_of_forall_mem_eq_zero l _ fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hv : AlgHom.mapValue (leviInclusion l)
      (toConv (Ideal.Quotient.mkₐ R (parabolicDefiningHopfIdeal l).toIdeal)) =
      toConv (Ideal.Quotient.mkₐ R (leviDefiningHopfIdeal l).toIdeal) := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, hmk]
  have key : AlgHom.mapValue (leviInclusion l)
      (limit (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) l ⟨_, mkₐ_mem_parabolic l⟩) =
      toConv (Ideal.Quotient.mkₐ R (leviDefiningHopfIdeal l).toIdeal) := by
    rw [mapValue_limit]
    have hx : (⟨AlgHom.mapValue (leviInclusion l)
        (toConv (Ideal.Quotient.mkₐ R (parabolicDefiningHopfIdeal l).toIdeal)),
        parabolic_le_comap (leviInclusion l) (mkₐ_mem_parabolic l)⟩ :
          parabolic (H ⧸ (leviDefiningHopfIdeal l).toIdeal) l) =
        ⟨toConv (Ideal.Quotient.mkₐ R (leviDefiningHopfIdeal l).toIdeal),
          levi_le_parabolic hZ⟩ :=
      Subtype.ext hv
    exact (congrArg (limit (H ⧸ (leviDefiningHopfIdeal l).toIdeal) l) hx).trans
      (limit_of_mem_levi hZ)
  rw [AlgHom.comp_assoc, leviRetraction, Ideal.Quotient.liftₐ_comp, AlgHom.id_comp,
    limitUniversal]
  have h := congrArg ofConv key
  rw [AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv] at h
  exact h

/-- The Levi retraction is injective. -/
theorem leviRetraction_injective (l : H →ₐc[R] LaurentPolynomial R) :
    Function.Injective (leviRetraction l) := by
  intro a b h
  exact (DFunLike.congr_fun (leviInclusion_comp_leviRetraction l) a).symm.trans
    ((congrArg (leviInclusion l) h).trans
      (DFunLike.congr_fun (leviInclusion_comp_leviRetraction l) b))

/-- **Connectedness passes from `P(l)` to `Z(l)`.** -/
theorem connectedSpace_quotient_levi_of_parabolic (l : H →ₐc[R] LaurentPolynomial R)
    [ConnectedSpace (PrimeSpectrum (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal))] :
    ConnectedSpace (PrimeSpectrum (H ⧸ (leviDefiningHopfIdeal l).toIdeal)) :=
  RingHom.connectedSpace_primeSpectrum_of_injective (leviRetraction l).toRingHom
    (leviRetraction_injective l)

end Levi

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
