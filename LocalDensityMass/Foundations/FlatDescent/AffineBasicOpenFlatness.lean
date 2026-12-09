import LocalDensityMass.Foundations.FlatDescent.PrincipalLocalizationFlatness
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! Both principal-open Gamma scalar maps and the entire preimage restriction
are compared before promoting canonical localization flatness to scheme Flat. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace LocalDensityMass.AffineBasicOpenFlatness

/-- Flatness of the full section hom gives affine restriction flatness. -/
theorem flat_resLE {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U)
    (h : RingHom.Flat (f.appLE U V e).hom) : Flat (f.resLE U V e) := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffine V.toScheme := hV
  apply (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mpr
  letI : (RingHom.toMorphismProperty RingHom.Flat).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Flat.respectsIso
  exact (MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty RingHom.Flat)
    (arrowResLEAppIso f U V e)).mpr h

/-- The basic-open map is the away map on both Gamma rings. -/
theorem flat_basicOpen_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) (a : Γ(Y,U))
    (h : letI : Algebra Γ(Y,U) Γ(X,f ⁻¹ᵁ U) :=
        (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.toAlgebra
      RingHom.Flat (LocalizedPolynomialCoordinates.coordinateMap
        Γ(Y,U) Γ(X,f ⁻¹ᵁ U) a).toRingHom) :
    RingHom.Flat (f.appLE (Y.basicOpen a)
      (X.basicOpen (f.appLE U (f ⁻¹ᵁ U) le_rfl a)) (by simp [Scheme.Hom.appLE])).hom := by
  letI : Algebra Γ(Y,U) Γ(X,f ⁻¹ᵁ U) :=
    (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  letI := hU.isLocalization_basicOpen a
  letI : IsLocalization.Away (algebraMap Γ(Y,U) Γ(X,f ⁻¹ᵁ U) a)
      Γ(X,X.basicOpen (f.appLE U (f ⁻¹ᵁ U) le_rfl a)) := by
    change IsLocalization.Away (f.appLE U (f ⁻¹ᵁ U) le_rfl a) _
    exact hV.isLocalization_basicOpen _
  rw [IsAffineOpen.appLE_eq_away_map f hU hV]
  exact PrincipalLocalizationFlatness.flat_map Γ(Y,U) Γ(X,f ⁻¹ᵁ U) a
    Γ(Y,Y.basicOpen a) Γ(X,X.basicOpen (f.appLE U (f ⁻¹ᵁ U) le_rfl a)) h

/-- Flatness on the entire preimage of THIS target basic open. -/
theorem flat_basicOpen_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) (a : Γ(Y,U))
    (h : letI : Algebra Γ(Y,U) Γ(X,f ⁻¹ᵁ U) :=
        (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.toAlgebra
      RingHom.Flat (LocalizedPolynomialCoordinates.coordinateMap
        Γ(Y,U) Γ(X,f ⁻¹ᵁ U) a).toRingHom) :
    Flat (pullback.fst (Y.basicOpen a).ι f) := by
  letI : MorphismProperty.RespectsIso (@Flat.{u}) :=
    MorphismProperty.RespectsIso.mk _
      (fun e g hg => by letI := hg; exact inferInstanceAs (Flat (e.hom ≫ g)))
      (fun e g hg => by letI := hg; exact inferInstanceAs (Flat (g ≫ e.hom)))
  have hP : f ⁻¹ᵁ Y.basicOpen a = X.basicOpen (f.appLE U (f ⁻¹ᵁ U) le_rfl a) := by
    simpa only [Scheme.Hom.app_eq_appLE] using f.preimage_basicOpen a
  have hF := flat_resLE f (hU.basicOpen a)
    (hV.basicOpen (f.appLE U (f ⁻¹ᵁ U) le_rfl a))
    (by simp [Scheme.Hom.appLE]) (flat_basicOpen_appLE f hU hV a h)
  have hR : Flat (f ∣_ Y.basicOpen a) := by
    have heq : (X.isoOfEq hP.symm).hom ≫ (f ∣_ Y.basicOpen a) =
        f.resLE (Y.basicOpen a)
          (X.basicOpen (f.appLE U (f ⁻¹ᵁ U) le_rfl a)) (by simp [Scheme.Hom.appLE]) := by
      rw [Scheme.isoOfEq_hom]
      rfl
    rw [← heq] at hF
    exact (MorphismProperty.cancel_left_of_respectsIso @Flat _ _).mp hF
  let e := (isPullback_morphismRestrict f (Y.basicOpen a)).isoPullback
  have he : e.hom ≫ pullback.fst (Y.basicOpen a).ι f = f ∣_ Y.basicOpen a := by
    simp only [e, IsPullback.isoPullback_hom_fst]
  rw [← he] at hR
  exact (MorphismProperty.cancel_left_of_respectsIso @Flat _ _).mp hR
end LocalDensityMass.AffineBasicOpenFlatness
