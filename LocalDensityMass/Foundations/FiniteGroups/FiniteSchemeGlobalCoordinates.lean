import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeGlobalFinite
import LocalDensityMass.Foundations.Smoothness.FiniteEtaleGroupQuotient
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic

/-! Finite scheme targets recover their whole global algebra over the
base. Geometric etaleness is expressed by its defining condition on
all affine-open section maps, since the scheme Etale class is outside the
approved import closure. No affine or coordinate-model input is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.ComponentAffine
universe u
variable {k : Type u} [CommRing k]
variable (E : Over (Spec (CommRingCat.of k)))

/-- The exact defining geometric etale condition gives etaleness of the literal
whole global algebra. The target supplies ALL affine-open maps, not coordinates. -/
theorem scheme_globalEtale [IsAffine E.left]
    (hE : ∀ {U : (Spec (CommRingCat.of k)).Opens} (_ : IsAffineOpen U)
      {V : E.left.Opens} (_ : IsAffineOpen V) (e : V ≤ E.hom ⁻¹ᵁ U),
      (E.hom.appLE U V e).hom.Etale) :
    Algebra.Etale k (NaiveOrthogonal.globalRing E) := by
  have h := hE (isAffineOpen_top _) (V := E.hom ⁻¹ᵁ ⊤)
    (by simpa only [Scheme.Hom.preimage_top] using isAffineOpen_top E.left) le_rfl
  have hi := RingHom.Etale.of_bijective
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.bijective
  apply RingHom.etale_algebraMap.mp
  change (NaiveOrthogonal.globalHomEquiv E.left (.of k) E.hom).hom.Etale
  rw [NaiveOrthogonal.globalHomEquiv_eq]
  have ht : E.hom.appTop.hom.Etale := by
    change (E.hom.app ⊤).hom.Etale
    rw [Scheme.Hom.app_eq_appLE]
    exact h
  exact RingHom.Etale.stableUnderComposition _ _ hi ht

end LocalDensityMass.ComponentAffine
