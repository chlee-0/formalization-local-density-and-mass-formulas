import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramPointComparison
import LocalDensityMass.Invariants.StageTranslationCompatibility

/-! The group law on the integral points of `eq:smooth-model-density`. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open CategoryTheory AlgebraicGeometry AffineEtaleReduction
open scoped CategoryTheory.MonObj

attribute [local instance] Over.cartesianMonoidalCategory

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- The retained Cho left translation is left matrix multiplication on the
Gram fibre. -/
theorem choRelativeGramPointEquiv_left
    (g x : L.wholeRhoFibreRing D →ₐ[A] A) :
    (choRelativeGramPointEquiv L D m hm (L.densityStageLeftEquiv D m hm A g x)).val =
      (choRelativeGramPointEquiv L D m hm g).val * (choRelativeGramPointEquiv L D m hm x).val := by
  letI gramChoStageGroup : GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
    (L.geometricDilatationStage D m).group
  let e := L.densityFromStagePointEquiv D m hm A
  letI gramChoStageSmooth : Smooth (affine (A := A) A).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI gramChoStageNaiveGroup := NaiveOrthogonal.groupObject L.gram
  let f := (L.geometricDilatationSource_smoothPointsMulEquiv D m (affine (A := A) A)).trans
    (NaiveOrthogonal.affinePointsMulEquiv L.gram A)
  have hPoint (p : L.wholeRhoFibreRing D →ₐ[A] A) :
      (choRelativeGramPointEquiv L D m hm p).val = (f (e.symm p)).matrix := rfl
  simp only [hPoint]
  change (f (e.symm (e (e.symm g * e.symm x)))).matrix =
    (f (e.symm g)).matrix * (f (e.symm x)).matrix
  rw [e.symm_apply_apply, map_mul, NaiveOrthogonal.Point.mul_matrix]

end LocalDensityMass.Manuscript.Section08
