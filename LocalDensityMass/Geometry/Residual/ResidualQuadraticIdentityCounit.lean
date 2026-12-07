import LocalDensityMass.Foundations.OrthogonalGroups.ReducedQuadraticGroup
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalAffinePoints
import LocalDensityMass.Geometry.Smoothening.QuadraticOrthogonalTangent

/-! The target identity actions equal its represented counits. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The entire full-group counit is the represented identity map. -/
theorem residualQuadratic_actualCounit (i : ℕ) :
    letI := L.residualModule D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
      L.residualQuadraticGroup D i
    AffineEtaleReduction.counit (A := κ) (L.residualQuadraticRing D i) =
      QuadraticOrthogonal.identityCoordinateMap (B := κ)
        (L.residualQuadraticBasis D i) (L.residualQuadratic D i) := by
  letI := L.residualModule D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
    L.residualQuadraticGroup D i
  apply (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i)).injective
  exact (QuadraticOrthogonal.represented_counit (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i)).trans
      ((QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i)).apply_symm_apply 1).symm

/-- The reduced identity acts on every full coordinate by the same whole
nilradical quotient, with no point-detection or chosen comparison. -/
theorem residualReducedQuadratic_actualCounit_quotient (i : ℕ) :
    letI := L.residualModule D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
      L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i)).comp
      (L.residualReducedQuadraticQuotient D i) =
      QuadraticOrthogonal.identityCoordinateMap (B := κ)
        (L.residualQuadraticBasis D i) (L.residualQuadratic D i) := by
  letI := L.residualModule D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
    L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  let q := L.residualReducedQuadraticQuotient D i
  letI : IsMonHom (AffineEtaleReduction.affineMap q) := by
    have hf : AffineEtaleReduction.affineMap q = L.residualReducedQuadraticInclusionOver D i := by
      apply Over.OverMorphism.ext
      rfl
    exact hf.symm ▸ L.residualReducedQuadraticInclusion_isMonHom D i
  exact (AffineEtaleReduction.counit_comp (L.residualQuadraticRing D i) q).trans
    (L.residualQuadratic_actualCounit D i)

end LocalDensityMass.BasedLattice
