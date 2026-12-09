import LocalDensityMass.Foundations.OrthogonalGroups.CharacteristicTwoSymmetry
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalAffinePoints
import LocalDensityMass.Foundations.OrthogonalGroups.ReducedQuadraticGroup

/-! Same reduced H_i field-point group acts faithfully through its full
forward/inverse matrices. Entire old coordinate and symmetry values are retained. -/
noncomputable section
open Module TensorProduct CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [Field K] [Algebra κ K]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

set_option maxRecDepth 1024 in
/-- True reduced-to-full field-point hom, using group-scheme inclusion. -/
def residualReducedFullPointHom (i : ℕ) :
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) →*
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K := by
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : GrpObj (Over.mk (QuadraticOrthogonal.projection (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i))) := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticInclusion_isMonHom D i
  let incl : (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) →*
      (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualQuadraticProjection D i)) :=
    { toFun p := p ≫ L.residualReducedQuadraticInclusionOver D i
      map_one' := MonObj.one_comp _
      map_mul' := fun p q => MonObj.mul_comp p q _ }
  exact (QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (T := K)).toMonoidHom.comp incl

/-- Whole inclusion is Mono, so both full arrays detect every field point. -/
theorem residualReducedFullPointHom_injective (i : ℕ) :
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    Function.Injective (L.residualReducedFullPointHom D (K := K) i) := by
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : GrpObj (Over.mk (QuadraticOrthogonal.projection (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i))) := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticInclusion_mono D i
  intro p q hpq
  set_option maxRecDepth 1024 in
  exact by
    have hinc := (QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (T := K)).injective hpq
    exact (cancel_mono (L.residualReducedQuadraticInclusionOver D i)).mp hinc

/-- Every old full field-point coordinate returns exact same matrices. -/
theorem residualReducedFullPointHom_pointCoordinates (i : ℕ) :
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    ∀ g : QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K,
      L.residualReducedFullPointHom D i
        (AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D i K g)) = g := by
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : GrpObj (Over.mk (QuadraticOrthogonal.projection (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i))) := L.residualQuadraticGroup D i
  intro g
  change QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (AffineEtaleReduction.affineMap
      (L.residualReducedQuadraticPointCoordinates D i K g) ≫ L.residualReducedQuadraticInclusionOver D i) = g
  change QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (AffineEtaleReduction.affineMap
      (L.residualReducedQuadraticPointCoordinates D i K g) ≫
      AffineEtaleReduction.affineMap (L.residualReducedQuadraticQuotient D i)) = g
  have hcomp := (AffineEtaleReduction.affineMap_comp
    (L.residualReducedQuadraticQuotient D i)
    (L.residualReducedQuadraticPointCoordinates D i K g)).symm.trans
      (congrArg (fun f => AffineEtaleReduction.affineMap f)
        (L.residualReducedQuadraticPointCoordinates_comp D i K g))
  exact (congrArg (fun p => QuadraticOrthogonal.affinePointsMulEquiv
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i) p) hcomp).trans
    ((QuadraticOrthogonal.affinePointsMulEquiv_affineMap _ _ _).trans
      ((QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i)).apply_symm_apply g))

/-- Same literal reduced field group is genuinely equivalent to the full matrices. -/
def residualReducedFullPointMulEquiv (i : ℕ) :
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) ≃*
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K := by
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  exact MulEquiv.ofBijective (L.residualReducedFullPointHom D i)
    ⟨L.residualReducedFullPointHom_injective D i,
      fun g => ⟨AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D i K g),
        L.residualReducedFullPointHom_pointCoordinates D i g⟩⟩

/-- Reduced symmetry has the same full generator value. -/
theorem residualReducedFullPointHom_symmetry (i : ℕ) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    ∀ (v : K ⊗[κ] L.Residual D i)
      (hv : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) v ≠ 0),
      L.residualReducedFullPointHom D i (AffineEtaleReduction.affineMap
        (QuadraticOrthogonal.reducedSymmetryCoordinates (L.residualQuadraticBasis D i)
          (L.residualQuadratic D i) v hv)) =
        QuadraticOrthogonal.symmetryPoint (L.residualQuadraticBasis D i) (L.residualQuadratic D i) v hv := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  intro v hv
  exact L.residualReducedFullPointHom_pointCoordinates D i
    (QuadraticOrthogonal.symmetryPoint (L.residualQuadraticBasis D i) (L.residualQuadratic D i) v hv)

end LocalDensityMass.BasedLattice
