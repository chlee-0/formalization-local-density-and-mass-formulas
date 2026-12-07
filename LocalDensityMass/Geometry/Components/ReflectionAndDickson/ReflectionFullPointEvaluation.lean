import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionCoordinatePoint
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUniversalUnitTriangle
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalAffinePoints

/-! The reduced target is compared with full matrices through its
inclusion. No receiving reducedness is used. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (T : Type u) [CommRing T] [Algebra κ T]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B

/-- The reduced-to-full inclusion gives a point hom on every algebra. -/
def residualReducedQuadraticFullPointHom :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  (AffineEtaleReduction.affine (A := κ) T ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) →*
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI := L.residualReducedQuadraticInclusion_isMonHom D i
  letI : GrpObj (Over.mk (QuadraticOrthogonal.projection
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i))) :=
    QuadraticOrthogonal.groupObject (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
  let fullEquiv :
      (AffineEtaleReduction.affine (A := κ) T ⟶ Over.mk (L.residualQuadraticProjection D i)) ≃*
        QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T :=
    (L.residualQuadraticSchemePointsMulEquiv D i (AffineEtaleReduction.affine (A := κ) T)).trans
      (QuadraticOrthogonal.pointMapMulEquiv (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (NaiveOrthogonal.affineGlobalEquiv T))
  exact
    { toFun := fun p => fullEquiv (p ≫ L.residualReducedQuadraticInclusionOver D i)
      map_one' := by
        have h : (1 : AffineEtaleReduction.affine (A := κ) T ⟶
            Over.mk (L.residualReducedQuadraticProjection D i)) ≫
            L.residualReducedQuadraticInclusionOver D i =
            (1 : AffineEtaleReduction.affine (A := κ) T ⟶
              Over.mk (L.residualQuadraticProjection D i)) := MonObj.one_comp _
        exact (congrArg (fun z => fullEquiv z) h).trans fullEquiv.map_one
      map_mul' := fun p q => by
        have h := MonObj.mul_comp p q (L.residualReducedQuadraticInclusionOver D i)
        exact (congrArg (fun z => fullEquiv z) h).trans
          (fullEquiv.map_mul (p ≫ L.residualReducedQuadraticInclusionOver D i)
            (q ≫ L.residualReducedQuadraticInclusionOver D i)) }

/-- The whole reduced universal family has exactly its full coordinate arrays. -/
theorem reflectionReducedFullPoint
    (parameterMap : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  L.residualReducedQuadraticFullPointHom D i T
      (AffineEtaleReduction.affineMap parameterMap ≫ L.reflectionUniversalUnitMorphism D i) =
    QuadraticOrthogonal.represented (T := T) (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (parameterMap.comp (L.reflectionUniversalUnitCoordinates D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  let fullEquiv :
      (AffineEtaleReduction.affine (A := κ) T ⟶ Over.mk (L.residualQuadraticProjection D i)) ≃*
        QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T :=
    (L.residualQuadraticSchemePointsMulEquiv D i (AffineEtaleReduction.affine (A := κ) T)).trans
      (QuadraticOrthogonal.pointMapMulEquiv (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (NaiveOrthogonal.affineGlobalEquiv T))
  have h : (AffineEtaleReduction.affineMap parameterMap ≫
      L.reflectionUniversalUnitMorphism D i) ≫ L.residualReducedQuadraticInclusionOver D i =
      AffineEtaleReduction.affineMap (parameterMap.comp (L.reflectionUniversalUnitCoordinates D i)) := by
    rw [Category.assoc, L.reflectionUniversalUnitMorphism_full D i]
    exact (AffineEtaleReduction.affineMap_comp
      (L.reflectionUniversalUnitCoordinates D i) parameterMap).symm
  change fullEquiv ((AffineEtaleReduction.affineMap parameterMap ≫
    L.reflectionUniversalUnitMorphism D i) ≫ L.residualReducedQuadraticInclusionOver D i) = _
  have haffine : fullEquiv (AffineEtaleReduction.affineMap
      (parameterMap.comp (L.reflectionUniversalUnitCoordinates D i))) =
      QuadraticOrthogonal.represented (T := T) (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (parameterMap.comp (L.reflectionUniversalUnitCoordinates D i)) := by
    change QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (AffineEtaleReduction.affineMap
        (parameterMap.comp (L.reflectionUniversalUnitCoordinates D i))) = _
    exact QuadraticOrthogonal.affinePointsMulEquiv_affineMap _ _ _
  exact (congrArg (fun z => fullEquiv z) h).trans haffine

/-- The reduced coordinate reflection has both arrays of the symmetry. -/
theorem reflectionReducedFullPoint_coordinate
    (hi : i ∈ L.residualIndices D) (x : Fin n → T)
    (hx : IsUnit (MvPolynomial.aeval x (MvPolynomial.map D.reduction
      (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero)))) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  L.residualReducedQuadraticFullPointHom D i T
      (AffineEtaleReduction.affineMap (L.reflectionCoordinateParameter D i hi T x hx) ≫
        L.reflectionUniversalUnitMorphism D i) =
    L.reflectionCoordinateUnitPoint D i hi T x hx := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  exact (L.reflectionReducedFullPoint D i T
    (L.reflectionCoordinateParameter D i hi T x hx)).trans
      (L.reflectionCoordinateUnitPoint_eq_represented D i hi T x hx)

/-- The genuine reduced group product maps to the same full left-centered arrays. -/
theorem reflectionReducedFullPoint_leftCentered
    (η₀ η₁ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  L.residualReducedQuadraticFullPointHom D i T
      ((AffineEtaleReduction.affineMap η₀ ≫ L.reflectionUniversalUnitMorphism D i)⁻¹ *
        (AffineEtaleReduction.affineMap η₁ ≫ L.reflectionUniversalUnitMorphism D i)) =
    (QuadraticOrthogonal.represented (T := T) (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (η₀.comp (L.reflectionUniversalUnitCoordinates D i)))⁻¹ *
    QuadraticOrthogonal.represented (T := T) (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (η₁.comp (L.reflectionUniversalUnitCoordinates D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  rw [map_mul, map_inv, L.reflectionReducedFullPoint D i T η₀,
    L.reflectionReducedFullPoint D i T η₁]

end LocalDensityMass.BasedLattice
