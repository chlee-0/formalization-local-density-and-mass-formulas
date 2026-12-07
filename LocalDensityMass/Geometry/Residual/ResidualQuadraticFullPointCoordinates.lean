import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionFullPointEvaluation

/-! Reduced-point to full-coordinate comparison. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (T : Type u) [CommRing T] [Algebra κ T]

/-- The whole reduced point represents exactly its full quotient coordinates. -/
theorem residualReducedQuadraticFullPointHom_coordinates
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    L.residualReducedQuadraticFullPointHom D i T p =
      QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
        ((AffineEtaleReduction.coordinates (L.residualReducedQuadraticRing D i) p).comp
          (L.residualReducedQuadraticQuotient D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  let c := AffineEtaleReduction.coordinates (L.residualReducedQuadraticRing D i) p
  let q := L.residualReducedQuadraticQuotient D i
  have hq : AffineEtaleReduction.affineMap q = L.residualReducedQuadraticInclusionOver D i := by
    apply Over.OverMorphism.ext
    rfl
  have hp : AffineEtaleReduction.affineMap c = p :=
    AffineEtaleReduction.affineMap_coordinates (L.residualReducedQuadraticRing D i) p
  have hcomp : p ≫ L.residualReducedQuadraticInclusionOver D i =
      AffineEtaleReduction.affineMap c ≫ AffineEtaleReduction.affineMap q :=
    (congrArg (fun g => g ≫ L.residualReducedQuadraticInclusionOver D i) hp.symm).trans
      (congrArg (fun g => AffineEtaleReduction.affineMap c ≫ g) hq.symm)
  have hc : AffineEtaleReduction.coordinates (L.residualQuadraticRing D i)
      (p ≫ L.residualReducedQuadraticInclusionOver D i) = c.comp q :=
    (congrArg (fun t : AffineEtaleReduction.affine (A := κ) T ⟶
        AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i) =>
      AffineEtaleReduction.coordinates (L.residualQuadraticRing D i) t) hcomp).trans
      ((AffineEtaleReduction.coordinates_comp (L.residualQuadraticRing D i)
        c (AffineEtaleReduction.affineMap q)).trans
          (congrArg (fun f => c.comp f)
            (AffineEtaleReduction.coordinates_affineMap (L.residualQuadraticRing D i) q)))
  change QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (p ≫ L.residualReducedQuadraticInclusionOver D i) = _
  exact (QuadraticOrthogonal.affinePointsMulEquiv_coordinates (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (p ≫ L.residualReducedQuadraticInclusionOver D i)).trans
      (congrArg (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i)) hc)

/-- Each forward/inverse polynomial generator has its full-array value. -/
theorem residualReducedQuadraticFullPointHom_coordinate
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ Over.mk (L.residualReducedQuadraticProjection D i))
    (s : Bool) (a b : Fin (L.residualDimension D i)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    AffineEtaleReduction.coordinates (L.residualReducedQuadraticRing D i) p
      (L.residualReducedQuadraticQuotient D i
        (Ideal.Quotient.mk _ (MvPolynomial.X (s,a,b)))) =
      if s then (L.residualReducedQuadraticFullPointHom D i T p).val.inverse a b
      else (L.residualReducedQuadraticFullPointHom D i T p).val.matrix a b := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  have h := L.residualReducedQuadraticFullPointHom_coordinates D i T p
  cases s <;> rw [h] <;> rfl

end LocalDensityMass.BasedLattice
