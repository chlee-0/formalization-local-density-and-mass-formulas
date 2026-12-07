import LocalDensityMass.Geometry.Residual.LinearAlgebraOddSymplecticComparison

/-! Reduced identity and symmetry coordinates retain the categorical group operations and exact quotient transvection. -/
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

/-- The canonical full identity coordinates are the reduced scheme unit. -/
theorem residualReducedPointCoordinates_one (i : ℕ) :
    letI := L.residualModule D i
    letI := L.residualReducedQuadraticGroup D i
    AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D i K 1) =
      (1 : AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) := by
  letI := L.residualModule D i
  letI := L.residualReducedQuadraticGroup D i
  letI := L.residualQuadraticGroup D i
  letI : GrpObj (Over.mk (QuadraticOrthogonal.projection (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i))) := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticInclusion_mono D i
  letI := L.residualReducedQuadraticInclusion_isMonHom D i
  apply (cancel_mono (L.residualReducedQuadraticInclusionOver D i)).mp
  rw [MonObj.one_comp]
  change AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D i K 1) ≫
    AffineEtaleReduction.affineMap (L.residualReducedQuadraticQuotient D i) = _
  rw [← AffineEtaleReduction.affineMap_comp,L.residualReducedQuadraticPointCoordinates_comp]
  set_option maxRecDepth 1024 in
  exact by
    let e := QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (T := K)
    have hone : (1 : QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) K) = e 1 := by
      exact e.map_one.symm
    have he : e (AffineEtaleReduction.affineMap
        ((QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
          (L.residualQuadratic D i)).symm 1)) = e 1 :=
      (QuadraticOrthogonal.affinePointsMulEquiv_affineMap (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) _).trans
        (((QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
          (L.residualQuadratic D i)).apply_symm_apply 1).trans hone)
    exact e.injective he

/-- Same reduced field symmetry has the exact generator value in the faithful
polar quotient group, on the old representative and both old inverse actions. -/
theorem residualReducedOddPolarHom_symmetry_shift (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    ∀ (r : K ⊗[κ] L.Residual D i)
      (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0)
      (v : K ⊗[κ] L.Residual D i) (a c : K) (hc : c ≠ 0)
      (hshift : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) (v+a•r) = c⁻¹),
      L.residualReducedOddPolarHom D i ho r hQr hr
        (AffineEtaleReduction.affineMap (QuadraticOrthogonal.reducedSymmetryCoordinates
          (L.residualQuadraticBasis D i) (L.residualQuadratic D i) (v+a•r)
          (hshift.symm ▸ inv_ne_zero hc))) =
        Quadratic.polarTransvection (Quadratic.quotientPolar
          (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr)
          (Quadratic.quotientPolar_isAlt _ r hr) ((Quadratic.radicalLine (K := K) r).mkQ v) c := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  intro r hQr hr v a c hc hshift
  have h := L.residualReducedOddPolarHom_pointCoordinates D (K := K) i ho r hQr hr
    (QuadraticOrthogonal.symmetryPoint (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      (v+a•r) (hshift.symm ▸ inv_ne_zero hc))
  apply Subtype.ext
  exact (congrArg Subtype.val h).trans
    ((L.residualOddPointPolarHom_symmetry_shift D i ho r hQr hr v a c hc hshift).trans
      (Quadratic.polarTransvection_quotient
        (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr v c).symm)

end LocalDensityMass.BasedLattice
