import LocalDensityMass.Geometry.Residual.OddSymplecticComparison
import LocalDensityMass.Foundations.OrthogonalGroups.OddTransvectionCorrections

/-! Same odd full and reduced H_i field-point comparisons, with kernel/nondegeneracy/generation derived. No supplied comparison certificate. -/
noncomputable section
open Module TensorProduct CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [Field K] [Algebra κ K] [IsAlgClosed K]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Proved generation discharges same full-point comparison surjectivity. -/
theorem residualOddPointPolarHom_surjective (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (r : K ⊗[κ] L.Residual D i)
      (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      Function.Surjective (L.residualOddPointPolarHom D i ho r hQr hr) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) :=
    Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  intro r hQr hr
  have hN := Quadratic.quotientPolar_nondegenerate
    (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr
    (L.residualPolarKernel_eq_line D i ho r hQr hr)
  have hgen := Quadratic.transvectionSubgroup_eq_top _ (Quadratic.quotientPolar_isAlt _ r hr) hN
  intro g
  apply L.residualOddPointPolarHom_transvection_range D i ho r hQr hr
  rw [hgen]
  trivial

/-- Full matrix group equivalence; old hom/projections/both arrays retained. -/
def residualOddPointPolarMulEquiv (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (r : K ⊗[κ] L.Residual D i)
      (_hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K ≃*
        Quadratic.polarIsometryGroup
          (Quadratic.quotientPolar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro r hQr hr
  exact MulEquiv.ofBijective (L.residualOddPointPolarHom D i ho r hQr hr)
    ⟨L.residualOddPointPolarHom_injective D i ho r hQr hr,
      L.residualOddPointPolarHom_surjective D i ho r hQr hr⟩

omit [IsAlgClosed K] in
/-- Canonical reduced coordinates retain exactly the same full-point comparison. -/
theorem residualReducedOddPolarHom_pointCoordinates (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    ∀ (r : K ⊗[κ] L.Residual D i)
      (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0)
      (g : QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K),
      L.residualReducedOddPolarHom D i ho r hQr hr
        (AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D i K g)) =
        L.residualOddPointPolarHom D i ho r hQr hr g := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : GrpObj (Over.mk (QuadraticOrthogonal.projection (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i))) := L.residualQuadraticGroup D i
  intro r hQr hr g
  change L.residualOddPointPolarHom D i ho r hQr hr
    (QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (AffineEtaleReduction.affineMap
        (L.residualReducedQuadraticPointCoordinates D i K g) ≫ L.residualReducedQuadraticInclusionOver D i)) = _
  have hcomp : AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D i K g) ≫
      L.residualReducedQuadraticInclusionOver D i =
      AffineEtaleReduction.affineMap
        ((QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)).symm g) := by
    change AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D i K g) ≫
      AffineEtaleReduction.affineMap (L.residualReducedQuadraticQuotient D i) = _
    exact (AffineEtaleReduction.affineMap_comp _ _).symm.trans
      (congrArg (fun f => AffineEtaleReduction.affineMap f)
        (L.residualReducedQuadraticPointCoordinates_comp D i K g))
  exact (congrArg (fun p => L.residualOddPointPolarHom D i ho r hQr hr
      (QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) p)) hcomp).trans
    ((congrArg (L.residualOddPointPolarHom D i ho r hQr hr)
      (QuadraticOrthogonal.affinePointsMulEquiv_affineMap _ _ _)).trans
      (congrArg (L.residualOddPointPolarHom D i ho r hQr hr)
        ((QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
          (L.residualQuadratic D i)).apply_symm_apply g)))

/-- The literal reduced H_i field-point hom is surjective too. -/
theorem residualReducedOddPolarHom_surjective (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    ∀ (r : K ⊗[κ] L.Residual D i)
      (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      Function.Surjective (L.residualReducedOddPolarHom D i ho r hQr hr) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  intro r hQr hr z
  obtain ⟨g,hg⟩ := L.residualOddPointPolarHom_surjective D i ho r hQr hr z
  refine ⟨AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D i K g),?_⟩
  exact (L.residualReducedOddPolarHom_pointCoordinates D i ho r hQr hr g).trans hg

/-- Genuine literal reduced H_i field-point group equivalence. -/
def residualReducedOddPolarMulEquiv (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    ∀ (r : K ⊗[κ] L.Residual D i)
      (_hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) ≃*
        Quadratic.polarIsometryGroup
          (Quadratic.quotientPolar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  intro r hQr hr
  exact MulEquiv.ofBijective (L.residualReducedOddPolarHom D i ho r hQr hr)
    ⟨L.residualReducedOddPolarHom_injective D i ho r hQr hr,
      L.residualReducedOddPolarHom_surjective D i ho r hQr hr⟩

/-- Odd residual data constructs its normalized vector and both bijective group comparisons. No vector, kernel or generation certificate. -/
theorem exists_oddResidualSymplecticComparison (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    ∃ (r : K ⊗[κ] L.Residual D i)
      (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      Function.Bijective (L.residualOddPointPolarHom D i ho r hQr hr) ∧
      Function.Bijective (L.residualReducedOddPolarHom D i ho r hQr hr) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  obtain ⟨r,hQr,hr⟩ := L.exists_normalizedResidualPolarVector D (K := K) i ho
  exact ⟨r,hQr,hr,
    ⟨L.residualOddPointPolarHom_injective D i ho r hQr hr,
      L.residualOddPointPolarHom_surjective D i ho r hQr hr⟩,
    ⟨L.residualReducedOddPolarHom_injective D i ho r hQr hr,
      L.residualReducedOddPolarHom_surjective D i ho r hQr hr⟩⟩

end LocalDensityMass.BasedLattice

