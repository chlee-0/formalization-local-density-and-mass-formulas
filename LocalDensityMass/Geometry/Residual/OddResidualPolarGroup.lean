import LocalDensityMass.Foundations.OrthogonalGroups.OrthogonalRadicalGroup
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalAffinePoints
import LocalDensityMass.Foundations.OrthogonalGroups.ReducedQuadraticGroup
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GeometricPolarKernel
import LocalDensityMass.Geometry.Residual.ResidualRadicalVector

/-! Same full and reduced H_i field points act faithfully on their nondegenerate polar radical quotients. No geometric kernel/group hypothesis. -/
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

/-- True whole full-matrix point hom to the derived radical quotient group. -/
def residualOddPointPolarHom (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (r : K ⊗[κ] L.Residual D i)
      (_hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K →*
        Quadratic.polarIsometryGroup
          (Quadratic.quotientPolar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro r hQr hr
  exact (Quadratic.radicalQuotientHom
    (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr hQr
    (L.residualPolarKernel_eq_line D i ho r hQr hr)).comp
      (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K).toMonoidHom

/-- Equality of quotient actions detects both full receiving matrices. -/
theorem residualOddPointPolarHom_injective (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (r : K ⊗[κ] L.Residual D i) (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      Function.Injective (L.residualOddPointPolarHom D i ho r hQr hr) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro r hQr hr
  exact (Quadratic.radicalQuotientHom_injective
    (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr hQr
    (L.residualPolarKernel_eq_line D i ho r hQr hr)).comp
      (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K).injective

/-- Every quotient projection retains the old full forward matrix action. -/
theorem residualOddPointPolarHom_mk (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (r : K ⊗[κ] L.Residual D i) (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0)
      (g : QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K)
      (x : K ⊗[κ] L.Residual D i),
      (L.residualOddPointPolarHom D i ho r hQr hr g).val ((Quadratic.radicalLine (K := K) r).mkQ x) =
        (Quadratic.radicalLine (K := K) r).mkQ
          (NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange K) g.val x) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intros
  rfl

set_option maxRecDepth 1024 in
/-- Reduced H_i scheme field points inherit the same faithful hom through
its full inclusion and the proved whole affine point equivalence. -/
def residualReducedOddPolarHom (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    ∀ (r : K ⊗[κ] L.Residual D i) (_hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) →*
        Quadratic.polarIsometryGroup
          (Quadratic.quotientPolar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : GrpObj (Over.mk (QuadraticOrthogonal.projection (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i))) := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticInclusion_isMonHom D i
  intro r hQr hr
  let incl : (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) →*
      (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualQuadraticProjection D i)) :=
    { toFun p := p ≫ L.residualReducedQuadraticInclusionOver D i
      map_one' := MonObj.one_comp _
      map_mul' := fun p q => MonObj.mul_comp p q _ }
  exact (L.residualOddPointPolarHom D i ho r hQr hr).comp
    ((QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (T := K)).toMonoidHom.comp incl)

/-- True reduced-scheme points are detected by their derived quotient action. -/
theorem residualReducedOddPolarHom_injective (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    ∀ (r : K ⊗[κ] L.Residual D i) (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      Function.Injective (L.residualReducedOddPolarHom D i ho r hQr hr) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI : GrpObj (Over.mk (QuadraticOrthogonal.projection (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i))) := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticInclusion_mono D i
  intro r hQr hr p q hpq
  set_option maxRecDepth 1024 in
  exact by
    have hfull := L.residualOddPointPolarHom_injective D i ho r hQr hr hpq
    have hinc := (QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (T := K)).injective hfull
    exact (cancel_mono (L.residualReducedQuadraticInclusionOver D i)).mp hinc


/-- Normalized receiving vector constructs the nondegenerate quotient and
same full/reduced faithful field-point groups, with no supplied kernel certificate. -/
theorem exists_oddResidualFaithfulPolarQuotient [IsAlgClosed K] (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI := L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    ∃ (r : K ⊗[κ] L.Residual D i)
      (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      (Quadratic.quotientPolar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr).Nondegenerate ∧
      Function.Injective (L.residualOddPointPolarHom D i ho r hQr hr) ∧
      Function.Injective (L.residualReducedOddPolarHom D i ho r hQr hr) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  obtain ⟨r, hQr, hr⟩ := L.exists_normalizedResidualPolarVector D (K := K) i ho
  exact ⟨r, hQr, hr, Quadratic.quotientPolar_nondegenerate
    (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r hr
    (L.residualPolarKernel_eq_line D i ho r hQr hr),
    L.residualOddPointPolarHom_injective D i ho r hQr hr,
    L.residualReducedOddPolarHom_injective D i ho r hQr hr⟩
/-- The complete matrix symmetry is sent to the exact true quotient
transvection by the same faithful receiving point hom. -/
theorem residualOddPointPolarHom_symmetry_shift (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (r : K ⊗[κ] L.Residual D i) (hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0)
      (v : K ⊗[κ] L.Residual D i) (a c : K) (hc : c ≠ 0)
      (hshift : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) (v + a • r) = c⁻¹),
      (L.residualOddPointPolarHom D i ho r hQr hr
        (QuadraticOrthogonal.symmetryPoint (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
          (v + a • r) (hshift.symm ▸ inv_ne_zero hc))).val =
        Quadratic.quotientTransvectionEquiv (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r v c hr := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro r hQr hr v a c hc hshift
  apply LinearEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (Quadratic.radicalLine (K := K) r) z
  have hp := L.residualOddPointPolarHom_mk D (K := K) i ho r hQr hr
    (QuadraticOrthogonal.symmetryPoint (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      (v + a • r) (hshift.symm ▸ inv_ne_zero hc)) x
  apply hp.trans
  have h := Quadratic.radical_shift_symmetry_quotient
    (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r v x a c hr hshift hc
  simp only [QuadraticOrthogonal.symmetryPoint_action, Quadratic.symmetryIsometry_apply]
  exact h

end LocalDensityMass.BasedLattice
