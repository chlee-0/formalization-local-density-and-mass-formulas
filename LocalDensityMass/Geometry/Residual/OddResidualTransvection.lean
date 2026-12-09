import LocalDensityMass.Geometry.Residual.ResidualRadicalVector
import LocalDensityMass.Foundations.OrthogonalGroups.RadicalTransvectionLift
import LocalDensityMass.Geometry.Residual.GeometricResidualSymmetryImage

/-! Same product phi lifts every odd-factor quotient transvection:
normalized geometric radical vector, shift, both full matrices and
all other target identities. This does not assert symplectic generation. -/
noncomputable section
open Module TensorProduct IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
/-- Odd residual parity and geometric scalars construct the full source
preimage and quotient transvection. No radical/shift/lift certificate. -/
theorem oddResidualTransvection_preimage (i m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (ho : Odd (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (v : K ⊗[κ] L.Residual D i) (c : K) (_hc : c ≠ 0),
      ∃ (r : K ⊗[κ] L.Residual D i) (a : K)
        (hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0)
        (hw : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) (v + a • r) ≠ 0)
        (g : AffineEtaleReduction.affine (A := κ) K ⟶ L.componentResidueObject D m),
        ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1 ∧
        ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) (v + a • r) = c⁻¹ ∧
        (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D i =
          AffineEtaleReduction.affineMap (QuadraticOrthogonal.reducedSymmetryCoordinates
            (L.residualQuadraticBasis D i) (L.residualQuadratic D i) (v + a • r) hw) ∧
        (∀ x, (Quadratic.radicalLine (K := K) r).mkQ
            (NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange K)
              (QuadraticOrthogonal.symmetryPoint (L.residualQuadraticBasis D i)
                (L.residualQuadratic D i) (v + a • r) hw).val x) =
          Quadratic.quotientTransvectionEquiv
            (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r v c hr
            ((Quadratic.radicalLine (K := K) r).mkQ x)) ∧
        ∀ (j : ℕ) (_hj : j ≠ i),
          letI := L.residualModule D j
          (g ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
            AffineEtaleReduction.affineMap (L.residualReducedQuadraticPointCoordinates D j K 1) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro v c hc
  obtain ⟨r, hQr, hr⟩ := L.exists_normalizedResidualPolarVector D (K := K) i ho
  obtain ⟨a, ha, hw⟩ := Quadratic.exists_radical_shift
    (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r v c hr hQr hc
  obtain ⟨g, hgown, hgother⟩ := L.geometricResidualSymmetry_preimage D i m hm (v + a • r) hw
  refine ⟨r, a, hr, hw, g, hQr, ha, hgown, ?_, hgother⟩
  intro x
  have h := Quadratic.radical_shift_symmetry_quotient
    (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r v x a c hr ha hc
  simpa only [QuadraticOrthogonal.symmetryPoint_action, Quadratic.symmetryIsometry_apply] using h
end LocalDensityMass.BasedLattice
