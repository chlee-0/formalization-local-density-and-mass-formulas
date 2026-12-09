import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticProjectionBasic

/-! Full normalized polar values and nonzero classes of the same integral
minimum pair in the residual tensor quotient. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
variable {O : Type u} [CommRing O] [Algebra A O]

/-- Literal tensor polar of Q/(2 pi^s), with both full integral inclusions. -/
theorem tensorNormalizedQuadratic_polar_spec (s : ℕ)
    (b c : O ⊗[A] L.normLattice D.uniformizer s) :
    (algebraMap A O D.uniformizer)^s *
      (L.tensorNormalizedQuadratic D.uniformizer s D.uniformizer_irreducible.ne_zero).polarBilin b c =
        L.tensorPairing (T := O) (L.tensorNormInclusion D.uniformizer s b)
          (L.tensorNormInclusion D.uniformizer s c) := by
  rw [tensorNormalizedQuadratic, ScalarExtension.quadratic_polar]
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, mul_add, hx, hy]
  | tmul a x =>
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, mul_add, hy, hz]
    | tmul d y =>
      simp only [tensorNormInclusion, LinearMap.baseChange_tmul, tensorPairing,
        LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
      have h := congrArg (algebraMap A O)
        (L.integralQuadratic_polar_spec D.uniformizer s D.uniformizer_irreducible.ne_zero x y)
      simp only [map_mul,map_pow] at h
      calc
        _ = ((algebraMap A O D.uniformizer)^s *
            algebraMap A O ((L.integralQuadratic D.uniformizer s
              D.uniformizer_irreducible.ne_zero).polarBilin x y)) * (a*d) := by ring
        _ = _ := by rw [h]; rfl

/-- The minimum value gives normalized polar one over the integral ring. -/
theorem tensorNormalizedQuadratic_polar_one [IsDomain O]
    (hπ : algebraMap A O D.uniformizer ≠ 0) (s : ℕ)
    (b c : O ⊗[A] L.normLattice D.uniformizer s)
    (hp : L.tensorPairing (T := O) (L.tensorNormInclusion D.uniformizer s b)
      (L.tensorNormInclusion D.uniformizer s c) = (algebraMap A O D.uniformizer)^s) :
    (L.tensorNormalizedQuadratic D.uniformizer s D.uniformizer_irreducible.ne_zero).polarBilin b c = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero s hπ)
  rw [L.tensorNormalizedQuadratic_polar_spec D, hp, mul_one]

variable {E : Type u} [CommRing E] [Algebra A E] [Algebra κ E]
  [towerAE : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ E]
local instance cyclicPairResidualModule (s : ℕ) : Module κ (L.Residual D s) := L.residualModule D s

/-- The same whole quotient class after the receiving scalar reduction. -/
def cyclicResidueClass (ρ : O →ₐ[A] E) (s : ℕ)
    (b : O ⊗[A] L.normLattice D.uniformizer s) : E ⊗[κ] L.Residual D s :=
  L.residueTensorProjection D s (ScalarExtension.map ρ b)

/-- Entire quotient-polar square through the rho, on all tensor values. -/
theorem cyclicResidueClass_polar (ρ : O →ₐ[A] E) (s : ℕ)
    (b c : O ⊗[A] L.normLattice D.uniformizer s) :
    QuadraticMap.polar (ScalarExtension.quadratic (T := E) (L.residualQuadratic D s))
      (L.cyclicResidueClass D ρ s b) (L.cyclicResidueClass D ρ s c) =
        ρ ((L.tensorNormalizedQuadratic D.uniformizer s D.uniformizer_irreducible.ne_zero).polarBilin b c) := by
  have h (z : E ⊗[A] L.normLattice D.uniformizer s) :
      ScalarExtension.quadratic (T := E) (L.residualQuadratic D s)
        (L.residueTensorProjection D s z) =
          L.tensorNormalizedQuadratic D.uniformizer s D.uniformizer_irreducible.ne_zero z :=
    congrArg (fun Q : QuadraticForm E _ => Q z) (L.residueTensorProjection_quadratic D (T := E) s)
  have hn (z : O ⊗[A] L.normLattice D.uniformizer s) :=
    ScalarExtension.quadratic_natural ρ
      (L.integralQuadratic D.uniformizer s D.uniformizer_irreducible.ne_zero) z
  change _ = ρ (QuadraticMap.polar _ b c)
  unfold QuadraticMap.polar
  simp only [cyclicResidueClass, ← map_add, h, tensorNormalizedQuadratic, hn, map_sub]

/-- Normalized polar one detects a nonzero residual quotient class. -/
theorem cyclicResidueClass_polar_one [IsDomain O] [Nontrivial E]
    (ρ : O →ₐ[A] E) (hπ : algebraMap A O D.uniformizer ≠ 0) (s : ℕ)
    (b c : O ⊗[A] L.normLattice D.uniformizer s)
    (hp : L.tensorPairing (T := O) (L.tensorNormInclusion D.uniformizer s b)
      (L.tensorNormInclusion D.uniformizer s c) = (algebraMap A O D.uniformizer)^s) :
    QuadraticMap.polar (ScalarExtension.quadratic (T := E) (L.residualQuadratic D s))
      (L.cyclicResidueClass D ρ s b) (L.cyclicResidueClass D ρ s c) = 1 ∧
      L.cyclicResidueClass D ρ s b ≠ 0 ∧ L.cyclicResidueClass D ρ s c ≠ 0 := by
  have h : QuadraticMap.polar (ScalarExtension.quadratic (T := E) (L.residualQuadratic D s))
      (L.cyclicResidueClass D ρ s b) (L.cyclicResidueClass D ρ s c) = 1 := by
    rw [L.cyclicResidueClass_polar D, L.tensorNormalizedQuadratic_polar_one D hπ s b c hp, map_one]
  refine ⟨h,?_,?_⟩
  · intro hz
    rw [hz,QuadraticMap.polar_zero_left] at h
    exact zero_ne_one h
  · intro hz
    rw [hz,QuadraticMap.polar_zero_right] at h
    exact zero_ne_one h
end LocalDensityMass.BasedLattice
