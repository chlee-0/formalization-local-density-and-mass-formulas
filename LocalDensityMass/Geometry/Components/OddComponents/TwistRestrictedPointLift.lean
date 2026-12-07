import LocalDensityMass.Geometry.Components.OddComponents.TwistIntegralIsometry
import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedIdentitySelector

/-! Lift a prescribed point of the restricted twist through P over A. -/

noncomputable section

open CategoryTheory IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

universe u

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "M" => multiHyperbolicSum D L t
local notation "S" => latticeTwistDescendedRing D L t m τ

/-- Smooth lifting with a prescribed point of the P over the residue field. -/
theorem twistDescendedPoint_lift
    (hm : (M).geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    ∀ point : S →ₐ[A] κ, ∃ φ : S →ₐ[A] A, (Algebra.ofId A κ).comp φ = point := by
  letI : Algebra A κ := D.reduction.toAlgebra
  intro point
  haveI := twistDescendedRing_dilatation_smooth D L t m τ hm
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal A) ((reductionAlgEquiv D).symm.toAlgHom.comp point)
  refine ⟨φ, AlgHom.ext ?_⟩
  intro x
  have hx := congrArg (fun f : S →ₐ[A] A ⧸ maximalIdeal A => reductionAlgEquiv D (f x)) hφ
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at hx
  rw [AlgHom.comp_apply, ← reductionAlgEquiv_mk D]
  exact hx.trans ((reductionAlgEquiv D).apply_symm_apply (point x))

set_option maxHeartbeats 600000 in
/-- The prescribed point of the complement quotient lifts to P over A.
The same lifted point supplies the descended isometry with matrix gP. -/
def twistRestrictedPointLift :=
  letI : Algebra A κ := D.reduction.toAlgebra
  let P := κ ⊗[A] S
  letI : CommRing P := Algebra.TensorProduct.instCommRing
  letI : Algebra κ P := Algebra.TensorProduct.leftAlgebra
  let p := @twistDescendedIdentityIdempotent A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let baseChange := AlgHom.liftEquiv A κ S κ
  fun (hm : (M).geometricDilatationStage_identityDefect D 0 ≤ m)
      (hR : (M).integralIsometryComponentHom D m (twistInvolutionNaivePoint D L t) = 1) =>
    let I : Ideal P := Ideal.span {1 - p hm hR}
    let q := Ideal.Quotient.mkₐ κ I
    fun (ψ : (P ⧸ I) →ₐ[κ] κ) =>
      show ∃ φ : S →ₐ[A] A,
        baseChange ((Algebra.ofId A κ).comp φ) = ψ.comp q ∧
        ∃ e : (multiTwistedSum D L t τ).IntegralIsometry (M),
          (LinearMap.toMatrix' e.toLinearEquiv.toLinearMap).map (algebraMap A (TwistRing τ)) =
            ((M).stageNaivePoint D m ((latticeTwistFixedPointEquiv D L t m τ).symm φ).1).matrix *
              twistMatrixP D L t τ from by
        obtain ⟨φ, hφ⟩ := twistDescendedPoint_lift D L t m τ hm
          (baseChange.symm (ψ.comp q))
        have hres : baseChange ((Algebra.ofId A κ).comp φ) = ψ.comp q := by
          rw [hφ, baseChange.apply_symm_apply]
        let g := ((latticeTwistFixedPointEquiv D L t m τ).symm φ).1
        have hg := ((latticeTwistFixedPointEquiv D L t m τ).symm φ).2
        change (affineMap (twistSigma τ) ≫ g) *
          (affineMap (Algebra.ofId A (TwistRing τ)) ≫ twistInvolutionIntegralLift D L t m) = g at hg
        have hnaive := congrArg ((M).stageNaivePoint D m) hg
        rw [stageNaivePoint_mul, stageNaivePoint_comp, stageNaivePoint_comp,
          stageNaivePoint_twistLift] at hnaive
        exact ⟨φ, hres, twistDescent_isometry D L t τ _ hnaive⟩

end LocalDensityMass.BasedLattice
