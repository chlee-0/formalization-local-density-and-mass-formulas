import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedTorsorRationalPoint
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedPointLift
import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedTorsorInclusion

/-! Apply Lang to the restricted twist torsor, then lift its point. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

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

set_option maxHeartbeats 1000000 in
/-- The Lang point on the restricted torsor lifts to the integral
descended scheme and supplies the isometry with scalar-extended matrix gP. -/
def twistRestrictedTorsorLangPointLift :=
  letI : Algebra A κ := D.reduction.toAlgebra
  let P := κ ⊗[A] S
  letI : CommRing P := Algebra.TensorProduct.instCommRing
  letI : Algebra κ P := Algebra.TensorProduct.leftAlgebra
  let p := @twistDescendedIdentityIdempotent A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let rationalPoint := @twistRestrictedTorsorRationalPoint A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let inclusion := @twistRestrictedTorsorInclusion A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let liftPoint := @twistRestrictedPointLift A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun (hm : (M).geometricDilatationStage_identityDefect D 0 ≤ m)
      (hR : (M).integralIsometryComponentHom D m (twistInvolutionNaivePoint D L t) = 1) =>
    let I : Ideal P := Ideal.span {1 - p hm hR}
    let q := Ideal.Quotient.mkₐ κ I
    let T := P ⧸ I
    letI : CommRing T := inferInstanceAs (CommRing (P ⧸ I))
    letI : Algebra κ T := inferInstanceAs (Algebra κ (P ⧸ I))
    show ∃ r : affine (A := κ) κ ⟶ affine (A := κ) T,
        ∃ φ : S →ₐ[A] A,
          AlgHom.liftEquiv A κ S κ ((Algebra.ofId A κ).comp φ) =
            (coordinates T r).comp q ∧
          affineMap (AlgHom.liftEquiv A κ S κ ((Algebra.ofId A κ).comp φ)) =
            r ≫ inclusion hm hR ∧
          ∃ e : (multiTwistedSum D L t τ).IntegralIsometry M,
            (LinearMap.toMatrix' e.toLinearEquiv.toLinearMap).map (algebraMap A (TwistRing τ)) =
              ((M).stageNaivePoint D m ((latticeTwistFixedPointEquiv D L t m τ).symm φ).1).matrix *
                twistMatrixP D L t τ from by
      obtain ⟨r⟩ := rationalPoint hm hR
      obtain ⟨φ, hred, e, he⟩ := liftPoint hm hR (coordinates T r)
      refine ⟨r, φ, hred, ?_, e, he⟩
      change affineMap (AlgHom.liftEquiv A κ S κ ((Algebra.ofId A κ).comp φ)) =
        r ≫ affineMap q
      rw [hred, affineMap_comp, affineMap_coordinates]

end LocalDensityMass.BasedLattice
