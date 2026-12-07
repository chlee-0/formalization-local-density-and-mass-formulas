import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedIdentitySelector

/-! The restricted twist is affine of finite type over the residue field. -/

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

set_option maxHeartbeats 600000 in
/-- Finite type of the complement quotient follows from smoothness of
the integral descended ring, base change to κ, and the quotient map. -/
def twistRestrictedTorsorFiniteType :=
  letI : Algebra A κ := D.reduction.toAlgebra
  let S := latticeTwistDescendedRing D L t m τ
  let P := κ ⊗[A] S
  letI : CommRing P := Algebra.TensorProduct.instCommRing
  letI : Algebra κ P := Algebra.TensorProduct.leftAlgebra
  let p := @twistDescendedIdentityIdempotent A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
      (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
        (twistInvolutionNaivePoint D L t) = 1) =>
    let I : Ideal P := Ideal.span {1 - p hm hR}
    show Algebra.FiniteType κ (P ⧸ I) from by
      letI : Algebra.Smooth A S := twistDescendedRing_dilatation_smooth D L t m τ hm
      letI : Algebra.Smooth κ P := Algebra.Smooth.baseChange A S κ
      exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ I)
        (Ideal.Quotient.mkₐ_surjective κ I)

end LocalDensityMass.BasedLattice
