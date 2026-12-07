import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedResidueDatum

/-! Separate application of the factored point from
conversion to affine coordinates and right translation. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

universe u
attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ)

local notation "M" => multiHyperbolicSum D L t
local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local instance : CommRing Q := inferInstance
local instance : Algebra κ Q := inferInstance

set_option maxHeartbeats 300000 in
/-- Reuse the point's full dependent type directly. -/
def twistIdentityPointBoundary :=
  @twistIdentityPoint A F κ ringA domainA dvrA completeA zeroA
    fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m

set_option maxHeartbeats 300000 in
/-- Extract translation using the point's proof argument types. -/
def twistIdentityPointBoundaryRightMul := by
  let point := @twistIdentityPointBoundary A F κ ringA domainA dvrA completeA zeroA
    fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m
  exact fun hm hR =>
    @rightMulCoordinates κ (inferInstance : CommRing κ) Q
      (inferInstance : CommRing Q) (inferInstance : Algebra κ Q)
      ((M).identityKernelGroup D m) (point hm hR)

end LocalDensityMass.BasedLattice
