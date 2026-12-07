import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedResidueRing
import LocalDensityMass.Geometry.Components.OddComponents.TwistResidueFixedSelector

/-! Transport the fixed idempotent to the coordinate ring of Pκ. -/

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


local notation "M" => multiHyperbolicSum D L t
local notation "O" => componentResidueRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance selectorTransportResidueRing : CommRing O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance selectorTransportResidueAlgebra : Algebra κ O := (M).componentResidueRingAlgebra D m

set_option maxHeartbeats 450000 in
/-- The idempotent in O(Pκ), transported through the identification of that ring with the fixed residue coordinates. -/
def twistDescendedIdentityIdempotent :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] O) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
  let selector := @twistFixedResidueIdentityIdempotent A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let j := @twistDescendedResidueRingEquiv A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => j.symm (selector hm hR)

set_option maxHeartbeats 450000 in
/-- Transport preserves idempotence on the residue ring. -/
def twistDescendedIdentityIdempotentIdem :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] O) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
  let h := @twistFixedResidueIdentityIdempotentIdem A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let j := @twistDescendedResidueRingEquiv A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (h hm hR).map j.symm

end LocalDensityMass.BasedLattice
