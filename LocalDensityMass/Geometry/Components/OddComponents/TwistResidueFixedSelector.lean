import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedResidueDatum

/-! Descend the restricted twist quotient inside the special fibre
of the integral descended scheme. -/

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "M" => multiHyperbolicSum D L t
local notation "O" => componentResidueRing (multiHyperbolicSum D L t) D m
local notation "B" => TwistRing τ ⊗[A] κ

local instance descendedIdentityRing : CommRing O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance descendedIdentityAlgebra : Algebra κ O := (M).componentResidueRingAlgebra D m


private def selectFixedElement {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (f : R →ₐ[k] R) (e : R) (h : f e = e) : AlgHom.equalizer f (AlgHom.id k R) :=
  ⟨e, (AlgHom.mem_equalizer f (AlgHom.id k R) e).mpr h⟩

private theorem selectFixedElement_idem {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (f : R →ₐ[k] R) (e : R) (h : f e = e) (he : IsIdempotentElem e) :
    IsIdempotentElem (selectFixedElement f e h) := by
  change selectFixedElement f e h * selectFixedElement f e h = selectFixedElement f e h
  exact Subtype.ext he.eq

set_option maxHeartbeats 800000 in
/-- The element of the residue equalizer selecting the identity component. -/
def twistFixedResidueIdentityIdempotent :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing B := Algebra.TensorProduct.instCommRing
  letI : Algebra κ B := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (B ⊗[κ] O) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (B ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
  let h := twistResidueCoordinateAction_identityIdempotent D L t m τ
  let action := twistResidueCoordinateAction D L t m τ
  let E := (1 : B) ⊗ₜ[κ] (M).identityResidueIdempotent D m
  fun hm hR => selectFixedElement action E (h hm hR)

set_option maxHeartbeats 800000 in
/-- The same fixed element is idempotent on the residue coordinate ring. -/
def twistFixedResidueIdentityIdempotentIdem :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing B := Algebra.TensorProduct.instCommRing
  letI : Algebra κ B := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (B ⊗[κ] O) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (B ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
  let h := twistResidueCoordinateAction_identityIdempotent D L t m τ
  let action := twistResidueCoordinateAction D L t m τ
  let e : O := (M).identityResidueIdempotent D m
  let E := (1 : B) ⊗ₜ[κ] e
  have hE : IsIdempotentElem E := by
    change ((1 : B) ⊗ₜ[κ] e) * ((1 : B) ⊗ₜ[κ] e) = (1 : B) ⊗ₜ[κ] e
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      show e * e = e from ((M).identityResidueIdempotent_idem D m).eq]
  fun hm hR => selectFixedElement_idem action E (h hm hR) hE

end LocalDensityMass.BasedLattice
