import LocalDensityMass.Invariants.AffineCenterPowerExponent
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralPowerReduction
import LocalDensityMass.Foundations.Unipotence.IdentityUniformNilpotence
import LocalDensityMass.Invariants.UnitriangularPowerExponent

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)


local instance elementaryExponentAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance elementaryExponentAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance powerUniformGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance powerUniformCentreGroup : GrpObj (L.identityConnectedCenterObject D m hm) :=
  L.identityConnectedCenterGroup D m hm

/-- Finite closed embedding supplies ONE common exponent over every scheme test.
No exponent certificate, field-valued receiving restriction, or algebraicity is supplied. -/
theorem identityAndCenter_uniform_twoPower :
    ∃ N : ℕ,
      (∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
        (p : X ⟶ L.reducedKernelIdentityObject D m hm), p^(2^N) = 1) ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
        (p : X ⟶ L.identityConnectedCenterObject D m hm), p^(2^N) = 1) :=
  AffineCenter.andCenter_uniform_twoPower (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm)

/-- The exponent bound is a whole base-field square-iteration equation. -/
theorem identityCenter_uniform_whole_twoPower :
    ∃ N : ℕ, (𝟙 (L.identityConnectedCenterObject D m hm))^(2^N) = 1 :=
  AffineCenter.center_uniform_whole_twoPower (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm)
end LocalDensityMass.BasedLattice
