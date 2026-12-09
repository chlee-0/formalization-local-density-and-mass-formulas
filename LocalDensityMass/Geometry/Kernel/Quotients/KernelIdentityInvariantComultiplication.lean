import LocalDensityMass.Foundations.HopfAlgebras.RightInvariantAffineComultiplication
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityNormality
import LocalDensityMass.Geometry.Kernel.Quotients.KernelIdentityInvariantQuotient

/-! Entire residue field coproduct of same right-U⁰-invariant B, with
true both-factor inclusion and same source-product coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance invariantDeltaG0AffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
local instance invariantDeltaG0Group : GrpObj (L.identityKernelObject D m) :=
  L.identityKernelGroup D m
local instance invariantDeltaU0Group : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance invariantDeltaU0Hom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) :=
  L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance invariantDeltaG0Affine : IsAffine (L.identityKernelObject D m).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance invariantDeltaU0Affine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))

local instance invariantDeltaRing : CommRing (L.identityRightInvariantRing D m hm) :=
  inferInstanceAs (CommRing (RightInvariantAffine.invariants (L.reducedKernelIdentityToIdentity D m hm)))
local instance invariantDeltaAlgebra : Algebra κ (L.identityRightInvariantRing D m hm) :=
  inferInstanceAs (Algebra κ (RightInvariantAffine.invariants (L.reducedKernelIdentityToIdentity D m hm)))

local instance invariantDeltaAddCommMonoid : AddCommMonoid (L.identityRightInvariantRing D m hm) :=
  @AddCommGroup.toAddCommMonoid _ (@Ring.toAddCommGroup _
    (@CommRing.toRing _ (L.invariantDeltaRing D m hm)))
local instance invariantDeltaModule : Module κ (L.identityRightInvariantRing D m hm) :=
  @Algebra.toModule κ _ inferInstance _ (L.invariantDeltaAlgebra D m hm)

/-- True both-factor tensor inclusion, with no finite dimension or receiving
reducedness premise. The proof uses linear retractions, never algebra ones. -/
theorem identityRightInvariantTensor_injective : Function.Injective
    (Algebra.TensorProduct.map (L.identityRightInvariantRing D m hm).val
      (L.identityRightInvariantRing D m hm).val) :=
  TensorSubalgebraIntersection.square_injective _

/-- Universal tensor equalizer preimages for every ambient coefficient.
No preimage, coproduct, quotient or product-compatibility certificate. -/
theorem identityRightInvariantDelta_preimage (b : L.identityRightInvariantRing D m hm) :
    ∃! w : L.identityRightInvariantRing D m hm ⊗[κ] L.identityRightInvariantRing D m hm,
      Algebra.TensorProduct.map (L.identityRightInvariantRing D m hm).val
        (L.identityRightInvariantRing D m hm).val w =
          RightInvariantAffine.ambientDelta (G := L.identityKernelObject D m) b.val :=
  RightInvariantAffine.delta_preimage _ (L.reducedKernelIdentityToIdentity_normal D m hm) b

/-- Residue field full algebra comultiplication on same B. -/
def identityRightInvariantComultiplication : L.identityRightInvariantRing D m hm →ₐ[κ]
    L.identityRightInvariantRing D m hm ⊗[κ] L.identityRightInvariantRing D m hm :=
  RightInvariantAffine.comultiplication _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Entire ambient delta/source/both-factor inclusion square. -/
theorem identityRightInvariantComultiplication_coordinates :
    (Algebra.TensorProduct.map (L.identityRightInvariantRing D m hm).val
      (L.identityRightInvariantRing D m hm).val).comp
        (L.identityRightInvariantComultiplication D m hm) =
      (RightInvariantAffine.ambientDelta (G := L.identityKernelObject D m)).comp
        (L.identityRightInvariantRing D m hm).val :=
  RightInvariantAffine.comultiplication_coordinates _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Scheme operation from the tensor Spec. The remaining Hopf
laws and categorical group structure are separate obligations. -/
def identityRightInvariantMultiplicationTensor :
    AffineEtaleReduction.affine (A := κ)
      (L.identityRightInvariantRing D m hm ⊗[κ] L.identityRightInvariantRing D m hm) ⟶
        L.identityRightInvariantObject D m hm :=
  AffineEtaleReduction.affineMap (L.identityRightInvariantComultiplication D m hm)

include hm in
/-- Every receiving algebra retains the whole source-product law;
zero and nonreduced rings are included, without geometry hypotheses. -/
theorem identityRightInvariantProjection_product_coordinates
    {T : Type u} [CommRing T] [Algebra κ T]
    (p q : AffineEtaleReduction.affine (A := κ) T ⟶ L.identityKernelObject D m) :
    (@AffineEtaleReduction.coordinates κ inferInstance (L.identityRightInvariantRing D m hm)
      (L.invariantDeltaRing D m hm) (L.invariantDeltaAlgebra D m hm) T inferInstance inferInstance)
        ((p*q) ≫ L.identityRightInvariantProjection D m hm) =
      (Algebra.TensorProduct.productMap
        ((@AffineEtaleReduction.coordinates κ inferInstance (L.identityRightInvariantRing D m hm)
      (L.invariantDeltaRing D m hm) (L.invariantDeltaAlgebra D m hm) T inferInstance inferInstance)
          (p ≫ L.identityRightInvariantProjection D m hm))
        ((@AffineEtaleReduction.coordinates κ inferInstance (L.identityRightInvariantRing D m hm)
      (L.invariantDeltaRing D m hm) (L.invariantDeltaAlgebra D m hm) T inferInstance inferInstance)
          (q ≫ L.identityRightInvariantProjection D m hm))).comp
            (L.identityRightInvariantComultiplication D m hm) := by
  exact RightInvariantAffine.projection_product_delta _ (L.reducedKernelIdentityToIdentity_normal D m hm) p q

end LocalDensityMass.BasedLattice
