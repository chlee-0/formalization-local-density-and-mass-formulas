import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroupFactor
import LocalDensityMass.Geometry.Kernel.Quotients.KernelIdentityInvariantComultiplication
import LocalDensityMass.Geometry.Kernel.Quotients.KernelIdentityInvariantInverse

/-! Same residue field invariant algebra now has whole Hopf laws and a represented group, without receiving operation or quotient certificates. -/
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
local instance invariantHopfG0AffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
local instance invariantHopfG0Group : GrpObj (L.identityKernelObject D m) :=
  L.identityKernelGroup D m
local instance invariantHopfU0Group : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance invariantHopfU0Hom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) :=
  L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance invariantHopfG0Affine : IsAffine (L.identityKernelObject D m).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance invariantHopfU0Affine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))

attribute [local instance] invariantDeltaRing invariantDeltaAlgebra
  invariantDeltaAddCommMonoid invariantDeltaModule

/-- Whole counit left for same residue field operations. -/
theorem identityRightInvariantComultiplication_counit_left : (Algebra.TensorProduct.productMap (ComponentAlgebra.pointOne (T := L.identityRightInvariantRing D m hm) (L.identityRightInvariantUnitAlgebra D m hm)) (AlgHom.id κ (L.identityRightInvariantRing D m hm))).comp (L.identityRightInvariantComultiplication D m hm) = AlgHom.id κ (L.identityRightInvariantRing D m hm) :=
  RightInvariantAffine.counit_left _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Whole counit right for same residue field operations. -/
theorem identityRightInvariantComultiplication_counit_right : (Algebra.TensorProduct.productMap (AlgHom.id κ (L.identityRightInvariantRing D m hm)) (ComponentAlgebra.pointOne (T := L.identityRightInvariantRing D m hm) (L.identityRightInvariantUnitAlgebra D m hm))).comp (L.identityRightInvariantComultiplication D m hm) = AlgHom.id κ (L.identityRightInvariantRing D m hm) :=
  RightInvariantAffine.counit_right _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Whole antipode left for same residue field operations. -/
theorem identityRightInvariantComultiplication_antipode_left : (Algebra.TensorProduct.productMap (L.identityRightInvariantInverseAlgebra D m hm) (AlgHom.id κ (L.identityRightInvariantRing D m hm))).comp (L.identityRightInvariantComultiplication D m hm) = ComponentAlgebra.pointOne (T := L.identityRightInvariantRing D m hm) (L.identityRightInvariantUnitAlgebra D m hm) :=
  RightInvariantAffine.antipode_left _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Whole antipode right for same residue field operations. -/
theorem identityRightInvariantComultiplication_antipode_right : (Algebra.TensorProduct.productMap (AlgHom.id κ (L.identityRightInvariantRing D m hm)) (L.identityRightInvariantInverseAlgebra D m hm)).comp (L.identityRightInvariantComultiplication D m hm) = ComponentAlgebra.pointOne (T := L.identityRightInvariantRing D m hm) (L.identityRightInvariantUnitAlgebra D m hm) :=
  RightInvariantAffine.antipode_right _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Whole coassociativity for same residue field operations. -/
theorem identityRightInvariantComultiplication_coassociativity : (Algebra.TensorProduct.map (L.identityRightInvariantComultiplication D m hm) (AlgHom.id κ (L.identityRightInvariantRing D m hm))).comp (L.identityRightInvariantComultiplication D m hm) =
      (Algebra.TensorProduct.assoc κ κ κ (L.identityRightInvariantRing D m hm) (L.identityRightInvariantRing D m hm) (L.identityRightInvariantRing D m hm)).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id κ (L.identityRightInvariantRing D m hm)) (L.identityRightInvariantComultiplication D m hm)).comp (L.identityRightInvariantComultiplication D m hm)) :=
  RightInvariantAffine.coassociativity _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Universal coordinate-point group over every receiving algebra. -/
def identityRightInvariantAlgebraPointGroup (T : Type u) [CommRing T] [Algebra κ T] :
    Group (L.identityRightInvariantRing D m hm →ₐ[κ] T) :=
  RightInvariantAffine.algebraPointGroup _ (L.reducedKernelIdentityToIdentity_normal D m hm) T

/-- Represented group on same Spec(B), with no quotient certificate. -/
def identityRightInvariantGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  RightInvariantAffine.group _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Every residue field scheme test has the coordinate group equivalence. -/
def identityRightInvariantSchemePointsMulEquiv
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.identityRightInvariantGroup D m hm
    letI := L.identityRightInvariantAlgebraPointGroup D m hm (NaiveOrthogonal.globalRing X)
    (X ⟶ L.identityRightInvariantObject D m hm) ≃*
      (L.identityRightInvariantRing D m hm →ₐ[κ] NaiveOrthogonal.globalRing X) :=
  RightInvariantAffine.schemePointsMulEquiv _ (L.reducedKernelIdentityToIdentity_normal D m hm) X

/-- Categorical multiplication retains the same delta. -/
theorem identityRightInvariantGroup_multiplication_tensor :
    letI := L.identityRightInvariantGroup D m hm
    ComponentAffine.tensorComparison (L.identityRightInvariantRing D m hm) ≫
      μ[L.identityRightInvariantObject D m hm] = L.identityRightInvariantMultiplicationTensor D m hm :=
  RightInvariantAffine.group_multiplication_tensor _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Categorical unit retains the same epsilon. -/
theorem identityRightInvariantGroup_unit :
    letI := L.identityRightInvariantGroup D m hm
    (η[L.identityRightInvariantObject D m hm]).left =
      (L.identityRightInvariantUnit D m hm).left := by
  exact (RightInvariantAffine.group_unit _ (L.reducedKernelIdentityToIdentity_normal D m hm)).trans
    (congrArg (fun f => f.left) (L.identityRightInvariantUnitAlgebra_scheme D m hm))

/-- Categorical inverse retains the inverse. -/
theorem identityRightInvariantGroup_inverse :
    letI := L.identityRightInvariantGroup D m hm
    ι[L.identityRightInvariantObject D m hm] = L.identityRightInvariantInverse D m hm :=
  RightInvariantAffine.group_inverse _ (L.reducedKernelIdentityToIdentity_normal D m hm)

/-- Same projection is a scheme group map. -/
theorem identityRightInvariantProjection_isMonHom :
    letI := L.identityRightInvariantGroup D m hm
    IsMonHom (L.identityRightInvariantProjection D m hm) :=
  RightInvariantAffine.projection_isMonHom _ (L.reducedKernelIdentityToIdentity_normal D m hm)

local instance invariantHopfHGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance invariantHopfHAffine : IsAffine (L.residualProductTarget D).left :=
  (L.residualProduct_geometry D).1
local instance invariantHopfResidualHom : IsMonHom (L.identityResidualMap D m hm) :=
  L.invariantQuotientResidualHom D m hm

/-- The residual factor is a group map;
its factor and whole triangle are constructed internally. -/
theorem identityRightInvariantResidualFactor_isMonHom :
    letI := L.identityRightInvariantGroup D m hm
    IsMonHom (L.identityRightInvariantResidualFactor D m hm) :=
  RightInvariantAffine.scheme_factor_isMonHom _ (L.reducedKernelIdentityToIdentity_normal D m hm)
    (L.identityResidualMap D m hm) (L.identityRightInvariantResidualFactor D m hm)
    (L.identityRightInvariantResidualFactor_triangle D m hm)

/-- Whole categorical residual product compatibility, on the same maps. -/
theorem identityRightInvariantResidualFactor_product :
    letI := L.identityRightInvariantGroup D m hm
    μ[L.identityRightInvariantObject D m hm] ≫ L.identityRightInvariantResidualFactor D m hm =
      (L.identityRightInvariantResidualFactor D m hm ⊗ₘ L.identityRightInvariantResidualFactor D m hm) ≫
        μ[L.residualProductTarget D] := by
  letI := L.identityRightInvariantGroup D m hm
  letI := L.identityRightInvariantResidualFactor_isMonHom D m hm
  exact IsMonHom.mul_hom _

end LocalDensityMass.BasedLattice
