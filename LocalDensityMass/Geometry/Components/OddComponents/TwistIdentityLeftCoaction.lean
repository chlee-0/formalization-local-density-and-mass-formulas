import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelGroupCore
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroupFactor

/-! Restrict the residue multiplication along the whole identity
quotient. This is the left-action square before the quadratic scalar
extension and descent in `lem:auxiliary-plane-twist`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

universe u
attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (M : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

local notation "O" => M.componentResidueRing D m
local notation "Q" => M.identityKernelRing D m
local notation "q" => M.identityKernelQuotient D m

local instance identityLeftRing : CommRing O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance identityLeftAlgebra : Algebra κ O := M.componentResidueRingAlgebra D m
local instance identityLeftQuotientRing : CommRing Q := inferInstance
local instance identityLeftQuotientAlgebra : Algebra κ Q := inferInstance
local instance identityLeftModule : Module κ O := Algebra.toModule
local instance identityLeftQuotientModule : Module κ Q := Algebra.toModule
local instance identityLeftSelfTower : IsScalarTower κ κ O :=
  ⟨fun r s x => (smul_smul r s x).symm⟩
local instance identityLeftQuotientSelfTower : IsScalarTower κ κ Q :=
  ⟨fun r s x => (smul_smul r s x).symm⟩
local instance identityLeftAlgebraSelfTower :
    @IsScalarTower κ κ O (Algebra.toSMul : SMul κ κ)
      (Algebra.toSMul : SMul κ O) (Algebra.toSMul : SMul κ O) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance identityLeftQuotientAlgebraSelfTower :
    @IsScalarTower κ κ Q (Algebra.toSMul : SMul κ κ)
      (Algebra.toSMul : SMul κ Q) (Algebra.toSMul : SMul κ Q) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance identityLeftTensorRing : CommRing (Q ⊗[κ] O) :=
  Algebra.TensorProduct.instCommRing
local instance identityLeftTensorAlgebra : Algebra κ (Q ⊗[κ] O) :=
  Algebra.TensorProduct.instAlgebra
local instance identityLeftQuotientTensorRing : CommRing (Q ⊗[κ] Q) :=
  Algebra.TensorProduct.instCommRing
local instance identityLeftQuotientTensorAlgebra : Algebra κ (Q ⊗[κ] Q) :=
  Algebra.TensorProduct.instAlgebra
local instance identityLeftGroup : GrpObj (AffineEtaleReduction.affine (A := κ) O) :=
  M.componentResidueGroupObject D m
local instance identityLeftQuotientGroup : GrpObj (AffineEtaleReduction.affine (A := κ) Q) :=
  M.identityKernelGroup D m

open AffineEtaleReduction

/-- The identity group acts on the ambient residue group by left
multiplication along its inclusion. -/
def identityKernelLeftCoaction : O →ₐ[κ] Q ⊗[κ] O :=
  (Algebra.TensorProduct.map q (AlgHom.id κ O)).comp (comultiplication (A := κ) O)

/-- Restricting the second factor of the ambient left action gives the
multiplication of the identity group on the entire quotient. -/
theorem identityKernelLeftCoaction_comp_quotient :
    (Algebra.TensorProduct.map (AlgHom.id κ Q) q).comp
        (M.identityKernelLeftCoaction D m) =
      (comultiplication (A := κ) Q).comp q := by
  letI : IsMonHom (affineMap q) := M.identityKernelInclusion_isMonHom D m
  rw [identityKernelLeftCoaction, ← AlgHom.comp_assoc,
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  exact (AffineGroupMorphismCoordinates.comultiplication (k := κ) q).symm

/-- The generator of the whole complement ideal vanishes after restricting
the ambient action. -/
theorem identityKernelLeftCoaction_complement :
    Algebra.TensorProduct.map (AlgHom.id κ Q) q
        (M.identityKernelLeftCoaction D m (1 - M.identityResidueIdempotent D m)) =
      0 := by
  let c : O := 1 - M.identityResidueIdempotent D m
  change ((Algebra.TensorProduct.map (AlgHom.id κ Q) q).comp
    (M.identityKernelLeftCoaction D m)) c = 0
  rw [identityKernelLeftCoaction_comp_quotient, AlgHom.comp_apply]
  have hc : q c = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton c))
  rw [hc, map_zero]

end LocalDensityMass.BasedLattice
