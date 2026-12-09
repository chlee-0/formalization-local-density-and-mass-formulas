import LocalDensityMass.Geometry.Components.OddComponents.TwistIdentityLeftCoaction
import LocalDensityMass.Geometry.Components.OddComponents.TwistLeftCoactionScalarAlgebra
import LocalDensityMass.Geometry.Components.OddComponents.AuxiliaryPlaneTwist

/-! Scalar extension of the identity quotient square. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (M : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) (τ : A)

local notation "O" => M.componentResidueRing D m
local notation "Q" => M.identityKernelRing D m
local notation "q" => M.identityKernelQuotient D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance scalarIdentityLeftRing : CommRing O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance scalarIdentityLeftAlgebra : Algebra κ O := M.componentResidueRingAlgebra D m
local instance scalarIdentityLeftQuotientRing : CommRing Q := inferInstance
local instance scalarIdentityLeftQuotientAlgebra : Algebra κ Q := inferInstance
local instance scalarIdentityLeftModule : Module κ O := Algebra.toModule
local instance scalarIdentityLeftQuotientModule : Module κ Q := Algebra.toModule
local instance scalarIdentityLeftSelfTower : IsScalarTower κ κ O :=
  ⟨fun r s x => (smul_smul r s x).symm⟩
local instance scalarIdentityLeftQuotientSelfTower : IsScalarTower κ κ Q :=
  ⟨fun r s x => (smul_smul r s x).symm⟩
local instance scalarIdentityLeftAlgebraSelfTower :
    @IsScalarTower κ κ O (Algebra.toSMul : SMul κ κ)
      (Algebra.toSMul : SMul κ O) (Algebra.toSMul : SMul κ O) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance scalarIdentityLeftQuotientAlgebraSelfTower :
    @IsScalarTower κ κ Q (Algebra.toSMul : SMul κ κ)
      (Algebra.toSMul : SMul κ Q) (Algebra.toSMul : SMul κ Q) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance scalarIdentityLeftTensorRing : CommRing (Q ⊗[κ] O) :=
  Algebra.TensorProduct.instCommRing
local instance scalarIdentityLeftTensorAlgebra : Algebra κ (Q ⊗[κ] O) :=
  Algebra.TensorProduct.instAlgebra
local instance scalarIdentityLeftQuotientTensorRing : CommRing (Q ⊗[κ] Q) :=
  Algebra.TensorProduct.instCommRing
local instance scalarIdentityLeftQuotientTensorAlgebra : Algebra κ (Q ⊗[κ] Q) :=
  Algebra.TensorProduct.instAlgebra
local instance scalarIdentityLeftQuotientGroup :
    GrpObj (AffineEtaleReduction.affine (A := κ) Q) :=
  M.identityKernelGroup D m

/-- Over the quadratic residue algebra, restricting the acted-on
factor gives left multiplication on the identity-component
group. -/
theorem identityKernelScalarLeftCoaction_comp_quotient :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
    letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
    letI : CommRing (Bκ ⊗[κ] O) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (Bκ ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
    letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
    letI : CommRing (Q ⊗[κ] (Bκ ⊗[κ] O)) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (Q ⊗[κ] (Bκ ⊗[κ] O)) := Algebra.TensorProduct.instAlgebra
    letI : CommRing (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instAlgebra
    let qB := Algebra.TensorProduct.map (AlgHom.id κ Bκ) q
    (Algebra.TensorProduct.map (AlgHom.id κ Q) qB).comp
        (scalarLeftCoaction (B := Bκ) (M.identityKernelLeftCoaction D m)) =
      (scalarLeftCoaction (B := Bκ) (AffineEtaleReduction.comultiplication (A := κ) Q)).comp qB := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] O) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  letI : CommRing (Q ⊗[κ] (Bκ ⊗[κ] O)) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Q ⊗[κ] (Bκ ⊗[κ] O)) := Algebra.TensorProduct.instAlgebra
  letI : CommRing (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instAlgebra
  exact scalarLeftCoaction_comp (B := Bκ) _ _ q (M.identityKernelLeftCoaction_comp_quotient D m)


end LocalDensityMass.BasedLattice
