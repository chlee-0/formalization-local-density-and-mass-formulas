import LocalDensityMass.Foundations.GroupSchemes.Stages
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! Phi modulo the image of the same previous A-stage psi. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
local instance (m : ℕ) : AddCommGroup (L.smoothStage m) := Module.addCommMonoidToAddCommGroup A

local instance : AddCommGroup L.initialForms := Module.addCommMonoidToAddCommGroup A

/-- The adjoint preserves each A-stage. -/
def smoothStageAdjoint (m : ℕ) : L.smoothStage m →ₗ[A] L.smoothStage m :=
  (L.initialAdjoint.comp (L.smoothStage m).toSubmodule.subtype).codRestrict
    (L.smoothStage m).toSubmodule (fun X => L.smoothStage_adjoint_mem m X.property)

/-- The psi is restricted to the same stage, not its stabilized image. -/
def smoothStagePsi (m : ℕ) : L.smoothStage m →ₗ[A] L.initialForms :=
  L.initialPsi.comp (L.smoothStage m).toSubmodule.subtype

/-- Every cross term has its preimage in the same previous stage. -/
private theorem choStagePhiCross_zero (m : ℕ) (X Y : L.smoothStage m) :
    (Submodule.Quotient.mk (L.initialPsi (L.initialAdjoint X.val*Y.val)) :
      L.initialForms ⧸ LinearMap.range (L.smoothStagePsi m))=0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨⟨L.initialAdjoint X.val*Y.val,
    (L.smoothStage m).mul_mem (L.smoothStage_adjoint_mem m X.property) Y.property⟩,rfl⟩

/-- The quotient value is an integral quadratic map with zero companion. -/
def smoothStagePhiBarQuadratic (m : ℕ) : QuadraticMap A (L.smoothStage m)
    (L.initialForms ⧸ LinearMap.range (L.smoothStagePsi m)) where
  toFun X := Submodule.Quotient.mk (L.initialPhi X.val)
  toFun_smul a X := by
    change (Submodule.Quotient.mk (L.initialPhi (a • X.val)) :
      L.initialForms ⧸ LinearMap.range (L.smoothStagePsi m))=_
    rw [L.initialPhi_smul,Submodule.Quotient.mk_smul]
  exists_companion' := ⟨0,by
    intro X Y
    change (Submodule.Quotient.mk (L.initialPhi (X.val+Y.val)) :
      L.initialForms ⧸ LinearMap.range (L.smoothStagePsi m))=_
    rw [L.initialPhi_add,Submodule.Quotient.mk_add,Submodule.Quotient.mk_add,
      choStagePhiCross_zero L m X Y]
    simp only [LinearMap.zero_apply,add_zero]⟩

/-- Vanishing is exactly a psi witness in the same previous A-stage. -/
theorem smoothStagePhiBarQuadratic_eq_zero_iff (m : ℕ) (X : L.smoothStage m) :
    L.smoothStagePhiBarQuadratic m X=0 ↔
      ∃ Z ∈ L.smoothStage m,L.initialPhi X.val=L.initialPsi Z := by
  change (Submodule.Quotient.mk (L.initialPhi X.val) :
    L.initialForms ⧸ LinearMap.range (L.smoothStagePsi m))=0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨Z,hZ⟩
    exact ⟨Z.val,Z.property,hZ.symm⟩
  · rintro ⟨Z,hZ,h⟩
    exact ⟨⟨Z,hZ⟩,h.symm⟩

/-- The quotient value lies in its two-torsion, with a same-stage witness. -/
theorem smoothStagePhiBarQuadratic_two_smul (m : ℕ) (X : L.smoothStage m) :
    (2:A) • L.smoothStagePhiBarQuadratic m X=0 := by
  change (2:A) • (Submodule.Quotient.mk (L.initialPhi X.val) :
    L.initialForms ⧸ LinearMap.range (L.smoothStagePsi m))=0
  rw [←Submodule.Quotient.mk_smul,←L.initialPsi_adjoint_square]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨⟨L.initialAdjoint X.val*X.val,
    (L.smoothStage m).mul_mem (L.smoothStage_adjoint_mem m X.property) X.property⟩,rfl⟩

/-- No inverse2 is used:the entire quotient value has zero polar bilinear map. -/
theorem smoothStagePhiBarQuadratic_polar (m : ℕ) :
    (L.smoothStagePhiBarQuadratic m).polarBilin=0 := by
  ext X Y
  rw [QuadraticMap.polarBilin_apply_apply]
  change (Submodule.Quotient.mk (L.initialPhi (X.val+Y.val)) :
    L.initialForms ⧸ LinearMap.range (L.smoothStagePsi m))-
      Submodule.Quotient.mk (L.initialPhi X.val)-
      Submodule.Quotient.mk (L.initialPhi Y.val)=0
  rw [L.initialPhi_add,Submodule.Quotient.mk_add,Submodule.Quotient.mk_add,
    choStagePhiCross_zero L m X Y]
  abel

/-- Both phi/adjoint-phi conditions recover the source successor stage. -/
theorem smoothStage_succ_iff_phiBar (m : ℕ) (X : L.smoothStage m) :
    X.val ∈ L.smoothStage (m+1) ↔
      L.smoothStagePhiBarQuadratic m X=0 ∧
      L.smoothStagePhiBarQuadratic m (L.smoothStageAdjoint m X)=0 := by
  rw [L.smoothStage_succ_iff]
  simp only [smoothStagePhiBarQuadratic_eq_zero_iff,smoothStageAdjoint,
    LinearMap.codRestrict_apply,LinearMap.comp_apply,Submodule.coe_subtype]
  exact and_iff_right X.property
end LocalDensityMass.BasedLattice
