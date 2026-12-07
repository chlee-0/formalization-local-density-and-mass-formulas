import LocalDensityMass.Foundations.GroupSchemes.StagePhiBar
import LocalDensityMass.Lattice.StageBasis
import LocalDensityMass.Lattice.FiniteEtaleBasis
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct

/-! The previous-stage quotient over receiving algebras. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  (R : Type u) [CommRing R] [Algebra A R]
local instance : AddCommGroup L.initialForms :=
  Module.addCommMonoidToAddCommGroup A
local instance (m : ℕ) : AddCommGroup (L.smoothStage m) :=
  Module.addCommMonoidToAddCommGroup A

/-- Extend the stage quotient by the ordered integral basis, without inverse two. -/
def smoothStageTensorPhiBar (m : ℕ) : QuadraticMap R (R ⊗[A] L.smoothStage m)
    (R ⊗[A] (L.initialForms ⧸ LinearMap.range (L.smoothStagePsi m))) :=
  LinearMap.BilinMap.toQuadraticMap
    (((L.smoothStagePhiBarQuadratic m).toBilin (L.smoothStageBasis m)).baseChange R)

/-- Every pure tensor retains its square and same stage quotient value. -/
theorem smoothStageTensorPhiBar_tmul (m : ℕ) (r : R) (X : L.smoothStage m) :
    L.smoothStageTensorPhiBar R m (r ⊗ₜ[A] X)=
      (r*r) ⊗ₜ[A] L.smoothStagePhiBarQuadratic m X := by
  rw [smoothStageTensorPhiBar,LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinMap.baseChange_tmul]
  have h : ((L.smoothStagePhiBarQuadratic m).toBilin (L.smoothStageBasis m)) X X=
      L.smoothStagePhiBarQuadratic m X :=
    congrArg (fun q : QuadraticMap A (L.smoothStage m)
      (L.initialForms ⧸ LinearMap.range (L.smoothStagePsi m)) => q X)
        ((L.smoothStagePhiBarQuadratic m).toQuadraticMap_toBilin (L.smoothStageBasis m))
  rw [h]

/-- All receiving cross terms vanish in the whole same previous-stage psi quotient. -/
theorem smoothStageTensorPhiBar_polar (m : ℕ) :
    (L.smoothStageTensorPhiBar R m).polarBilin=0 := by
  let Q := L.smoothStagePhiBarQuadratic m
  let b := L.smoothStageBasis m
  apply LinearMap.ext
  intro X
  apply LinearMap.ext
  intro Y
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero,LinearMap.zero_apply]
  | add X X' hX hX' => simp only [map_add,LinearMap.add_apply,hX,hX']
  | tmul r X =>
      induction Y using TensorProduct.induction_on with
      | zero => simp only [map_zero,LinearMap.zero_apply]
      | add Y Y' hY hY' => simp only [map_add,LinearMap.add_apply,hY,hY']
      | tmul s Y =>
          change ((Q.toBilin b).baseChange R).toQuadraticMap.polarBilin
            (r ⊗ₜ[A] X) (s ⊗ₜ[A] Y)=0
          rw [LinearMap.BilinMap.polarBilin_toQuadraticMap]
          simp only [LinearMap.add_apply,LinearMap.flip_apply,LinearMap.BilinMap.baseChange_tmul]
          rw [mul_comm s r,←TensorProduct.tmul_add]
          have h : (Q.toBilin b) X Y+(Q.toBilin b) Y X=Q.polarBilin X Y := by
            change ((Q.toBilin b)+(Q.toBilin b).flip) X Y=_
            rw [←LinearMap.BilinMap.polarBilin_toQuadraticMap,Q.toQuadraticMap_toBilin b]
          rw [h]
          have hz : Q.polarBilin X Y=0 := by
            rw [show Q=L.smoothStagePhiBarQuadratic m from rfl,
              L.smoothStagePhiBarQuadratic_polar]
            rfl
          rw [hz,TensorProduct.tmul_zero]

/-- Additivity is proved in the quotient. No A-linearity of phi-bar is asserted. -/
theorem smoothStageTensorPhiBar_add (m : ℕ) (X Y : R ⊗[A] L.smoothStage m) :
    L.smoothStageTensorPhiBar R m (X+Y)=
      L.smoothStageTensorPhiBar R m X+L.smoothStageTensorPhiBar R m Y := by
  have h : (L.smoothStageTensorPhiBar R m).polarBilin X Y=0 := by
    rw [L.smoothStageTensorPhiBar_polar]
    rfl
  rw [QuadraticMap.polarBilin_apply_apply] at h
  change L.smoothStageTensorPhiBar R m (X+Y)-
    L.smoothStageTensorPhiBar R m X-L.smoothStageTensorPhiBar R m Y=0 at h
  simpa only [sub_sub,sub_eq_zero] using h

/-- Entire finite sums have only the squared left coefficients. -/
theorem smoothStageTensorPhiBar_sum {ι : Type*} [Fintype ι]
    (m : ℕ) (b : ι → R) (v : ι → L.smoothStage m) :
    L.smoothStageTensorPhiBar R m (∑ j,b j ⊗ₜ[A] v j)=
      ∑ j,(b j*b j) ⊗ₜ[A] L.smoothStagePhiBarQuadratic m (v j) := by
  classical
  have hs (s : Finset ι) : L.smoothStageTensorPhiBar R m (∑ j ∈ s,b j ⊗ₜ[A] v j)=
      ∑ j ∈ s,(b j*b j) ⊗ₜ[A] L.smoothStagePhiBarQuadratic m (v j) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,map_zero]
    | @insert j s hj ih =>
        rw [Finset.sum_insert hj,Finset.sum_insert hj,L.smoothStageTensorPhiBar_add,
          ih,L.smoothStageTensorPhiBar_tmul]
  exact hs Finset.univ

/-- The same adjoint is base-changed on the previous stage. -/
def smoothStageTensorAdjoint (m : ℕ) :
    R ⊗[A] L.smoothStage m →ₗ[R] R ⊗[A] L.smoothStage m :=
  (L.smoothStageAdjoint m).baseChange R

theorem smoothStageTensorAdjoint_tmul (m : ℕ) (r : R) (X : L.smoothStage m) :
    L.smoothStageTensorAdjoint R m (r ⊗ₜ[A] X)=
      r ⊗ₜ[A] L.smoothStageAdjoint m X := rfl

variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]

/-- Integral squared-basis detection recovers every quotient coefficient. -/
theorem smoothStageTensorPhiBar_sum_eq_zero_iff (m : ℕ)
    (v : _ → L.smoothStage m) :
    L.smoothStageTensorPhiBar O m (∑ j,D.finiteEtaleBasis O j ⊗ₜ[A] v j)=0 ↔
      ∀ j,L.smoothStagePhiBarQuadratic m (v j)=0 := by
  rw [L.smoothStageTensorPhiBar_sum O m (D.finiteEtaleBasis O) v]
  simpa only [pow_two] using D.finiteEtaleSquaredTensor_sum_eq_zero_iff O
    (L.initialForms ⧸ LinearMap.range (L.smoothStagePsi m))
    (fun j => L.smoothStagePhiBarQuadratic m (v j))

/-- Both conditions detect successor membership of every coefficient. -/
theorem smoothStageTensor_successor_coefficients (m : ℕ)
    (v : _ → L.smoothStage m) :
    (L.smoothStageTensorPhiBar O m (∑ j,D.finiteEtaleBasis O j ⊗ₜ[A] v j)=0 ∧
      L.smoothStageTensorPhiBar O m (L.smoothStageTensorAdjoint O m
        (∑ j,D.finiteEtaleBasis O j ⊗ₜ[A] v j))=0) ↔
      ∀ j,(v j).val ∈ L.smoothStage (m+1) := by
  rw [L.smoothStageTensorPhiBar_sum_eq_zero_iff D O]
  simp only [map_sum,L.smoothStageTensorAdjoint_tmul]
  rw [L.smoothStageTensorPhiBar_sum_eq_zero_iff D O]
  simp only [L.smoothStage_succ_iff_phiBar]
  exact forall_and.symm
end LocalDensityMass.BasedLattice
