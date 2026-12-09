import LocalDensityMass.Geometry.Smoothening.OddFixedDualNumberTangent
import LocalDensityMass.Foundations.OrthogonalGroups.RadicalComplementCorrection
import LocalDensityMass.Foundations.Representations.FixedVectorMatrixLift
import LocalDensityMass.Geometry.Smoothening.QuadraticTangentRank
import Mathlib.RingTheory.HopkinsLevitzki

/-! The fixed-vector derivative kernel is counted by alternating forms
on the space. The radical-valued row is retained explicitly. -/
noncomputable section
open Module Matrix
open scoped TensorProduct
namespace LocalDensityMass.OddFixedTangentRank
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Module.Free K V]
  {r : ℕ} (b : Basis (Fin r) K V) (Q : QuadraticForm K V) (r₀ : V) (ℓ : V →ₗ[K] K)
open QuadraticOrthogonal

/-- Same quadratic derivative and exact vector, before scalar notation. -/
def kernel : Submodule K (Matrix (Fin r) (Fin r) K) :=
  LinearMap.ker (identityQuadraticDerivativeLinear b Q) ⊓
    LinearMap.ker ((LinearMap.applyₗ r₀).comp (Matrix.toLin b b).toLinearMap)

/-- The radical row is the functional applied after N. -/
def tangentForm : Matrix (Fin r) (Fin r) K →ₗ[K] LinearMap.BilinForm K V where
  toFun N := LinearMap.BilinForm.compRight (augmentedPolar ℓ Q) (Matrix.toLin b b N) -
    (ℓ.comp (Matrix.toLin b b N)).smulRight ℓ
  map_add' N P := by
    ext x y
    change augmentedPolar ℓ Q x (Matrix.toLin b b (N+P) y) -
      ℓ (Matrix.toLin b b (N+P) x)*ℓ y = _
    simp only [map_add,LinearMap.add_apply,LinearMap.BilinForm.compRight_apply,
      LinearMap.sub_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,LinearMap.smul_apply,
      RingHom.id_apply,smul_eq_mul]
    ring
  map_smul' c N := by
    ext x y
    change augmentedPolar ℓ Q x (Matrix.toLin b b (c • N) y) -
      ℓ (Matrix.toLin b b (c • N) x)*ℓ y = _
    simp only [map_smul,LinearMap.smul_apply,LinearMap.BilinForm.compRight_apply,
      LinearMap.sub_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,LinearMap.smul_apply,
      RingHom.id_apply,smul_eq_mul]
    ring

theorem tangentForm_apply (N : Matrix (Fin r) (Fin r) K) (x y : V) :
    tangentForm b Q ℓ N x y = augmentedPolar ℓ Q x (Matrix.toLin b b N y) -
      ℓ (Matrix.toLin b b N x)*ℓ y := rfl

/-- The inverse retains the radical row T(r0,-), not just the complement block. -/
def rowAdjustedForm (T : LinearMap.BilinForm K V) : LinearMap.BilinForm K V :=
  T + (T r₀).smulRight ℓ

theorem rowAdjustedForm_apply (T : LinearMap.BilinForm K V) (x y : V) :
    rowAdjustedForm r₀ ℓ T x y = T x y + T r₀ x * ℓ y := rfl

/-- A single alternating form reconstructs the same matrix. -/
def inverseMatrix (T : LinearMap.BilinForm K V) : Matrix (Fin r) (Fin r) K :=
  (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q))⁻¹ *
    LinearMap.BilinForm.toMatrix b (rowAdjustedForm r₀ ℓ T)

theorem inverseMatrix_pairing
    (hu : IsUnit (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det)
    (T : LinearMap.BilinForm K V) (x y : V) :
    augmentedPolar ℓ Q x (Matrix.toLin b b (inverseMatrix b Q r₀ ℓ T) y) =
      rowAdjustedForm r₀ ℓ T x y := by
  have h : LinearMap.BilinForm.compRight (augmentedPolar ℓ Q)
      (Matrix.toLin b b (inverseMatrix b Q r₀ ℓ T)) = rowAdjustedForm r₀ ℓ T := by
    apply (LinearMap.BilinForm.toMatrix b).injective
    rw [LinearMap.BilinForm.toMatrix_compRight,LinearMap.toMatrix_toLin]
    change _ * (_⁻¹ * _) = _
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]
  exact congrArg (fun C : LinearMap.BilinForm K V => C x y) h

theorem alternating_cross (T : LinearMap.BilinForm K V) (hT : ∀ x, T x x=0) (x y : V) :
    T x y + T y x = 0 := by
  have h := hT (x+y)
  simpa only [map_add,LinearMap.add_apply,hT,zero_add,add_zero,add_comm] using h

variable (hℓ : ℓ r₀=1) (hker : LinearMap.ker Q.polarBilin=Submodule.span K {r₀})
include hℓ hker

theorem tangentForm_radical (N : Matrix (Fin r) (Fin r) K)
    (hN : Matrix.toLin b b N r₀=0) (y : V) :
    tangentForm b Q ℓ N r₀ y = ℓ (Matrix.toLin b b N y) := by
  have hr : r₀ ∈ LinearMap.ker Q.polarBilin := by
    rw [hker]; exact Submodule.subset_span (Set.mem_singleton r₀)
  have hz : Q.polarBilin r₀ (Matrix.toLin b b N y)=0 := LinearMap.congr_fun hr _
  rw [tangentForm_apply,augmentedPolar_apply,hz,hℓ,hN,map_zero,one_mul,zero_mul,
    zero_add,sub_zero]

theorem inverseMatrix_functional
    (hu : IsUnit (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det)
    (T : LinearMap.BilinForm K V) (hT : ∀ x, T x x=0) (y : V) :
    ℓ (Matrix.toLin b b (inverseMatrix b Q r₀ ℓ T) y) = T r₀ y := by
  have hr : r₀ ∈ LinearMap.ker Q.polarBilin := by
    rw [hker]; exact Submodule.subset_span (Set.mem_singleton r₀)
  have hz : Q.polarBilin r₀ (Matrix.toLin b b (inverseMatrix b Q r₀ ℓ T) y)=0 :=
    LinearMap.congr_fun hr _
  have h := inverseMatrix_pairing b Q r₀ ℓ hu T r₀ y
  simpa only [augmentedPolar_apply,hz,hℓ,one_mul,zero_add,rowAdjustedForm_apply,
    hT,zero_mul,add_zero] using h

theorem inverseMatrix_mem
    (T : LinearMap.BilinForm K V) (hT : ∀ x, T x x=0) :
    inverseMatrix b Q r₀ ℓ T ∈ kernel b Q r₀ := by
  have hA := augmentedPolar_nondegenerate Q r₀ ℓ hℓ hker
  have hu : IsUnit (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det :=
    isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hA)
  refine ⟨funext fun x => ?_,?_⟩
  · have h := inverseMatrix_pairing b Q r₀ ℓ hu T x x
    rw [augmentedPolar_apply,rowAdjustedForm_apply,hT,
      inverseMatrix_functional b Q r₀ ℓ hℓ hker hu T hT] at h
    change Q.polarBilin x (Matrix.toLin b b (inverseMatrix b Q r₀ ℓ T) x)=0
    linear_combination h
  · change Matrix.toLin b b (inverseMatrix b Q r₀ ℓ T) r₀=0
    apply hA.2
    intro x
    rw [inverseMatrix_pairing b Q r₀ ℓ hu,rowAdjustedForm_apply,hℓ,mul_one]
    exact alternating_cross T hT x r₀

/-- Both inverse maps: no full odd tangent count, no discarded radical row. -/
def alternatingEquiv : kernel b Q r₀ ≃ₗ[K] QuadraticTangentRank.alternating K r := by
  have hA := augmentedPolar_nondegenerate Q r₀ ℓ hℓ hker
  have hu : IsUnit (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det :=
    isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hA)
  exact
    { toFun := fun N => ⟨LinearMap.BilinForm.toMatrix b (tangentForm b Q ℓ N.val),by
        apply (QuadraticTangentRank.bilinear_self_zero_iff K r b _).mp
        intro x
        rw [tangentForm_apply,augmentedPolar_apply]
        have h := congrFun N.property.1 x
        change Q.polarBilin x (Matrix.toLin b b N.val x)=0 at h
        rw [h]
        ring⟩
      invFun := fun S => ⟨inverseMatrix b Q r₀ ℓ (Matrix.toBilin b S.val),by
        apply inverseMatrix_mem b Q r₀ ℓ hℓ hker
        apply (QuadraticTangentRank.bilinear_self_zero_iff K r b _).mpr
        rw [LinearMap.BilinForm.toMatrix_toBilin]
        exact S.property⟩
      left_inv := fun N => by
        apply Subtype.ext
        change inverseMatrix b Q r₀ ℓ (Matrix.toBilin b
          (LinearMap.BilinForm.toMatrix b (tangentForm b Q ℓ N.val))) = N.val
        rw [Matrix.toBilin_toMatrix]
        have hf : rowAdjustedForm r₀ ℓ (tangentForm b Q ℓ N.val) =
            LinearMap.BilinForm.compRight (augmentedPolar ℓ Q) (Matrix.toLin b b N.val) := by
          ext x y
          rw [rowAdjustedForm_apply,tangentForm_radical b Q r₀ ℓ hℓ hker N.val N.property.2,
            tangentForm_apply,LinearMap.BilinForm.compRight_apply]
          change _ - _ + _ = _
          ring
        change _⁻¹ * LinearMap.BilinForm.toMatrix b (rowAdjustedForm r₀ ℓ
          (tangentForm b Q ℓ N.val)) = N.val
        rw [hf,LinearMap.BilinForm.toMatrix_compRight,LinearMap.toMatrix_toLin,
          ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]
      right_inv := fun S => by
        apply Subtype.ext
        change LinearMap.BilinForm.toMatrix b (tangentForm b Q ℓ
          (inverseMatrix b Q r₀ ℓ (Matrix.toBilin b S.val))) = S.val
        have hT : ∀ x, Matrix.toBilin b S.val x x=0 := by
          apply (QuadraticTangentRank.bilinear_self_zero_iff K r b _).mpr
          rw [LinearMap.BilinForm.toMatrix_toBilin];exact S.property
        have hf : tangentForm b Q ℓ (inverseMatrix b Q r₀ ℓ (Matrix.toBilin b S.val)) =
            Matrix.toBilin b S.val := by
          ext x y
          rw [tangentForm_apply,inverseMatrix_pairing b Q r₀ ℓ hu,
            inverseMatrix_functional b Q r₀ ℓ hℓ hker hu _ hT,rowAdjustedForm_apply]
          exact add_sub_cancel_right _ _
        rw [hf,LinearMap.BilinForm.toMatrix_toBilin]
      map_add' := fun N P => by
        apply Subtype.ext
        change LinearMap.BilinForm.toMatrix b (tangentForm b Q ℓ (N.val+P.val)) = _
        rw [map_add,map_add]
        rfl
      map_smul' := fun c N => by
        apply Subtype.ext
        change LinearMap.BilinForm.toMatrix b (tangentForm b Q ℓ (c • N.val)) = _
        rw [map_smul,map_smul]
        rfl }

theorem kernel_finrank : Module.finrank K (kernel b Q r₀) = r*(r-1)/2 :=
  (alternatingEquiv b Q r₀ ℓ hℓ hker).finrank_eq.trans
    (QuadraticTangentRank.alternating_finrank K r)
end LocalDensityMass.OddFixedTangentRank

namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {k V K : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [Module.Free k V] [Field K] [Algebra k K] {r : ℕ}
  (b : Basis (Fin r) k V) (Q : QuadraticForm k V) (r₀ : V)

/-- Radical and scalar kernel extension supply all receiving inputs. -/
theorem fixedIdentityCotangentDual_finrank (hQr : Q r₀≠0)
    (hker : LinearMap.ker Q.polarBilin=Submodule.span k {r₀}) :
    letI := fixedIdentityPointAlgebra b Q r₀ K
    letI := fixedIdentityPointTower b Q r₀ K
    Module.finrank K ((K ⊗[FixedRadicalRing b Q r₀] Ω[FixedRadicalRing b Q r₀⁄k]) →ₗ[K] K)
      = r*(r-1)/2 := by
  letI := fixedIdentityPointAlgebra b Q r₀ K
  letI := fixedIdentityPointTower b Q r₀ K
  obtain ⟨ℓ,hℓ,_hND⟩ := exists_polar_complement b Q r₀ hQr hker
  have he : fixedQuadraticDerivativeKernel (K := K) b Q r₀ =
      OddFixedTangentRank.kernel (b.baseChange K) (ScalarExtension.quadratic (T := K) Q)
        ((1 : K) ⊗ₜ[k] r₀) := rfl
  have hdim : Module.finrank K (fixedQuadraticDerivativeKernel (K := K) b Q r₀)=r*(r-1)/2 := by
    rw [he]
    exact OddFixedTangentRank.kernel_finrank (b.baseChange K) _ ((1 : K) ⊗ₜ[k] r₀)
      (scalarFunctional ℓ) (scalarFunctional_normalized r₀ ℓ hℓ)
      (scalar_polar_kernel_eq_line Q r₀ hker)
  exact (fixedIdentityCotangentDualKernelEquiv b Q r₀).finrank_eq.trans hdim

/-- Quotient finite type supplies finite relative Omega before finite duality. -/
theorem fixedIdentityCotangent_finrank (hQr : Q r₀≠0)
    (hker : LinearMap.ker Q.polarBilin=Submodule.span k {r₀}) :
    letI := fixedIdentityPointAlgebra b Q r₀ K
    letI := fixedIdentityPointTower b Q r₀ K
    Module.finrank K (K ⊗[FixedRadicalRing b Q r₀] Ω[FixedRadicalRing b Q r₀⁄k])
      = r*(r-1)/2 := by
  classical
  letI := fixedIdentityPointAlgebra b Q r₀ K
  letI := fixedIdentityPointTower b Q r₀ K
  let W := K ⊗[FixedRadicalRing b Q r₀] Ω[FixedRadicalRing b Q r₀⁄k]
  letI : Algebra.FiniteType k (FixedRadicalRing b Q r₀) := fixedFiniteType b Q r₀
  letI : Module.Finite (FixedRadicalRing b Q r₀) Ω[FixedRadicalRing b Q r₀⁄k] := inferInstance
  letI : Module.Finite K W := inferInstance
  have hd : Module.finrank K (W →ₗ[K] K)=Module.finrank K W :=
    (Module.Basis.ofVectorSpace K W).toDualEquiv.symm.finrank_eq
  exact hd.symm.trans (fixedIdentityCotangentDual_finrank b Q r₀ hQr hker)
end LocalDensityMass.QuadraticOrthogonal
