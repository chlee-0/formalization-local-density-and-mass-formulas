import LocalDensityMass.Geometry.Smoothening.OddFixedQuadraticCotangent
import LocalDensityMass.Geometry.Smoothening.QuadraticDualNumberTangent

/-! Scalar epsilon extraction keeps the fixed vector exactly, in
addition to every quadratic derivative and diagonal equation. -/
noncomputable section
open Module TrivSqZeroExt TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {k V K : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [Module.Free k V] [CommRing K] [Algebra k K] {r : ℕ}
  (b : Basis (Fin r) k V) (Q : QuadraticForm k V) (r₀ : V)

/-- Coefficient of the same scalar-extended fixed-vector action. -/
theorem dualFixedVector_repr (N : Matrix (Fin r) (Fin r) K) (i : Fin r) :
    (b.baseChange (DualNumber K)).repr
      (fixedVectorDerivative b r₀ (N.map inr)) i =
        inr ((b.baseChange K).repr (fixedVectorDerivative b r₀ N) i) := by
  change (b.baseChange (DualNumber K)).repr
    (Matrix.toLin (b.baseChange (DualNumber K)) (b.baseChange (DualNumber K))
      (N.map inr) (1 ⊗ₜ[k] r₀)) i =
    inr ((b.baseChange K).repr
      (Matrix.toLin (b.baseChange K) (b.baseChange K) N (1 ⊗ₜ[k] r₀)) i)
  rw [Matrix.repr_toLin,Matrix.repr_toLin]
  simp only [Matrix.mulVec,dotProduct,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one,
    Matrix.map_apply]
  change (∑ j, inr (N i j) * inl (algebraMap k K (b.repr r₀ j))) =
    inr (∑ j, N i j * algebraMap k K (b.repr r₀ j))
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.fst_sum,TrivSqZeroExt.snd_sum,DualNumber.snd_mul]

/-- Epsilon fixed-vector vanishing is precisely the scalar condition. -/
theorem dualFixedVector_zero_iff (N : Matrix (Fin r) (Fin r) K) :
    fixedVectorDerivative b r₀ (N.map (inr : K → DualNumber K)) = 0 ↔
      fixedVectorDerivative b r₀ N = 0 := by
  constructor
  · intro h
    apply (b.baseChange K).repr.injective
    apply Finsupp.ext
    intro i
    have hi := dualFixedVector_repr b r₀ N i
    rw [h,map_zero,Finsupp.zero_apply] at hi
    exact (congrArg TrivSqZeroExt.snd hi).symm
  · intro h
    apply (b.baseChange (DualNumber K)).repr.injective
    apply Finsupp.ext
    intro i
    rw [dualFixedVector_repr,h,map_zero,Finsupp.zero_apply]
    rfl

/-- Whole quadratic kernel WITH the exact fixed vector. -/
def fixedQuadraticDerivativeKernel : Submodule K (Matrix (Fin r) (Fin r) K) :=
  LinearMap.ker (identityQuadraticDerivativeLinear (b.baseChange K)
    (ScalarExtension.quadratic (T := K) Q)) ⊓ LinearMap.ker (fixedVectorDerivative b r₀)

/-- Both scalar matrix maps are snd/inr, with every fixed-vector equation. -/
def fixedDualTangentKernelEquiv :
    (fixedSquareZeroTangent b Q r₀ (DualNumberTangent.ideal K)).restrictScalars K ≃ₗ[K]
      fixedQuadraticDerivativeKernel (K := K) b Q r₀ where
  toFun N := ⟨N.val.map snd,by
    refine ⟨(dualTangentKernelEquiv b Q ⟨N.val,N.property.1⟩).property,?_⟩
    have he : (N.val.map snd).map (inr : K → DualNumber K)=N.val := by
      apply Matrix.ext
      intro i j
      apply TrivSqZeroExt.ext
      · exact ((DualNumberTangent.mem_ideal K _).mp (N.property.1.1 i j)).symm
      · rfl
    apply (dualFixedVector_zero_iff b r₀ (N.val.map snd)).mp
    rw [he]
    exact N.property.2⟩
  invFun N := ⟨N.val.map inr,by
    refine ⟨((dualTangentKernelEquiv b Q).symm ⟨N.val,N.property.1⟩).property,?_⟩
    exact (dualFixedVector_zero_iff b r₀ N.val).mpr N.property.2⟩
  left_inv N := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · exact ((DualNumberTangent.mem_ideal K _).mp (N.property.1.1 i j)).symm
    · rfl
  right_inv N := by apply Subtype.ext; ext i j; simp
  map_add' N P := by apply Subtype.ext; rfl
  map_smul' c N := by apply Subtype.ext; rfl

/-- The same fixed quotient's relative identity cotangent dual, with both
inverse linear maps. No nilradical differential cancellation or rank premise. -/
def fixedIdentityCotangentDualKernelEquiv :
    letI := fixedIdentityPointAlgebra b Q r₀ K
    letI := fixedIdentityPointTower b Q r₀ K
    ((K ⊗[FixedRadicalRing b Q r₀] Ω[FixedRadicalRing b Q r₀⁄k]) →ₗ[K] K) ≃ₗ[K]
      fixedQuadraticDerivativeKernel (K := K) b Q r₀ := by
  letI := fixedIdentityPointAlgebra b Q r₀ K
  letI := fixedIdentityPointTower b Q r₀ K
  exact (fixedIdentityCotangentDualEpsilonEquiv b Q r₀).trans
    (fixedDualTangentKernelEquiv b Q r₀)
end LocalDensityMass.QuadraticOrthogonal
