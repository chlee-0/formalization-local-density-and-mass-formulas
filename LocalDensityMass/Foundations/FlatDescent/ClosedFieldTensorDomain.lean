import LocalDensityMass.Foundations.HopfAlgebras.CocommutativeComoduleLine
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGeometricPointDetection

/-! Tensor products of domains over a closed field. Rational
specialization detects a nonzero coefficient of each of TWO entire tensors. -/
noncomputable section
open scoped TensorProduct
universe u
namespace LocalDensityMass.ClosedFieldTensor
open FiniteCoordinateSubcomodule
variable {k R S : Type u} [Field k] [IsAlgClosed k]
  [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IsDomain R]
  [CommRing S] [Algebra k S] [IsDomain S]

/-- A nonzero coefficient survives an rational specialization. -/
theorem exists_point_ne_zero (r : R) (hr : r ≠ 0) :
    ∃ p : R →ₐ[k] k, p r ≠ 0 := by
  by_contra h
  have hn := ComponentGeometricPoint.nilpotent_of_all_points_zero r (by simpa using h)
  exact hr (IsNilpotent.eq_zero hn)

/-- Specialize the first factor. The entire second-factor algebra is retained. -/
def evaluate (p : R →ₐ[k] k) : R ⊗[k] S →ₐ[k] S :=
  Algebra.TensorProduct.lift ((Algebra.ofId k S).comp p) (AlgHom.id k S)
    (fun _ _ => Commute.all _ _)

/-- Every right-functional coefficient commutes with specialization. -/
theorem slice_evaluate (p : R →ₐ[k] k) (φ : S →ₗ[k] k) (z : R ⊗[k] S) :
    φ (evaluate p z) = p (slice φ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    simp only [evaluate,Algebra.TensorProduct.lift_tmul,AlgHom.comp_apply,AlgHom.id_apply,slice_tmul]
    change φ (algebraMap k S (p x) * y) = p ((φ y) • x)
    rw [← Algebra.smul_def,map_smul,map_smul]
    simp [smul_eq_mul,mul_comm]


/-- Both nonzero tensors survive ONE rational specialization. -/
theorem exists_point_two (x y : R ⊗[k] S) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ p : R →ₐ[k] k, evaluate p x ≠ 0 ∧ evaluate p y ≠ 0 := by
  have ex : ∃ φ : S →ₗ[k] k, slice φ x ≠ 0 := by
    by_contra h
    exact hx (CocommutativeComodule.tensor_eq_zero x (by simpa using h))
  have ey : ∃ ψ : S →ₗ[k] k, slice ψ y ≠ 0 := by
    by_contra h
    exact hy (CocommutativeComodule.tensor_eq_zero y (by simpa using h))
  obtain ⟨φ,hφ⟩ := ex
  obtain ⟨ψ,hψ⟩ := ey
  obtain ⟨p,hp⟩ := exists_point_ne_zero (k := k) (slice φ x * slice ψ y) (mul_ne_zero hφ hψ)
  have hφp : p (slice φ x) ≠ 0 := (mul_ne_zero_iff.mp (by simpa using hp)).1
  have hψp : p (slice ψ y) ≠ 0 := (mul_ne_zero_iff.mp (by simpa using hp)).2
  refine ⟨p,fun h => hφp ?_,fun h => hψp ?_⟩
  · rw [← slice_evaluate p φ x,h,map_zero]
  · rw [← slice_evaluate p ψ y,h,map_zero]

/-- No zero divisors in the tensor of the two given domains. No
tensor-domain or geometric-integrality certificate is supplied. -/
theorem domain : IsDomain (R ⊗[k] S) := by
  obtain ⟨p,_⟩ := exists_point_ne_zero (k := k) (1 : R) one_ne_zero
  letI : Nontrivial (R ⊗[k] S) := ⟨⟨1,0,fun h => one_ne_zero (by
    have hh := congrArg (evaluate (S := S) p) h
    simpa only [map_one,map_zero] using hh)⟩⟩
  letI : NoZeroDivisors (R ⊗[k] S) := ⟨by
    intro x y hxy
    by_cases hx : x = 0
    · exact Or.inl hx
    · by_cases hy : y = 0
      · exact Or.inr hy
      · obtain ⟨p,hp,hq⟩ := exists_point_two x y hx hy
        exact False.elim ((mul_ne_zero hp hq) (by rw [← map_mul,hxy,map_zero]))⟩
  exact NoZeroDivisors.to_isDomain _
end LocalDensityMass.ClosedFieldTensor
