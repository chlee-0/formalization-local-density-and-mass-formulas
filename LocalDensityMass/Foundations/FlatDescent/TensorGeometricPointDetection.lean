import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGeometricPointDetection

/-! Rational points of a finite-type algebra over an algebraically closed base
field detect nilpotence even after arbitrary field extension. Receiving algebras
may be nonreduced. Only finite tensor support is used. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.TensorGeometricPoint
universe u
variable {k K R : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing R] [Algebra k R]

/-- Scalar-extension evaluation along an base-field point. -/
def evaluate (p : R →ₐ[k] k) : K ⊗[k] R →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) ((Algebra.ofId k K).comp p)
    (fun _ _ => Commute.all _ _)

theorem evaluate_tmul (p : R →ₐ[k] k) (a : K) (r : R) :
    evaluate p (a ⊗ₜ[k] r) = a * algebraMap k K (p r) := rfl

/-- Arbitrary-basis finite expansion of the entire scalar tensor. -/
theorem basis_expansion {ι : Type u} (b : Module.Basis ι k K) (z : K ⊗[k] R) :
    let c := (b.baseChange R).repr ((TensorProduct.comm k K R) z)
    z = ∑ i ∈ c.support, b i ⊗ₜ[k] c i := by
  classical
  let c := (b.baseChange R).repr ((TensorProduct.comm k K R) z)
  have h := (b.baseChange R).linearCombination_repr ((TensorProduct.comm k K R) z)
  change (∑ i ∈ c.support, c i • (b.baseChange R) i) = (TensorProduct.comm k K R) z at h
  apply (TensorProduct.comm k K R).injective
  rw [map_sum]
  change (TensorProduct.comm k K R) z = ∑ i ∈ c.support, c i ⊗ₜ[k] b i
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul']
  simp only [smul_eq_mul, mul_one]

/-- Each scalar coefficient is zero at every rational point
when the whole tensor evaluates to zero. No field coefficient certificate. -/
theorem coefficient_points_zero {ι : Type u} (b : Module.Basis ι k K)
    (z : K ⊗[k] R) (hz : ∀ p : R →ₐ[k] k, evaluate p z = 0) (i : ι) :
    ∀ p : R →ₐ[k] k,
      p ((b.baseChange R).repr ((TensorProduct.comm k K R) z) i) = 0 := by
  classical
  let c := (b.baseChange R).repr ((TensorProduct.comm k K R) z)
  intro p
  by_cases hi : i ∈ c.support
  · have h := hz p
    rw [basis_expansion b z, map_sum] at h
    have hs : ∑ j ∈ c.support, p (c j) • b j = (0 : K) := by
      simpa only [evaluate_tmul, Algebra.smul_def, mul_comm] using h
    have hc := congrArg (fun x : K => b.repr x i) hs
    have hh : p (c i) = 0 := by
      simpa [Module.Basis.repr_self, Finsupp.single_apply, hi] using hc
    exact hh
  · have hc : c i = 0 := Finsupp.notMem_support_iff.mp hi
    change p (c i) = 0
    rw [hc, map_zero]

/-- All rational evaluations detect nilpotence in the entire
extended algebra, without reducedness or finiteness of K/k. -/
theorem nilpotent_of_points_zero [IsAlgClosed k] [Algebra.FiniteType k R]
    (z : K ⊗[k] R) (hz : ∀ p : R →ₐ[k] k, evaluate p z = 0) : IsNilpotent z := by
  classical
  let b := Module.Free.chooseBasis k K
  let c := (b.baseChange R).repr ((TensorProduct.comm k K R) z)
  rw [basis_expansion b z]
  apply isNilpotent_sum
  intro i hi
  have hn : IsNilpotent (c i) :=
    ComponentGeometricPoint.nilpotent_of_all_points_zero _ (coefficient_points_zero b z hz i)
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, ?_⟩
  rw [Algebra.TensorProduct.tmul_pow, hn, TensorProduct.tmul_zero]

/-- Idempotents are detected by OLD rational points after arbitrary
field extension. No reducedness premise on source or receiving ring. -/
theorem idempotent_eq_of_points [IsAlgClosed k] [Algebra.FiniteType k R]
    {e f : K ⊗[k] R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : ∀ p : R →ₐ[k] k, evaluate p e = evaluate p f) : e = f := by
  apply eq_of_isNilpotent_sub_of_isIdempotentElem he hf
  apply nilpotent_of_points_zero
  intro p
  rw [map_sub, h p, sub_self]

end LocalDensityMass.TensorGeometricPoint
