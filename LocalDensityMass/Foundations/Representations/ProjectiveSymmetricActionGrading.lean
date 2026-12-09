import LocalDensityMass.Foundations.Representations.ProjectiveSymmetricAction
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveSymmetricDegrees

/-! The base changes of the existing intrinsic symmetric degree
pieces are preserved by the same scalar action. No new homogeneous ring is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct BigOperators Matrix Pointwise CategoryTheory.MonObj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {V : Type u} [AddCommGroup V] [Module k V]
  (T : Type u) [CommRing T] [Algebra k T]

/-- Extension of scalars of the same intrinsic degree piece. No basis input. -/
def symmetricScalarDegree (d : ℕ) :
    Submodule T (T ⊗[k] SymmetricAlgebra k (Module.Dual k V)) :=
  (symmetricDegree (k := k) (V := V) d).baseChange T

/-- Every homogeneous numerator retains its degree after arbitrary scalar extension. -/
theorem symmetricScalarDegree_tmul {d : ℕ}
    {x : SymmetricAlgebra k (Module.Dual k V)} (hx : x ∈ symmetricDegree (k := k) d) (a : T) :
    a ⊗ₜ[k] x ∈ symmetricScalarDegree (k := k) (V := V) T d :=
  Submodule.tmul_mem_baseChange_of_mem a hx

/-- Scalar extension commutes with these powers,including degree zero. -/
theorem symmetricScalarDegree_eq_power (d : ℕ) :
    symmetricScalarDegree (k := k) (V := V) T d = (symmetricScalarDegree (k := k) (V := V) T 1)^d := by
  let U : Submodule k (SymmetricAlgebra k (Module.Dual k V)) :=
    LinearMap.range (SymmetricAlgebra.ι k (Module.Dual k V))
  change (U^d).baseChange T = ((U^1).baseChange T)^d
  rw [pow_one,Submodule.pow_eq_span_pow_set,Submodule.baseChange_span]
  change Submodule.span T ((Algebra.TensorProduct.includeRight :
    SymmetricAlgebra k (Module.Dual k V) →ₐ[k] T ⊗[k] SymmetricAlgebra k (Module.Dual k V)) ''
      ((U : Set (SymmetricAlgebra k (Module.Dual k V)))^d)) = _
  rw [Set.image_pow,← Submodule.span_pow,Submodule.baseChange_eq_span]
  rfl

/-- Every receiving algebra map retains the base-changed degree. -/
theorem symmetricScalarMap_degree {U : Type u} [CommRing U] [Algebra k U]
    (f : T →ₐ[k] U) {d : ℕ}
    {x : T ⊗[k] SymmetricAlgebra k (Module.Dual k V)}
    (hx : x ∈ symmetricScalarDegree (k := k) (V := V) T d) :
    symmetricScalarMap (V := V) f x ∈ symmetricScalarDegree (k := k) (V := V) U d := by
  obtain ⟨y,rfl⟩ := Submodule.toBaseChange_surjective' T (symmetricDegree (k := k) (V := V) d) hx
  clear hx
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simpa using Submodule.add_mem _ hy hz
  | tmul a y =>
    simpa [symmetricScalarMap] using symmetricScalarDegree_tmul U y.property (f a)

variable {T} {n : ℕ} (b : Basis (Fin n) k V)

/-- Coordinates span the existing degree-one scalar extension, not a replacement piece. -/
theorem symmetricScalarDegree_one_eq_span :
    symmetricScalarDegree (k := k) (V := V) T 1 =
      Submodule.span T (Set.range (fun i => (1 : T) ⊗ₜ[k] dualSymmetricCoordinate b i)) := by
  have h : SymmetricAlgebra.ι k (Module.Dual k V) =
      b.dualBasis.constr k (dualSymmetricCoordinate b) := by
    apply b.dualBasis.ext
    intro i
    rw [Basis.constr_basis]
    rfl
  change (LinearMap.range (SymmetricAlgebra.ι k (Module.Dual k V))^1).baseChange T = _
  rw [pow_one,h,Basis.constr_range,Submodule.baseChange_span]
  congr 1
  exact Set.range_comp _ _ |>.symm

/-- The row formula keeps the entire degree-one piece for every matrix. -/
theorem symmetricMatrixPullback_degree_one_le (M : Matrix (Fin n) (Fin n) T) :
    Submodule.map (symmetricMatrixPullback b M).toLinearMap
      (symmetricScalarDegree (k := k) (V := V) T 1) ≤ symmetricScalarDegree (k := k) (V := V) T 1 := by
  rw [symmetricScalarDegree_one_eq_span b,Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  change symmetricMatrixPullback b M (1 ⊗ₜ[k] dualSymmetricCoordinate b i) ∈ _
  rw [symmetricMatrixPullback_coordinate]
  apply Submodule.sum_mem
  intro j _
  simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one,one_mul] using
    Submodule.smul_mem (Submodule.span T
      (Set.range (fun i => (1 : T) ⊗ₜ[k] dualSymmetricCoordinate b i))) (M i j)
      (Submodule.subset_span (Set.mem_range_self j))

/-- Every intrinsic scalar degree is preserved. No invertibility or field receiver is needed. -/
theorem symmetricMatrixPullback_degree_le (M : Matrix (Fin n) (Fin n) T) (d : ℕ) :
    Submodule.map (symmetricMatrixPullback b M).toLinearMap
      (symmetricScalarDegree (k := k) (V := V) T d) ≤ symmetricScalarDegree (k := k) (V := V) T d := by
  rw [symmetricScalarDegree_eq_power T d,Submodule.map_pow]
  exact pow_le_pow_left' (symmetricMatrixPullback_degree_one_le b M) d

/-- Membership in every degree is preserved and reflected by both matrix-unit maps. -/
theorem symmetricMatrixEquiv_degree_iff (M : (Matrix (Fin n) (Fin n) T)ˣ) (d : ℕ)
    (x : T ⊗[k] SymmetricAlgebra k (Module.Dual k V)) :
    symmetricMatrixEquiv b M x ∈ symmetricScalarDegree (k := k) (V := V) T d ↔
      x ∈ symmetricScalarDegree (k := k) (V := V) T d := by
  constructor
  · intro h
    have h' := symmetricMatrixPullback_degree_le b (↑M⁻¹ : Matrix (Fin n) (Fin n) T) d
      (Submodule.mem_map_of_mem h)
    exact (symmetricMatrixEquiv b M).symm_apply_apply x ▸ h'
  · intro h
    exact symmetricMatrixPullback_degree_le b (↑M : Matrix (Fin n) (Fin n) T) d
      (Submodule.mem_map_of_mem h)

/-- Exact whole image of every scalar degree under the invertible pullback. -/
theorem symmetricMatrixEquiv_degree_map (M : (Matrix (Fin n) (Fin n) T)ˣ) (d : ℕ) :
    Submodule.map (symmetricMatrixEquiv b M).toLinearMap
      (symmetricScalarDegree (k := k) (V := V) T d) = symmetricScalarDegree (k := k) (V := V) T d := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (symmetricMatrixEquiv_degree_iff b M d x).mpr hx
  · intro y hy
    refine ⟨(symmetricMatrixEquiv b M).symm y,?_,(symmetricMatrixEquiv b M).apply_symm_apply y⟩
    apply (symmetricMatrixEquiv_degree_iff b M d _).mp
    simpa using hy

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b)

/-- The same pullback preserves and reflects every scalar degree. -/
theorem symmetricSchemeEquiv_degree_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E)
    (d : ℕ) (x : NaiveOrthogonal.globalRing X ⊗[k] SymmetricAlgebra k (Module.Dual k V)) :
    symmetricSchemeEquiv b E r X p x ∈ symmetricScalarDegree (k := k) (V := V) (NaiveOrthogonal.globalRing X) d ↔
      x ∈ symmetricScalarDegree (k := k) (V := V) (NaiveOrthogonal.globalRing X) d :=
  symmetricMatrixEquiv_degree_iff b _ d x

/-- The inverse-pullback group action preserves and reflects every degree. -/
theorem symmetricSchemeAction_degree_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E)
    (d : ℕ) (x : NaiveOrthogonal.globalRing X ⊗[k] SymmetricAlgebra k (Module.Dual k V)) :
    symmetricSchemeAction b E r X p x ∈ symmetricScalarDegree (k := k) (V := V) (NaiveOrthogonal.globalRing X) d ↔
      x ∈ symmetricScalarDegree (k := k) (V := V) (NaiveOrthogonal.globalRing X) d :=
  symmetricSchemeEquiv_degree_iff b E r X p⁻¹ d x

end LocalDensityMass.RepresentationProjectiveCharts
