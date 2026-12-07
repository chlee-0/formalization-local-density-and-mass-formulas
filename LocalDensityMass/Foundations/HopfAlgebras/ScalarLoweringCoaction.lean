import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveBaseChange
import LocalDensityMass.Lattice.CoactionAdaptedBasis
import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoactionCoefficients
import Mathlib.RingTheory.Coalgebra.GroupLike

/-! Relative scalar coaction and its prefix coefficients.
No scalar-unipotence or adapted-basis certificate is inferred. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace LocalDensityMass.ScalarLoweringCoaction
universe u
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] (K : Type u) [Field K] [Algebra k K]

/-- Both scalar tensor factors, with their coefficient product. -/
def flatten : (K ⊗[k] V) ⊗[K] (K ⊗[k] R) ≃ₗ[K] K ⊗[k] (V ⊗[k] R) :=
  (AlgebraTensorModule.tensorTensorTensorComm k K k K K K V R).symm ≪≫ₗ
    AlgebraTensorModule.congr (TensorProduct.lid K K) (LinearEquiv.refl k (V ⊗[k] R))

@[simp] theorem flatten_tmul (a b : K) (v : V) (r : R) :
    flatten (R := R) (V := V) K ((a ⊗ₜ[k] v) ⊗ₜ[K] (b ⊗ₜ[k] r)) =
      (a*b) ⊗ₜ[k] (v ⊗ₜ[k] r) := by
  simp [flatten,smul_eq_mul]

theorem flatten_symm_tmul (a : K) (v : V) (r : R) :
    (flatten (R := R) (V := V) K).symm (a ⊗ₜ[k] (v ⊗ₜ[k] r)) =
      (a ⊗ₜ[k] v) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] r) := by
  apply (flatten (R := R) (V := V) K).injective
  simp

/-- Scalar extension of the entire linear coaction. -/
def coaction (δ : V →ₗ[k] V ⊗[k] R) :
    K ⊗[k] V →ₗ[K] (K ⊗[k] V) ⊗[K] (K ⊗[k] R) :=
  (flatten (R := R) (V := V) K).symm.toLinearMap.comp
    (AlgebraTensorModule.lTensor K K δ)

theorem coaction_tmul (δ : V →ₗ[k] V ⊗[k] R) (a : K) (v : V) :
    coaction K δ (a ⊗ₜ[k] v) = (flatten (R := R) (V := V) K).symm (a ⊗ₜ[k] δ v) := rfl

/-- Full coefficient contraction commutes with the scalar tensor comparison. -/
theorem coefficient_baseChange {n : ℕ} (b : Basis (Fin n) k V) (i : Fin n)
    (z : V ⊗[k] R) :
    FiniteCoactionCoefficients.coefficient (b.baseChange K) i
      ((flatten (R := R) (V := V) K).symm ((1 : K) ⊗ₜ[k] z)) =
      (1 : K) ⊗ₜ[k] FiniteCoactionCoefficients.coefficient b i z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  | tmul v r =>
    rw [flatten_symm_tmul]
    simpa [FiniteCoactionCoefficients.coefficient_tmul,Basis.baseChange_repr_tmul,
      Algebra.smul_def] using (TensorProduct.smul_tmul (b.repr v i) (1 : K) r)

/-- Every prefix equation gives the scalar on/below-diagonal identity. -/
theorem coefficient_entries (δ : V →ₗ[k] V ⊗[k] R) {n : ℕ} (b : Basis (Fin n) k V)
    (hb : ∀ j : Fin n, TensorProduct.map
      (Submodule.span k {x | ∃ i : Fin n, i.val < j.val ∧ b i = x}).mkQ LinearMap.id
      (CoactionInvariants.defect δ (b j)) = 0) (i j : Fin n) (hji : j ≤ i) :
    FiniteCoactionCoefficients.coefficient (b.baseChange K) i
      (coaction K δ ((b.baseChange K) j)) =
      (1 : Matrix (Fin n) (Fin n) (K ⊗[k] R)) i j := by
  classical
  rw [Basis.baseChange_apply,coaction_tmul,coefficient_baseChange]
  change (1 : K) ⊗ₜ[k] CoactionInvariants.coefficient (b.coord i) (δ (b j)) = _
  rw [CoactionInvariants.coefficient_entries δ b hb i j hji]
  by_cases h : i = j
  · subst j
    simp only [Matrix.one_apply,ite_true]
    rfl
  · simp [Matrix.one_apply,h]

end LocalDensityMass.ScalarLoweringCoaction

namespace LocalDensityMass.TriangularCoactionEigenvector
universe u
variable {K B V : Type u} [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V] {n : ℕ} (b : Basis (Fin n) K V)
  (δ : V →ₗ[K] V ⊗[K] B)

/-- An maximal nonzero coordinate tests the entire eigenvector equation. -/
theorem character_eq_one
    (hb : ∀ i j : Fin n, j ≤ i →
      FiniteCoactionCoefficients.coefficient b i (δ (b j)) =
        (1 : Matrix (Fin n) (Fin n) B) i j)
    (v : V) (hv : v ≠ 0) (a : B) (ha : δ v = v ⊗ₜ[K] a) : a = 1 := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i => b.repr v i ≠ 0)
  have hs : s.Nonempty := by
    by_contra hn
    apply hv
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    have hi : b.repr v i = 0 := by
      by_contra hi
      exact hn ⟨i,by simp [s,hi]⟩
    simpa using hi
  let i : Fin n := s.max' hs
  have hi : b.repr v i ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hlarge (j : Fin n) (hij : i < j) : b.repr v j = 0 := by
    by_contra hj
    have hji : j ≤ i := Finset.le_max' s j (by simp [s,hj])
    exact (not_le_of_gt hij) hji
  have hc := congrArg (FiniteCoactionCoefficients.coefficient b i) ha
  have hl : FiniteCoactionCoefficients.coefficient b i (δ v) = b.repr v i • (1 : B) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum,map_smul]
    rw [Finset.sum_eq_single i]
    · rw [hb i i le_rfl]
      simp
    · intro j hj hji
      by_cases hjle : j ≤ i
      · rw [hb i j hjle]
        simp [Matrix.one_apply,hji,Ne.symm hji]
      · rw [hlarge j (lt_of_not_ge hjle),zero_smul]
    · simp
  rw [hl,FiniteCoactionCoefficients.coefficient_tmul] at hc
  have hh := congrArg (fun x : B => (b.repr v i)⁻¹ • x) hc
  simpa only [smul_smul,inv_mul_cancel₀ hi,one_smul] using hh.symm

end LocalDensityMass.TriangularCoactionEigenvector

namespace LocalDensityMass.ScalarSubcomodule
universe u
variable {k R V : Type u} [Field k] [CommRing R] [Bialgebra k R]
  [AddCommGroup V] [Module k V] (K : Type u) [Field K] [Algebra k K]
  (I : V →ₗ[k] R)

/-- The same inclusion,extended over the scalar field. -/
def inclusion : K ⊗[k] V →ₗ[K] K ⊗[k] R := AlgebraTensorModule.lTensor K K I

theorem inclusion_apply (v : K ⊗[k] V) :
    inclusion K I v = TensorProduct.map LinearMap.id I v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v => rfl

/-- The whole relative tensor comparison is natural for the inclusion. -/
theorem flatten_inclusion (z : (K ⊗[k] V) ⊗[K] (K ⊗[k] R)) :
    PrimitiveBaseChange.flatten R K
      (TensorProduct.map (inclusion K I) LinearMap.id z) =
      AlgebraTensorModule.lTensor K K (TensorProduct.map I (LinearMap.id : R →ₗ[k] R))
        (ScalarLoweringCoaction.flatten (R := R) (V := V) K z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [map_add,TensorProduct.add_tmul,hx,hz]
    | tmul a v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add,TensorProduct.tmul_add,hy,hz]
      | tmul b r => simp [inclusion]

/-- Entire coaction triangle gives the entire scalar coproduct triangle. -/
theorem coaction_triangle (δ : V →ₗ[k] V ⊗[k] R)
    (hδ : ∀ v, TensorProduct.map I LinearMap.id (δ v) = Coalgebra.comul (R := k) (I v))
    (v : K ⊗[k] V) :
    TensorProduct.map (inclusion K I) LinearMap.id (ScalarLoweringCoaction.coaction K δ v) =
      Coalgebra.comul (R := K) (inclusion K I v) := by
  apply (PrimitiveBaseChange.flatten R K).injective
  rw [flatten_inclusion,PrimitiveBaseChange.flatten_comul]
  change AlgebraTensorModule.lTensor K K (TensorProduct.map I (LinearMap.id : R →ₗ[k] R))
    ((ScalarLoweringCoaction.flatten (R := R) (V := V) K)
      ((ScalarLoweringCoaction.flatten (R := R) (V := V) K).symm
        (AlgebraTensorModule.lTensor K K δ v))) =
    TensorProduct.map LinearMap.id (Coalgebra.comul (R := k)) (inclusion K I v)
  rw [LinearEquiv.apply_symm_apply]
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    simp only [AlgebraTensorModule.lTensor_tmul,TensorProduct.map_tmul,LinearMap.id_apply,
      inclusion]
    exact congrArg (fun z => a ⊗ₜ[k] z) (hδ v)

/-- Tensor injection reflects the full group-like eigenvector equation. -/
theorem groupLike_eigenvector (δ : V →ₗ[k] V ⊗[k] R)
    (hδ : ∀ v, TensorProduct.map I LinearMap.id (δ v) = Coalgebra.comul (R := k) (I v))
    (hI : Function.Injective I) (a : K ⊗[k] R) (ha : IsGroupLikeElem K a)
    (v : K ⊗[k] V) (hv : inclusion K I v = a) :
    ScalarLoweringCoaction.coaction K δ v = v ⊗ₜ[K] a := by
  have hj : Function.Injective (inclusion K I) := by
    intro x y h
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := K) I hI
    exact (inclusion_apply K I x).symm.trans (h.trans (inclusion_apply K I y))
  apply Module.Flat.rTensor_preserves_injective_linearMap (inclusion K I) hj
  change TensorProduct.map (inclusion K I) LinearMap.id (ScalarLoweringCoaction.coaction K δ v) =
    TensorProduct.map (inclusion K I) LinearMap.id (v ⊗ₜ[K] a)
  rw [coaction_triangle K I δ hδ,TensorProduct.map_tmul,LinearMap.id_apply,hv,
    ha.comul_eq_tmul_self]

/-- A nonzero group-like preimage and lowering basis force the character1. -/
theorem groupLike_eq_one (δ : V →ₗ[k] V ⊗[k] R)
    (hδ : ∀ v, TensorProduct.map I LinearMap.id (δ v) = Coalgebra.comul (R := k) (I v))
    (hI : Function.Injective I) {n : ℕ} (b : Basis (Fin n) k V)
    (hb : ∀ j : Fin n, TensorProduct.map
      (Submodule.span k {x | ∃ i : Fin n, i.val < j.val ∧ b i = x}).mkQ LinearMap.id
      (CoactionInvariants.defect δ (b j)) = 0)
    (a : K ⊗[k] R) (ha : IsGroupLikeElem K a)
    (v : K ⊗[k] V) (hv : inclusion K I v = a) : a = 1 := by
  have hv0 : v ≠ 0 := by
    intro hz
    exact ha.ne_zero (hv.symm.trans (hz ▸ map_zero (inclusion K I)))
  exact TriangularCoactionEigenvector.character_eq_one (b.baseChange K)
    (ScalarLoweringCoaction.coaction K δ)
    (ScalarLoweringCoaction.coefficient_entries K δ b hb) v hv0 a
    (groupLike_eigenvector K I δ hδ hI a ha v hv)

end LocalDensityMass.ScalarSubcomodule
