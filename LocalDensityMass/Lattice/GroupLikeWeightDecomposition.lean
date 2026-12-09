import LocalDensityMass.Foundations.FlatDescent.TensorFunctionalSlice
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Milne 12.12(a)→(b): coefficient slices of a coaction over a
coalgebra with a group-like basis produce the weight decomposition and an
homogeneous basis. No eigenbasis, weight projections or finite-dimensional
representation is supplied. Group algebras include torsion characters. -/
noncomputable section
open Module
open scoped TensorProduct BigOperators
universe u
namespace LocalDensityMass.GroupLikeWeights
open FiniteCoordinateSubcomodule
variable {k C V I : Type u} [Field k] [AddCommGroup C] [Module k C]
  [AddCommGroup V] [Module k V]
  (b : Basis I k C) (Δ : C →ₗ[k] C ⊗[k] C) (ε : C →ₗ[k] k)
  (hΔ : ∀ i, Δ (b i) = b i ⊗ₜ[k] b i) (hε : ∀ i, ε (b i) = 1)
  (δ : V →ₗ[k] V ⊗[k] C)
  (hco : ∀ v, TensorProduct.map δ LinearMap.id (δ v) =
    (TensorProduct.assoc k V C C).symm (TensorProduct.map LinearMap.id Δ (δ v)))
  (hcu : ∀ v, slice ε (δ v) = v)

/-- Coefficient projection in the given coordinate basis. -/
def weightProjection (i : I) : Module.End k V := (slice (b.coord i)).comp δ

include hΔ in
/-- Last-leg contraction of the diagonal coproduct retains its entire weight. -/
theorem slice_delta (i : I) (c : C) : slice (b.coord i) (Δ c) = b.repr c i • b i := by
  classical
  have h : (slice (b.coord i)).comp Δ = (LinearMap.toSpanSingleton k C (b i)).comp (b.coord i) := by
    apply b.ext
    intro j
    by_cases hj : j = i <;> simp [hΔ, Basis.coord_apply, Finsupp.single_apply, hj, eq_comm]
  exact LinearMap.congr_fun h c

include hΔ hco in
/-- Coassociativity forces every coefficient vector to be homogeneous. -/
theorem weightProjection_coaction (i : I) (v : V) :
    δ (weightProjection b δ i v) = weightProjection b δ i v ⊗ₜ[k] b i := by
  have hleft (z : V ⊗[k] C) :
      slice (b.coord i) (TensorProduct.map δ LinearMap.id z) = δ (slice (b.coord i) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp
  have hright (z : V ⊗[k] C) :
      slice (b.coord i) ((TensorProduct.assoc k V C C).symm
        (TensorProduct.map LinearMap.id Δ z)) = slice (b.coord i) z ⊗ₜ[k] b i := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy,TensorProduct.add_tmul]
    | tmul x y =>
      have hs (w : C ⊗[k] C) :
          slice (b.coord i) ((TensorProduct.assoc k V C C).symm (x ⊗ₜ[k] w)) =
            x ⊗ₜ[k] slice (b.coord i) w := by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
        | tmul y z => simp [TensorProduct.tmul_smul]
      simp only [TensorProduct.map_tmul,LinearMap.id_apply,hs,slice_delta b Δ hΔ,
        slice_tmul,Basis.coord_apply,TensorProduct.tmul_smul,TensorProduct.smul_tmul']
  exact (hleft (δ v)).symm.trans ((congrArg (slice (b.coord i)) (hco v)).trans (hright (δ v)))

/-- The true coefficients are finitely supported, even for an infinite character set. -/
def weightCoefficients (v : V) : I →₀ V :=
  by
    classical
    exact TensorProduct.equivFinsuppOfBasisRight (M := V) b (δ v)

@[simp] theorem weightCoefficients_apply (v : V) (i : I) :
    weightCoefficients b δ v i = weightProjection b δ i v := by
  classical
  have h (z : V ⊗[k] C) :
      TensorProduct.equivFinsuppOfBasisRight (M := V) b z i = slice (b.coord i) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
    | tmul x y => simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  exact h (δ v)

include hε hcu in
/-- The counit reconstructs each vector as its finite sum of weights. -/
theorem sum_weightCoefficients (v : V) : (weightCoefficients b δ v).sum (fun _ w => w) = v := by
  classical
  have he : (weightCoefficients b δ v).sum (fun i w => w ⊗ₜ[k] b i) = δ v :=
    (TensorProduct.equivFinsuppOfBasisRight_symm_apply b _).symm.trans
      ((TensorProduct.equivFinsuppOfBasisRight (M := V) b).symm_apply_apply (δ v))
  have h := congrArg (slice ε) he
  simpa [Finsupp.sum,slice_tmul,hε,hcu] using h

include hΔ hε hco hcu in
/-- Homogeneous coefficient vectors span the whole representation space. -/
theorem homogeneous_span : Submodule.span k {v : V | ∃ i, δ v = v ⊗ₜ[k] b i} = ⊤ := by
  classical
  apply top_unique
  intro v _
  rw [← sum_weightCoefficients b ε hε δ hcu v]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.subset_span
  refine ⟨i,?_⟩
  rw [weightCoefficients_apply]
  exact weightProjection_coaction b Δ hΔ δ hco i v

include hΔ hε hco hcu in
/-- Choose a homogeneous basis from the derived spanning set.
The empty space and infinite-dimensional representations are included. -/
theorem exists_homogeneous_basis :
    ∃ J : Type u, ∃ c : Basis J k V, ∃ w : J → I,
      ∀ j, δ (c j) = c j ⊗ₜ[k] b (w j) := by
  classical
  let S : Set V := {v | ∃ i, δ v = v ⊗ₜ[k] b i}
  have hs : ⊤ ≤ Submodule.span k S := by rw [homogeneous_span b Δ ε hΔ hε δ hco hcu]
  let c := Basis.ofSpan hs
  have hc : ∀ j, ∃ i, δ (c j) = c j ⊗ₜ[k] b i := by
    intro j
    exact Basis.extendLe_subset (linearIndepOn_empty k id) (Set.empty_subset S) hs ⟨j,rfl⟩
  exact ⟨_,c,fun j => Classical.choose (hc j),fun j => Classical.choose_spec (hc j)⟩
end LocalDensityMass.GroupLikeWeights
