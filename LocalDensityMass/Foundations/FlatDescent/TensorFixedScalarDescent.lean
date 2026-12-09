import LocalDensityMass.Foundations.FlatDescent.FiniteSemilinearDescent

/-! Entire scalar-fixed tensor coordinates recover the algebra over
a perfect field. Arbitrary vector-space dimension and zero algebras retained. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.TensorFixedScalar
universe u
variable {k K S : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing S] [Algebra k S]

/-- Scalar tensor automorphism: σ on K and identity on S. -/
def scalarEquiv (σ : K ≃ₐ[k] K) : K ⊗[k] S ≃ₐ[k] K ⊗[k] S :=
  Algebra.TensorProduct.congr σ (AlgEquiv.refl : S ≃ₐ[k] S)

/-- Entire pure tensor coefficient law. -/
theorem scalarEquiv_tmul (σ : K ≃ₐ[k] K) (a : K) (s : S) :
    scalarEquiv σ (a ⊗ₜ[k] s) = σ a ⊗ₜ[k] s := rfl

/-- The scalar-extension basis sees the exact coefficient action. -/
theorem scalarEquiv_repr {ι : Type u} (b : Module.Basis ι k S)
    (σ : K ≃ₐ[k] K) (z : K ⊗[k] S) (i : ι) :
    (b.baseChange K).repr (scalarEquiv σ z) i = σ ((b.baseChange K).repr z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | tmul a s =>
    rw [scalarEquiv_tmul, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul]
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, σ.commutes]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- Algebra inclusion is injective from ordinary field scalars. -/
theorem includeRight_injective :
    Function.Injective (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := S)) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective

/-- Every coordinate is fixed by all scalar tensor maps. -/
theorem includeRight_fixed (s : S) (σ : K ≃ₐ[k] K) :
    scalarEquiv σ (Algebra.TensorProduct.includeRight (R := k) (A := K) s) =
      Algebra.TensorProduct.includeRight s := by
  change scalarEquiv σ (1 ⊗ₜ[k] s) = 1 ⊗ₜ[k] s
  rw [scalarEquiv_tmul, map_one]

/-- Entire fixed tensor has an coordinate preimage, recovered
from finite support of its scalar-extension basis coefficients. -/
theorem fixed_tensor_exists [PerfectField k] [IsAlgClosed K] [Algebra.IsAlgebraic k K]
    (z : K ⊗[k] S) (hz : ∀ σ : K ≃ₐ[k] K, scalarEquiv σ z = z) :
    ∃ s : S, Algebra.TensorProduct.includeRight (R := k) (A := K) s = z := by
  classical
  let b := Module.Free.chooseBasis k S
  let c := (b.baseChange K).repr z
  have hfix (i) (σ : K ≃ₐ[k] K) : σ (c i) = c i := by
    rw [← scalarEquiv_repr b σ z i, hz σ]
  choose d hd using fun i => SemilinearFunctions.fixed_scalar_range (c i) (hfix i)
  refine ⟨∑ i ∈ c.support, d i • b i, ?_⟩
  rw [map_sum]
  have hterm (i) :
      Algebra.TensorProduct.includeRight (R := k) (A := K) (d i • b i) =
        c i • (b.baseChange K) i := by
    rw [map_smul, Module.Basis.baseChange_apply]
    change d i • (1 ⊗ₜ[k] b i) = c i • (1 ⊗ₜ[k] b i)
    rw [← IsScalarTower.algebraMap_smul K (d i) (1 ⊗ₜ[k] b i), hd i]
  simp only [hterm]
  exact (b.baseChange K).linearCombination_repr z

/-- Constructed fixed subalgebra of the same scalar tensor ring. -/
def fixedAlgebra : Subalgebra k (K ⊗[k] S) := equivFixedSubalgebra (scalarEquiv (k := k) (S := S))

/-- To-fixed-algebra map with all values retained. -/
def includeFixed : S →ₐ[k] fixedAlgebra (k := k) (K := K) (S := S) where
  toFun s := ⟨Algebra.TensorProduct.includeRight s, includeRight_fixed s⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' := fun s t => Subtype.ext (map_add _ s t)
  map_mul' := fun s t => Subtype.ext (map_mul _ s t)
  commutes' := fun a => Subtype.ext (AlgHom.commutes _ a)

/-- Whole fixed-algebra equivalence, with no fixed-coordinate certificate. -/
def fixedAlgebraEquiv [PerfectField k] [IsAlgClosed K] [Algebra.IsAlgebraic k K] :
    S ≃ₐ[k] fixedAlgebra (k := k) (K := K) (S := S) :=
  AlgEquiv.ofBijective includeFixed ⟨fun s t h => includeRight_injective
    (congrArg Subtype.val h), fun z => by
      obtain ⟨s, hs⟩ := fixed_tensor_exists z.val z.property
      exact ⟨s, Subtype.ext hs⟩⟩

/-- Genuine semisimple-ring lifting constructs projectivity and hence flatness;
no flatness certificate on the module is required. -/
theorem semisimple_flat {R M : Type u} [CommRing R] [IsSemisimpleRing R]
    [AddCommGroup M] [Module R M] : Module.Flat R M := by
  letI : Module.Projective R M := Module.Projective.of_lifting_property''
    (fun f hf => IsSemisimpleModule.lifting_property f hf LinearMap.id)
  exact Module.Flat.of_projective

end LocalDensityMass.TensorFixedScalar
