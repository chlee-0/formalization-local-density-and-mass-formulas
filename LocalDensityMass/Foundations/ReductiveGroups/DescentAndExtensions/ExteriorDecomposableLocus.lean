import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.ExteriorFlagDecomposability
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points

/-! # The projective locus of decomposable exterior vectors

Scalar evaluations of the contraction wedge define homogeneous quadratics.
Their projective zero locus detects decomposability of the translated
vector at a rational orbit point.
-/

noncomputable section

open AlgebraicGeometry Module WithConv

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorDecomposableLocus

open exteriorPower (contract)
open ExteriorFlagDecomposability

section Polynomial

variable {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W] [Fintype ι]
  (b : Basis ι k W)

/-- A scalar bilinear form evaluated on the diagonal gives a quadratic. -/
noncomputable def bilinearQuadratic (B : W →ₗ[k] W →ₗ[k] k) :
    SymmetricAlgebra k (Dual k W) :=
  ∑ i, ∑ j, B (b i) (b j) •
    (SymmetricAlgebra.ι k (Dual k W) (b.coord i) * SymmetricAlgebra.ι k (Dual k W) (b.coord j))

theorem eval_bilinearQuadratic (B : W →ₗ[k] W →ₗ[k] k) (x : W) :
    SymmetricAlgebra.lift (Dual.eval k W x) (bilinearQuadratic b B) = B x x := by
  calc
    _ = ∑ i, ∑ j, B (b i) (b j) • (b.repr x i * b.repr x j) := by
      simp only [bilinearQuadratic, map_sum, map_smul, map_mul, SymmetricAlgebra.lift_ι_apply,
        Dual.eval_apply, Basis.coord_apply]
    _ = B (∑ i, b.repr x i • b i) (∑ j, b.repr x j • b j) := by
      rw [LinearMap.map_sum₂]
      simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = B x x := by simp only [b.sum_repr]

private theorem bilinearQuadratic_graded
    {𝒜 : ℕ → Submodule k (SymmetricAlgebra k (Dual k W))} [SetLike.GradedMonoid 𝒜]
    (hι : ∀ φ, SymmetricAlgebra.ι k (Dual k W) φ ∈ 𝒜 1)
    (B : W →ₗ[k] W →ₗ[k] k) : bilinearQuadratic b B ∈ 𝒜 2 := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded (hι (b.coord i)) (hι (b.coord j)))

end Polynomial

section Separation

variable {k E : Type*} [Field k] [Ring E] [Algebra k E]

private theorem eq_zero_of_forall_dual_eq_zero (x : E) (h : ∀ ℓ : Dual k E, ℓ x = 0) :
    x = 0 := by
  apply (Basis.ofVectorSpace k E).eval_injective
  ext ℓ
  simpa only [Dual.eval_apply, map_zero, LinearMap.zero_apply] using h ℓ

end Separation

universe u

variable {k V : Type u} {ι : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype ι] {r : ℕ}
  (b : Basis ι k (⋀[k]^(r + 1) V))

/-- Evaluate the contraction wedge against a scalar linear functional. -/
def contractionEquation (η : ⋀[k]^r (Dual k V)) (ℓ : Dual k (ExteriorAlgebra k V)) :
    SymmetricAlgebra k (Dual k (⋀[k]^(r + 1) V)) :=
  bilinearQuadratic b
    (((LinearMap.mul k (ExteriorAlgebra k V)).compl₁₂
      ((ExteriorAlgebra.ι k).comp (contract k V r η))
      (⋀[k]^(r + 1) V).subtype).compr₂ ℓ)

/-- The contraction equation is homogeneous of degree two in the grading. -/
theorem contractionEquation_homogeneous (η : ⋀[k]^r (Dual k V))
    (ℓ : Dual k (ExteriorAlgebra k V)) :
    contractionEquation b η ℓ ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k (⋀[k]^(r + 1) V)) 2 := by
  exact bilinearQuadratic_graded b
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Dual k (⋀[k]^(r + 1) V))) _

/-- Polynomial evaluation computes the contraction wedge on the given vector. -/
theorem eval_contractionEquation (η : ⋀[k]^r (Dual k V))
    (ℓ : Dual k (ExteriorAlgebra k V)) (θ : ⋀[k]^(r + 1) V) :
    SymmetricAlgebra.lift (Dual.eval k (⋀[k]^(r + 1) V) θ) (contractionEquation b η ℓ) =
      ℓ (ExteriorAlgebra.ι k (contract k V r η θ) * (θ : ExteriorAlgebra k V)) := by
  unfold contractionEquation
  exact eval_bilinearQuadratic b _ θ

/-- Vanishing of all scalar contraction equations detects positive-degree decomposability. -/
theorem decomposable_iff_eval_contractionEquations (θ : ⋀[k]^(r + 1) V) :
    θ ∈ Set.range (exteriorPower.ιMulti k (r + 1)) ↔
      ∀ (η : ⋀[k]^r (Dual k V)) (ℓ : Dual k (ExteriorAlgebra k V)),
        SymmetricAlgebra.lift (Dual.eval k (⋀[k]^(r + 1) V) θ) (contractionEquation b η ℓ) = 0 := by
  rw [mem_range_ιMulti_iff_forall_contract_mul_eq_zero]
  constructor
  · intro h η ℓ
    rw [eval_contractionEquation, h η, map_zero]
  · intro h η
    apply eq_zero_of_forall_dual_eq_zero (k := k)
    intro ℓ
    simpa only [eval_contractionEquation] using h η ℓ

/-- The zero locus of the scalar contraction equations in the projective spectrum. -/
def contractionLocus :
    Set (ProjectiveSpectrum
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k (⋀[k]^(r + 1) V)))) :=
  ProjectiveSpectrum.zeroLocus _
    {p | ∃ (η : ⋀[k]^r (Dual k V)) (ℓ : Dual k (ExteriorAlgebra k V)),
      contractionEquation b η ℓ = p}

/-- The projective zero locus of the contraction equations is closed. -/
theorem isClosed_contractionLocus : IsClosed (contractionLocus b) :=
  ProjectiveSpectrum.isClosed_zeroLocus _ _

open TauCeti.Comodule

/-- A rational orbit image lies in the closed locus exactly when its translated
exterior vector is decomposable. -/
theorem projectiveOrbitMap_kernelPoint_mem_contractionLocus_iff
    {H : Type u} [CommRing H] [HopfAlgebra k H]
    [TauCeti.Comodule k H (⋀[k]^(r + 1) V)]
    (m : ⋀[k]^(r + 1) V) (hm : Module.IsUnimodular k m) (g : WithConv (H →ₐ[k] k)) :
    projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) ∈ contractionLocus b ↔
      basePointsRepresentation (⋀[k]^(r + 1) V) g m ∈ Set.range (exteriorPower.ιMulti k (r + 1)) := by
  rw [decomposable_iff_eval_contractionEquations b]
  constructor
  · intro h η ℓ
    exact (mem_projectiveOrbitMap_kernelPoint_iff m hm g
      (contractionEquation_homogeneous b η ℓ)).mp (h ⟨η, ℓ, rfl⟩)
  · rintro h _ ⟨η, ℓ, rfl⟩
    exact (mem_projectiveOrbitMap_kernelPoint_iff m hm g
      (contractionEquation_homogeneous b η ℓ)).mpr (h η ℓ)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorDecomposableLocus
