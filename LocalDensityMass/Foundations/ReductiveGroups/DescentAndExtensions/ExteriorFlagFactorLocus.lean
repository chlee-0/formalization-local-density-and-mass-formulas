import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.ExteriorDecomposableLocus
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear

/-! # Exterior factor equations on a projective tensor space

Linear slices pull the exterior contraction equations to the tensor space.
On a pure tensor with nonzero second factor, the equations detect
decomposability of its first factor.
-/

noncomputable section

open Module
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagFactorLocus

section Slices

variable {k E W A : Type*} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup W] [Module k W] [AddCommGroup A] [Module k A]

/-- Evaluate the second factor against a linear functional. -/
def sliceRight (ψ : Dual k W) : E ⊗[k] W →ₗ[k] E :=
  (TensorProduct.rid k E).toLinearMap.comp (TensorProduct.map LinearMap.id ψ)

theorem sliceRight_tmul (ψ : Dual k W) (x : E) (y : W) :
    sliceRight ψ (x ⊗ₜ[k] y) = ψ y • x := by
  simp only [sliceRight, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul]

private theorem exists_dual_apply_eq_one (y : W) (hy : y ≠ 0) :
    ∃ ψ : Dual k W, ψ y = 1 := by
  have hex : ∃ ψ : Dual k W, ψ y ≠ 0 := by
    by_contra! h
    apply hy
    apply (Basis.ofVectorSpace k W).eval_injective
    ext ψ
    simpa only [Dual.eval_apply, map_zero, LinearMap.zero_apply] using h ψ
  obtain ⟨ψ, hψ⟩ := hex
  exact ⟨(ψ y)⁻¹ • ψ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hψ]⟩

private theorem forall_sliceRight_tmul_mem_iff (S : Set E)
    (hsmul : ∀ (a : k) {x : E}, x ∈ S → a • x ∈ S)
    (x : E) (y : W) (hy : y ≠ 0) :
    (∀ ψ : Dual k W, sliceRight ψ (x ⊗ₜ[k] y) ∈ S) ↔ x ∈ S := by
  simp only [sliceRight_tmul]
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := exists_dual_apply_eq_one (k := k) y hy
    simpa only [hψ, one_smul] using h ψ
  · exact fun h ψ ↦ hsmul (ψ y) h

private theorem smul_mem_alternating_range {r : ℕ}
    (f : A [⋀^Fin (r + 1)]→ₗ[k] E) (a : k) {x : E}
    (hx : x ∈ Set.range f) : a • x ∈ Set.range f := by
  obtain ⟨v, rfl⟩ := hx
  refine ⟨Function.update v 0 (a • v 0), ?_⟩
  simpa only [Function.update_eq_self] using f.map_update_smul v 0 a (v 0)

theorem eval_map_dual (f : A →ₗ[k] E) (x : A) (q : SymmetricAlgebra k (Dual k E)) :
    SymmetricAlgebra.lift (Dual.eval k A x) (SymmetricAlgebra.map k f.dualMap q) =
      SymmetricAlgebra.lift (Dual.eval k E (f x)) q := by
  have h : (SymmetricAlgebra.lift (Dual.eval k A x)).comp
      (SymmetricAlgebra.map k f.dualMap) = SymmetricAlgebra.lift (Dual.eval k E (f x)) := by
    apply SymmetricAlgebra.algHom_ext
    ext ψ
    simp [SymmetricAlgebra.map, LinearMap.dualMap, Dual.transpose]
  exact DFunLike.congr_fun h q

end Slices

open AlgebraicGeometry WithConv TauCeti.Comodule
open ExteriorDecomposableLocus

universe u

variable {k V W : Type u} {I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup W] [Module k W] [Fintype I] {r : ℕ}
  (b : Basis I k (⋀[k]^(r + 1) V))

/-- Pull an exterior contraction equation back along a linear slice. -/
def sliceContractionEquation (ψ : Dual k W) (η : ⋀[k]^r (Dual k V))
    (ℓ : Dual k (ExteriorAlgebra k V)) :
    SymmetricAlgebra k (Dual k ((⋀[k]^(r + 1) V) ⊗[k] W)) :=
  SymmetricAlgebra.map k (sliceRight (E := ⋀[k]^(r + 1) V) ψ).dualMap
    (contractionEquation b η ℓ)

theorem sliceContractionEquation_homogeneous (ψ : Dual k W) (η : ⋀[k]^r (Dual k V))
    (ℓ : Dual k (ExteriorAlgebra k V)) :
    sliceContractionEquation b ψ η ℓ ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k
        (Dual k ((⋀[k]^(r + 1) V) ⊗[k] W)) 2 :=
  TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule _
    (contractionEquation_homogeneous b η ℓ)

theorem decomposable_iff_eval_sliceContractionEquations
    (x : ⋀[k]^(r + 1) V) (y : W) (hy : y ≠ 0) :
    x ∈ Set.range (exteriorPower.ιMulti k (r + 1)) ↔
      ∀ (ψ : Dual k W) (η : ⋀[k]^r (Dual k V)) (ℓ : Dual k (ExteriorAlgebra k V)),
        SymmetricAlgebra.lift (Dual.eval k _ (x ⊗ₜ[k] y))
          (sliceContractionEquation b ψ η ℓ) = 0 := by
  let f : V [⋀^Fin (r + 1)]→ₗ[k] (⋀[k]^(r + 1) V) := exteriorPower.ιMulti k (r + 1)
  rw [← forall_sliceRight_tmul_mem_iff (Set.range f)
    (fun a {z} hz ↦ smul_mem_alternating_range f a (x := z) hz) x y hy]
  refine forall_congr' fun ψ ↦
    (decomposable_iff_eval_contractionEquations b (sliceRight ψ (x ⊗ₜ[k] y))).trans ?_
  refine forall_congr' fun η ↦ forall_congr' fun ℓ ↦ ?_
  have heval := eval_map_dual (sliceRight ψ) (x ⊗ₜ[k] y) (contractionEquation b η ℓ)
  exact Iff.of_eq (congrArg (fun a : k ↦ a = 0) heval.symm)

/-- The slice equations define a closed locus in the projective tensor space. -/
def sliceContractionLocus :
    Set (ProjectiveSpectrum
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k ((⋀[k]^(r + 1) V) ⊗[k] W)))) :=
  ProjectiveSpectrum.zeroLocus _
    {p | ∃ (ψ : Dual k W) (η : ⋀[k]^r (Dual k V)) (ℓ : Dual k (ExteriorAlgebra k V)),
      sliceContractionEquation b ψ η ℓ = p}

theorem isClosed_sliceContractionLocus : IsClosed (sliceContractionLocus (W := W) b) :=
  ProjectiveSpectrum.isClosed_zeroLocus _ _

private theorem subset_equations_iff {C T J L N : Type*}
    (q : J → L → N → C) {P : Set C} (evaluate : T → C → k) {t v : T} (htv : t = v)
    (hPoint : ∀ j l n, q j l n ∈ P ↔ evaluate t (q j l n) = 0) :
    {p | ∃ j l n, q j l n = p} ⊆ P ↔ ∀ j l n, evaluate v (q j l n) = 0 := by
  subst v
  constructor
  · intro h j l n
    exact (hPoint j l n).mp (h ⟨j, l, n, rfl⟩)
  · rintro h _ ⟨j, l, n, rfl⟩
    exact (hPoint j l n).mpr (h j l n)

set_option maxHeartbeats 600000 in
/-- At the rational orbit image of a pure translate, the slice locus
detects decomposability of its first factor. -/
theorem projectiveOrbitMap_kernelPoint_mem_sliceContractionLocus_iff
    {H : Type u} [CommRing H] [HopfAlgebra k H]
    [TauCeti.Comodule k H ((⋀[k]^(r + 1) V) ⊗[k] W)]
    [Module.Finite k ((⋀[k]^(r + 1) V) ⊗[k] W)]
    (m : (⋀[k]^(r + 1) V) ⊗[k] W) (hm : Module.IsUnimodular k m)
    (g : WithConv (H →ₐ[k] k)) (x : ⋀[k]^(r + 1) V) (y : W)
    (hxy : basePointsRepresentation ((⋀[k]^(r + 1) V) ⊗[k] W) g m = x ⊗ₜ[k] y)
    (hy : y ≠ 0) :
    projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) ∈
      sliceContractionLocus (W := W) b ↔ x ∈ Set.range (exteriorPower.ιMulti k (r + 1)) := by
  let T := (⋀[k]^(r + 1) V) ⊗[k] W
  let z : ProjectiveSpectrum (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k T)) :=
    projectiveOrbitMap (H := H) (M := T) m hm (AlgHom.kernelPoint g.ofConv)
  let q (ψ : Dual k W) (η : ⋀[k]^r (Dual k V)) (ℓ : Dual k (ExteriorAlgebra k V)) :
      SymmetricAlgebra k (Dual k T) := sliceContractionEquation b ψ η ℓ
  let evaluate (t : T) : SymmetricAlgebra k (Dual k T) → k :=
    SymmetricAlgebra.lift (Dual.eval k T t)
  have hPoint (ψ : Dual k W) (η : ⋀[k]^r (Dual k V)) (ℓ : Dual k (ExteriorAlgebra k V)) :
      q ψ η ℓ ∈ z.asHomogeneousIdeal ↔ evaluate (basePointsRepresentation T g m) (q ψ η ℓ) = 0 :=
    mem_projectiveOrbitMap_kernelPoint_iff (k := k) (H := H) (M := T) m hm g
      (s := q ψ η ℓ) (n := 2) (sliceContractionEquation_homogeneous b ψ η ℓ)
  change {p | ∃ ψ η ℓ, q ψ η ℓ = p} ⊆ (↑z.asHomogeneousIdeal : Set _) ↔ _
  exact (subset_equations_iff q evaluate hxy hPoint).trans
    (decomposable_iff_eval_sliceContractionEquations b x y hy).symm

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagFactorLocus
