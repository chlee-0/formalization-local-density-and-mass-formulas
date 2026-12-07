import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingConilpotence
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingHopf

/-! Whole kernel detection through the right coinvariants. Restricting
the right factor of the coproduct preserves the kernel of a coalgebra map.
The existing word filtration then supplies a whole coinvariant in that kernel.
No quotient faithful flatness or finite type premise is used. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FrobeniusEnvelopingInvariantKernel
open FrobeniusEnvelopingAlgebra FrobeniusEnvelopingConilpotence
  FiniteCoordinateSubcomodule
universe u
variable {k M R I : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  [CommRing R] [Algebra k R] (F : M →+ M)
  (f : Coordinate k M F →ₐ[k] R)

/-- The restricted right coproduct, before passing to any quotient scheme. -/
def coaction : Coordinate k M F →ₗ[k] Coordinate k M F ⊗[k] R :=
  (TensorProduct.map LinearMap.id f.toLinearMap).comp
    (FrobeniusEnvelopingGroup.delta k M F).toLinearMap

theorem slice_coaction (φ : R →ₗ[k] k) (x : Coordinate k M F) :
    slice φ (coaction F f x) =
      FrobeniusEnvelopingConilpotence.slice F (φ.comp f.toLinearMap) x := by
  have h (z : Coordinate k M F ⊗[k] Coordinate k M F) :
      slice φ (TensorProduct.map LinearMap.id f.toLinearMap z) =
        slice (φ.comp f.toLinearMap) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp
  exact h _

/-- The entire coproduct triangle preserves the whole evaluation kernel under
every right functional slice, including functionals that are not algebra maps. -/
theorem slice_kernel (δ : R →ₐ[k] R ⊗[k] R)
    (hδ : δ.comp f = (Algebra.TensorProduct.map f f).comp
      (FrobeniusEnvelopingGroup.delta k M F))
    (φ : R →ₗ[k] k) {x : Coordinate k M F} (hx : f x = 0) :
    f (slice φ (coaction F f x)) = 0 := by
  have h (z : Coordinate k M F ⊗[k] Coordinate k M F) :
      f (slice φ (TensorProduct.map LinearMap.id f.toLinearMap z)) =
        slice φ (Algebra.TensorProduct.map f f z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp
  change f (slice φ (TensorProduct.map LinearMap.id f.toLinearMap
    (FrobeniusEnvelopingGroup.delta k M F x))) = 0
  have hd := AlgHom.congr_fun hδ x
  change δ (f x) = (Algebra.TensorProduct.map f f)
    (FrobeniusEnvelopingGroup.delta k M F x) at hd
  rw [h,← hd]
  simp [hx]

/-- All right linear functionals detect the whole tensor. -/
theorem tensor_zero {V : Type u} [AddCommGroup V] [Module k V]
    (z : V ⊗[k] R) (hz : ∀ φ : R →ₗ[k] k, slice φ z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis k R
  apply (TensorProduct.equivFinsuppOfBasisRight (M := V) b).injective
  apply Finsupp.ext
  intro i
  have h := hz (b.coord i)
  change (TensorProduct.rid k V) (TensorProduct.map LinearMap.id (b.coord i) z) = 0 at h
  simpa only [TensorProduct.equivFinsuppOfBasisRight_apply,LinearMap.lTensor,
    map_zero,Finsupp.zero_apply] using h

theorem coaction_counit (ε : R →ₐ[k] k)
    (hε : ε.comp f = FrobeniusEnvelopingGroup.epsilon k M F)
    (x : Coordinate k M F) : slice ε.toLinearMap (coaction F f x) = x := by
  rw [slice_coaction]
  have he : ε.toLinearMap.comp f.toLinearMap =
      (FrobeniusEnvelopingGroup.epsilon k M F).toLinearMap :=
    congrArg AlgHom.toLinearMap hε
  rw [he]
  have h : TensorProduct.map LinearMap.id
      (FrobeniusEnvelopingGroup.epsilon k M F).toLinearMap
      (FrobeniusEnvelopingGroup.delta k M F x) = x ⊗ₜ[k] (1 : k) :=
    AlgHom.congr_fun (FrobeniusEnvelopingHopf.delta_right_counit k M F) x
  change (TensorProduct.rid k (Coordinate k M F))
    (TensorProduct.map LinearMap.id (FrobeniusEnvelopingGroup.epsilon k M F).toLinearMap
      (FrobeniusEnvelopingGroup.delta k M F x)) = x
  rw [h,TensorProduct.rid_tmul,one_smul]

/-- Common zero augmentation slices give the entire right invariant equation. -/
theorem coinvariant_of_slices_zero (ε : R →ₐ[k] k)
    (hε : ε.comp f = FrobeniusEnvelopingGroup.epsilon k M F)
    (x : Coordinate k M F)
    (hx : ∀ φ : R →ₗ[k] k, φ 1 = 0 → slice φ (coaction F f x) = 0) :
    coaction F f x = x ⊗ₜ[k] (1 : R) := by
  apply sub_eq_zero.mp
  apply tensor_zero
  intro φ
  let ψ : R →ₗ[k] k := φ - φ 1 • ε.toLinearMap
  have hψ : ψ 1 = 0 := by simp [ψ]
  have he (z : Coordinate k M F ⊗[k] R) :
      slice ψ z = slice φ z - φ 1 • slice ε.toLinearMap z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy,smul_add]; abel
    | tmul x y => simp [ψ,sub_smul,smul_smul]
  have hh := hx ψ hψ
  rw [he,coaction_counit F f ε hε] at hh
  simpa only [map_sub,slice_tmul] using hh

variable (δ : R →ₐ[k] R ⊗[k] R) (ε : R →ₐ[k] k)
  (hδ : δ.comp f = (Algebra.TensorProduct.map f f).comp
    (FrobeniusEnvelopingGroup.delta k M F))
  (hε : ε.comp f = FrobeniusEnvelopingGroup.epsilon k M F)
  (b : Module.Basis I k M)

include hδ hε in
/-- Descending through the word filtration produces a nonzero
whole right invariant in any nonzero kernel. No invariant is supplied. -/
theorem exists_coinvariant_of_bound (n : ℕ) (x : Coordinate k M F)
    (hx : x ∈ bounded F b n) (hn : x ≠ 0) (hf : f x = 0) :
    ∃ y : Coordinate k M F, y ≠ 0 ∧ f y = 0 ∧ coaction F f y = y ⊗ₜ[k] (1 : R) := by
  classical
  induction n generalizing x with
  | zero =>
    refine ⟨x,hn,hf,coinvariant_of_slices_zero F f ε hε x ?_⟩
    intro φ hφ
    rw [slice_coaction]
    exact slice_zero F b (φ.comp f.toLinearMap) (by simpa using hφ) hx
  | succ n ih =>
    by_cases ha : ∀ φ : R →ₗ[k] k, φ 1 = 0 → slice φ (coaction F f x) = 0
    · exact ⟨x,hn,hf,coinvariant_of_slices_zero F f ε hε x ha⟩
    · push_neg at ha
      obtain ⟨φ,hφ,hne⟩ := ha
      refine ih (slice φ (coaction F f x)) ?_ hne (slice_kernel F f δ hδ φ hf)
      rw [slice_coaction]
      exact slice_lower F b (φ.comp f.toLinearMap) (by simpa using hφ) n hx

include hδ hε b in
/-- Whole kernel control from right coinvariants. The application
discharges the coinvariant condition using its already proved Q=Spec κ. -/
theorem injective_of_coinvariant_kernel
    (hF : ∀ c : k, ∀ m : M, F (c • m) = c^2 • F m)
    (hc : ∀ x : Coordinate k M F, f x = 0 →
      coaction F f x = x ⊗ₜ[k] (1 : R) → x = 0) : Function.Injective f := by
  have hz : ∀ x : Coordinate k M F, f x = 0 → x = 0 := by
    intro x hx
    by_contra hn
    obtain ⟨n,hb⟩ := exists_bound F b hF x
    obtain ⟨y,hy,hfy,hcy⟩ := exists_coinvariant_of_bound F f δ ε hδ hε b n x hb hn hx
    exact hy (hc y hfy hcy)
  intro x y hxy
  exact sub_eq_zero.mp (hz (x-y) (by rw [map_sub,hxy,sub_self]))

end LocalDensityMass.FrobeniusEnvelopingInvariantKernel
