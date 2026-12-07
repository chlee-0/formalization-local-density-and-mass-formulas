import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.Abel

/-! The additive descent complex in degrees zero and one. Its exactness gives the
affine algebra calculation for triviality of additive torsors over affine schemes
(Milne, *Algebraic Groups*, 2.72 and 14.66). The calculation applies to arbitrary
algebras over the base ring. -/
noncomputable section
open scoped TensorProduct

namespace LocalDensityMass.AdditiveDescentCocycle
universe u v
variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- Difference of the two literal scalar inclusions. -/
def boundary : S →ₗ[R] S ⊗[R] S :=
  (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap -
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap

@[simp] theorem boundary_apply (s : S) :
    boundary R S s = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1 := rfl

/-- The three insertion maps, with right-associated triple tensor. -/
def differential : S ⊗[R] S →ₗ[R] S ⊗[R] (S ⊗[R] S) :=
  TensorProduct.mk R S (S ⊗[R] S) 1 -
    TensorProduct.map LinearMap.id
      (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap +
    TensorProduct.map LinearMap.id
      (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap

@[simp] theorem differential_tmul (a b : S) :
    differential R S (a ⊗ₜ[R] b) =
      1 ⊗ₜ[R] (a ⊗ₜ[R] b) - a ⊗ₜ[R] (1 ⊗ₜ[R] b) +
        a ⊗ₜ[R] (b ⊗ₜ[R] 1) := rfl

theorem differential_boundary (s : S) :
    differential R S (boundary R S s) = 0 := by
  simp only [boundary_apply, map_sub, differential_tmul]
  abel

/-- Multiplication is used only AFTER tensoring the complex with S. -/
def multiply : S ⊗[R] S →ₗ[R] S :=
  (Algebra.TensorProduct.lift (AlgHom.id R S) (AlgHom.id R S)
    (fun _ _ => show _ * _ = _ * _ from mul_comm _ _)).toLinearMap

@[simp] theorem multiply_tmul (a b : S) :
    multiply R S (a ⊗ₜ[R] b) = a * b := rfl

/-- The contraction merges the first two factors. It is not an
R-linear retraction S → R. -/
def contraction (M : Type*) [AddCommGroup M] [Module R M] :
    S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] M :=
  (TensorProduct.map (multiply R S) LinearMap.id).comp
    (TensorProduct.assoc R S S M).symm.toLinearMap

@[simp] theorem contraction_tmul (M : Type*) [AddCommGroup M] [Module R M]
    (a b : S) (m : M) :
    contraction R S M (a ⊗ₜ[R] (b ⊗ₜ[R] m)) = (a * b) ⊗ₜ[R] m := rfl

/-- Whole contracting identity, including every coefficient of every tensor. -/
theorem contracting_identity (z : S ⊗[R] (S ⊗[R] S)) :
    (boundary R S).lTensor S (contraction R S S z) +
      contraction R S (S ⊗[R] S) ((differential R S).lTensor S z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]
  | tmul a z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add]
      rw [add_add_add_comm, hx, hy]
    | tmul b c =>
      simp only [contraction_tmul, LinearMap.lTensor_tmul, boundary_apply,
        differential_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub,
        map_add, map_sub, contraction_tmul, mul_one]
      abel

/-- Faithful flatness descends exactness of the explicitly contracted complex. -/
theorem exact [Module.FaithfullyFlat R S] :
    Function.Exact (boundary R S) (differential R S) := by
  apply Module.FaithfullyFlat.lTensor_reflects_exact R S
  intro z
  constructor
  · intro hz
    refine ⟨contraction R S S z, ?_⟩
    have h := contracting_identity R S z
    rw [hz, map_zero, add_zero] at h
    exact h
  · rintro ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, differential_boundary, TensorProduct.tmul_zero]

/-- The additive affine descent obstruction vanishes for the faithfully flat cover. This is the cocycle calculation, not a supplied
Ga-torsor triviality or source affine-space certificate. -/
theorem cocycle_is_coboundary [Module.FaithfullyFlat R S]
    (z : S ⊗[R] S) (hz : differential R S z = 0) :
    ∃ s : S, z = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1 := by
  obtain ⟨s, hs⟩ := (exact R S z).mp hz
  exact ⟨s, hs.symm⟩

end LocalDensityMass.AdditiveDescentCocycle
