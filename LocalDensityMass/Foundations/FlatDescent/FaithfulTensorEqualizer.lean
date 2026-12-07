import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Exact generic equalizer provider extracted without changing either declaration. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FaithfulAffineEqualizer
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra C R]

/-- A full tensor equalizer coefficient comes from the base algebra. -/
theorem exists_preimage [Module.FaithfullyFlat C R] (x : R)
    (hx : x ⊗ₜ[C] (1 : R) = (1 : R) ⊗ₜ[C] x) :
    ∃ c : C, algebraMap C R c = x := by
  let N : Submodule C R := (Algebra.linearMap C R).range
  have h1 : N.mkQ (1 : R) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    exact ⟨1, map_one (algebraMap C R)⟩
  have ht := congrArg (TensorProduct.map (LinearMap.id : R →ₗ[C] R) N.mkQ) hx
  have hq : N.mkQ x = 0 := by
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := C) (B := R) (R ⧸ N)
    simpa [h1] using ht.symm
  exact (Submodule.Quotient.mk_eq_zero N).mp hq

/-- The other direction holds for every algebra, without flatness. -/
theorem tensor_eq (c : C) :
    algebraMap C R c ⊗ₜ[C] (1 : R) = (1 : R) ⊗ₜ[C] algebraMap C R c := by
  simpa only [Algebra.smul_def, mul_one] using
    (TensorProduct.smul_tmul c (1 : R) (1 : R))
end LocalDensityMass.FaithfulAffineEqualizer
