import LocalDensityMass.Invariants.CanonicalSubmoduleBasisMatrixBasic
import LocalDensityMass.Geometry.Kernel.SchemeKernel.QuadraticKernelAmbientBasic
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpen

/-! Full-rank bases and tensor-image matrices of the same canonical
norm and quadratic-kernel lattices. No saturation or receiving basis is used. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F : Type u} [CommRing A] [IsDomain A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n)

variable {T : Type u} [CommRing T] [Algebra A T]

variable {κ : Type u} [IsDiscreteValuationRing A] [CharZero A]
  [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- The ambient Z_i contains a nonzero scalar multiple of the entire
lattice, through the proved pi B_i inclusion and the B_i. -/
theorem two_deeper_scale_smul_mem_quadraticKernelAmbient (i : ℕ) (x : Fin n → A) :
    (D.uniformizer * (2 * D.uniformizer ^ i)) • x ∈ L.quadraticKernelAmbient D i := by
  let v : L.normLattice D.uniformizer i :=
    ⟨(2 * D.uniformizer ^ i) • x, L.two_scale_smul_mem_normLattice D.uniformizer i x⟩
  refine ⟨D.uniformizer • v, L.piMultiple_le_quadraticKernel D i (L.pi_smul_mem D i v), ?_⟩
  change D.uniformizer • ((2 * D.uniformizer ^ i) • x) = _
  exact (mul_smul _ _ _).symm

/-- The same unsaturated ambient quadratic kernel has the rank. -/
theorem quadraticKernelAmbient_finrank (i : ℕ) :
    Module.finrank A (L.quadraticKernelAmbient D i) = n := by
  let d := D.uniformizer * (2 * D.uniformizer ^ i)
  have hd : d ≠ 0 := mul_ne_zero D.uniformizer_irreducible.ne_zero
    (mul_ne_zero two_ne_zero (pow_ne_zero i D.uniformizer_irreducible.ne_zero))
  let f : (Fin n → A) →ₗ[A] L.quadraticKernelAmbient D i :=
    (d • LinearMap.id).codRestrict _ (L.two_deeper_scale_smul_mem_quadraticKernelAmbient D i)
  have hf : Function.Injective f := by
    intro x y h
    exact smul_right_injective _ hd (show d • x = d • y from congrArg Subtype.val h)
  have hl := LinearMap.finrank_le_finrank_of_injective hf
  have hu := (L.quadraticKernelAmbient D i).finrank_le
  simpa using Nat.le_antisymm hu hl

/-- An rank basis of ambient Z_i, constructed from its
inclusion. No rank/basis/canonical-model certificate. -/
def quadraticKernelAmbientBasis (i : ℕ) : Basis (Fin n) A (L.quadraticKernelAmbient D i) :=
  Module.finBasisOfFinrankEq A _ (L.quadraticKernelAmbient_finrank D i)

end LocalDensityMass.BasedLattice
