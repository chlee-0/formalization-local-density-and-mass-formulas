import LocalDensityMass.Lattice.EtaleSquareBasis
import LocalDensityMass.Lattice.UnramifiedLatticeBasic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-! Finite-etale bases and their squared left-tensor coordinates. -/
noncomputable section
open Module TensorProduct IsLocalRing
namespace LocalDensityMass.DyadicBase
universe u
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]

/-- All basis data are supplied by finite-etale flatness and PID freeness. -/
private def choFiniteEtaleBasisData (_D : DyadicBase A κ) (O : Type u)
    [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O] :
    Σ r : ℕ, Basis (Fin r) A O := by
  letI : Module.IsTorsionFree A O := Module.Flat.isTorsionFree (R:=A) (M:=O)
  exact Module.basisOfFiniteTypeTorsionFree' (R:=A) (M:=O)

variable (D : DyadicBase A κ) (O : Type u) [CommRing O] [Algebra A O]
  [Module.Finite A O] [Algebra.Etale A O]

/-- The finite-etale test algebra has its finite integral basis. -/
def finiteEtaleBasis : Basis (Fin (choFiniteEtaleBasisData D O).1) A O :=
  (choFiniteEtaleBasisData D O).2

/-- The zero test algebra is included. The nonzero case reuses the existing exact square-basis proof. -/
private theorem choFiniteEtaleSquaredBasis_exists :
    ∃ c : Basis (Fin (choFiniteEtaleBasisData D O).1) A O,
      ∀ j, c j = (D.finiteEtaleBasis O j)^2 := by
  classical
  by_cases h : Subsingleton O
  · letI := h
    exact ⟨D.finiteEtaleBasis O,fun _ => Subsingleton.elim _ _⟩
  · letI : Nontrivial O := not_subsingleton_iff_nontrivial.mp h
    letI : Finite (ResidueField A) := D.canonicalResidueFinite
    letI : CharP (ResidueField A) 2 := D.canonicalResidueCharP
    exact EtaleSquareBasis.exists_square_basis (D.finiteEtaleBasis O)

/-- Integral squares form an A-basis, without a caller basis certificate. -/
def finiteEtaleSquaredBasis : Basis (Fin (choFiniteEtaleBasisData D O).1) A O :=
  Classical.choose (choFiniteEtaleSquaredBasis_exists D O)

/-- Every squared basis vector is the square of the same vector. -/
theorem finiteEtaleSquaredBasis_apply (j : Fin (choFiniteEtaleBasisData D O).1) :
    D.finiteEtaleSquaredBasis O j = (D.finiteEtaleBasis O j)^2 :=
  Classical.choose_spec (choFiniteEtaleSquaredBasis_exists D O) j

variable (M : Type u) [AddCommGroup M] [Module A M]

/-- Squared LEFT coordinates require no free,projective,finite or flat right module. -/
def finiteEtaleSquaredTensorCoordinates :
    O ⊗[A] M ≃ₗ[A] (Fin (choFiniteEtaleBasisData D O).1 →₀ M) :=
  TensorProduct.equivFinsuppOfBasisLeft (D.finiteEtaleSquaredBasis O)

/-- Pure tensors retain the integral square and exact coefficient. -/
theorem finiteEtaleSquaredTensorCoordinates_basis
    (i j : Fin (choFiniteEtaleBasisData D O).1) (x : M) :
    D.finiteEtaleSquaredTensorCoordinates O M
      (((D.finiteEtaleBasis O i)^2) ⊗ₜ[A] x) j = if i=j then x else 0 := by
  rw [←D.finiteEtaleSquaredBasis_apply O i]
  change TensorProduct.equivFinsuppOfBasisLeft (D.finiteEtaleSquaredBasis O)
    (D.finiteEtaleSquaredBasis O i ⊗ₜ[A] x) j = _
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
  simp [Basis.repr_self,Finsupp.single_apply]

/-- All squared coefficients vanish exactly when their entire tensor sum vanishes. -/
theorem finiteEtaleSquaredTensor_sum_eq_zero_iff
    (v : Fin (choFiniteEtaleBasisData D O).1 → M) :
    (∑ j, ((D.finiteEtaleBasis O j)^2) ⊗ₜ[A] v j)=0 ↔ ∀ j,v j=0 := by
  constructor
  · intro h j
    have hj := congrArg (fun X => D.finiteEtaleSquaredTensorCoordinates O M X j) h
    simpa [map_sum,finiteEtaleSquaredTensorCoordinates_basis] using hj
  · intro h
    simp only [h,TensorProduct.tmul_zero,Finset.sum_const_zero]

/-- Direct fixed TauCeti contraction for the same squared left basis and any right-module map. -/
theorem finiteEtaleSquaredTensor_lTensor_eq_zero_iff
    {N : Type u} [AddCommGroup N] [Module A N] (g : M →ₗ[A] N) (X : O ⊗[A] M) :
    g.lTensor O X=0 ↔
      ∀ j,g (D.finiteEtaleSquaredTensorCoordinates O M X j)=0 :=
  (D.finiteEtaleSquaredBasis O).lTensor_eq_zero_iff_forall_equivFinsuppOfBasisLeft g X
end LocalDensityMass.DyadicBase
