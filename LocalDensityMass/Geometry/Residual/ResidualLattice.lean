import LocalDensityMass.Foundations.OrthogonalGroups.IntegralQuadratic
import LocalDensityMass.Foundations.FlatDescent.ResidueScalars
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticQuotient
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality

/-! Canonical residual quotient construction for the B_i.
No polar nondegeneracy, Jordan decomposition or finite-support gate is used.
-/

noncomputable section
namespace LocalDensityMass

namespace DyadicBase
variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

theorem reduction_uniformizer : D.reduction D.uniformizer = 0 := by
  have hm : D.uniformizer ∈ RingHom.ker D.reduction := by
    rw [D.reduction_kernel]
    exact Ideal.mem_span_singleton_self _
  exact hm

end DyadicBase

namespace BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ) {n : ℕ} (L : BasedLattice A F n) (i : ℕ)

/-- The reduction of the integral polynomial, before quotienting. -/
def reducedIntegralQuadratic :
    letI := Module.compHom κ D.reduction
    QuadraticMap A (L.normLattice D.uniformizer i) κ := by
  letI := Module.compHom κ D.reduction
  exact (Module.compHom.toLinearMap D.reduction).compQuadraticMap
    (L.integralQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero)

@[simp] theorem reducedIntegralQuadratic_apply (x : L.normLattice D.uniformizer i) :
    L.reducedIntegralQuadratic D i x =
      D.reduction (L.integralQValue D.uniformizer i x) := rfl

def piMultiple : Submodule A (L.normLattice D.uniformizer i) :=
  LinearMap.range (D.uniformizer • LinearMap.id)

theorem pi_smul_mem (x : L.normLattice D.uniformizer i) :
    D.uniformizer • x ∈ L.piMultiple D i := ⟨x, rfl⟩

/-- `Z_i` as a submodule of B_i: simultaneous quadratic and polar vanishing. -/
def quadraticKernel : Submodule A (L.normLattice D.uniformizer i) := by
  letI := Module.compHom κ D.reduction
  exact Quadratic.radical (L.reducedIntegralQuadratic D i)

theorem piMultiple_le_quadraticKernel : L.piMultiple D i ≤ L.quadraticKernel D i := by
  letI := Module.compHom κ D.reduction
  intro z hz
  obtain ⟨x, rfl⟩ := hz
  constructor
  · change L.reducedIntegralQuadratic D i (D.uniformizer • x) = 0
    rw [(L.reducedIntegralQuadratic D i).map_smul]
    change D.reduction (D.uniformizer * D.uniformizer) * _ = 0
    rw [map_mul, D.reduction_uniformizer, zero_mul, zero_mul]
  · intro y
    change QuadraticMap.polar (L.reducedIntegralQuadratic D i) (D.uniformizer • x) y = 0
    rw [(L.reducedIntegralQuadratic D i).polar_smul_left]
    change D.reduction D.uniformizer * _ = 0
    rw [D.reduction_uniformizer, zero_mul]

abbrev PreResidual := (L.normLattice D.uniformizer i) ⧸ L.piMultiple D i
abbrev Residual := (L.normLattice D.uniformizer i) ⧸ L.quadraticKernel D i

def preResidualQuadraticA :
    letI := Module.compHom κ D.reduction; QuadraticMap A (L.PreResidual D i) κ := by
  letI := Module.compHom κ D.reduction
  exact Quadratic.quotient (L.reducedIntegralQuadratic D i) (L.piMultiple D i)
    (L.piMultiple_le_quadraticKernel D i)

def residualQuadraticA :
    letI := Module.compHom κ D.reduction; QuadraticMap A (L.Residual D i) κ := by
  letI := Module.compHom κ D.reduction
  exact Quadratic.quotient (L.reducedIntegralQuadratic D i) (L.quadraticKernel D i) le_rfl

theorem preResidual_radical_comap :
    letI := Module.compHom κ D.reduction
    (Quadratic.radical (L.preResidualQuadraticA D i)).comap (L.piMultiple D i).mkQ =
      L.quadraticKernel D i := by
  letI := Module.compHom κ D.reduction
  exact Quadratic.radical_quotient_comap _ _ _

def preResidualModule : Module κ (L.PreResidual D i) :=
  ResidueScalars.module D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer
      D.reduction_kernel (L.piMultiple D i) (L.pi_smul_mem D i))

def residualModule : Module κ (L.Residual D i) :=
  ResidueScalars.module D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer
      D.reduction_kernel (L.quadraticKernel D i)
      (fun x => L.piMultiple_le_quadraticKernel D i (L.pi_smul_mem D i x)))

def preResidualQuadratic :
    letI := L.preResidualModule D i; QuadraticForm κ (L.PreResidual D i) :=
  ResidueScalars.quadratic D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer
      D.reduction_kernel (L.piMultiple D i) (L.pi_smul_mem D i))
    (L.preResidualQuadraticA D i)

def residualQuadratic :
    letI := L.residualModule D i; QuadraticForm κ (L.Residual D i) :=
  ResidueScalars.quadratic D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer
      D.reduction_kernel (L.quadraticKernel D i)
      (fun x => L.piMultiple_le_quadraticKernel D i (L.pi_smul_mem D i x)))
    (L.residualQuadraticA D i)

@[simp] theorem preResidualQuadratic_mk (x : L.normLattice D.uniformizer i) :
    L.preResidualQuadratic D i (Submodule.Quotient.mk x) =
      D.reduction (L.integralQValue D.uniformizer i x) := rfl

@[simp] theorem residualQuadratic_mk (x : L.normLattice D.uniformizer i) :
    L.residualQuadratic D i (Submodule.Quotient.mk x) =
      D.reduction (L.integralQValue D.uniformizer i x) := rfl

theorem preResidualQuadratic_polar_mk (x y : L.normLattice D.uniformizer i) :
    QuadraticMap.polar (L.preResidualQuadratic D i)
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      D.reduction ((L.integralQuadratic D.uniformizer i
        D.uniformizer_irreducible.ne_zero).polarBilin x y) := by
  change D.reduction (L.integralQValue D.uniformizer i (x + y)) -
      D.reduction (L.integralQValue D.uniformizer i x) -
      D.reduction (L.integralQValue D.uniformizer i y) =
    D.reduction (L.integralQValue D.uniformizer i (x + y) -
      L.integralQValue D.uniformizer i x - L.integralQValue D.uniformizer i y)
  simp only [map_sub]

theorem residualQuadratic_polar_mk (x y : L.normLattice D.uniformizer i) :
    QuadraticMap.polar (L.residualQuadratic D i)
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      D.reduction ((L.integralQuadratic D.uniformizer i
        D.uniformizer_irreducible.ne_zero).polarBilin x y) :=
  L.preResidualQuadratic_polar_mk D i x y

/-- The identity `Z_i/πB_i = rad(Qbar_i)`, expressed on representatives
over the residue field, without giving B_i a residue scalar action. -/
theorem preResidual_mem_radical_iff (x : L.normLattice D.uniformizer i) :
    letI := L.preResidualModule D i
    Submodule.Quotient.mk x ∈ Quadratic.radical (L.preResidualQuadratic D i) ↔
      x ∈ L.quadraticKernel D i := by
  letI := L.preResidualModule D i
  letI := Module.compHom κ D.reduction
  change Submodule.Quotient.mk x ∈ Quadratic.radical (L.preResidualQuadraticA D i) ↔
    x ∈ L.quadraticKernel D i
  change x ∈ (Quadratic.radical (L.preResidualQuadraticA D i)).comap
      (L.piMultiple D i).mkQ ↔ x ∈ L.quadraticKernel D i
  rw [L.preResidual_radical_comap]

theorem residual_quadratic_radical_eq_bot :
    letI := L.residualModule D i
    Quadratic.radical (L.residualQuadratic D i) = ⊥ := by
  letI := L.residualModule D i
  letI := Module.compHom κ D.reduction
  have h := Quadratic.radical_quotient_eq_bot (L.reducedIntegralQuadratic D i)
  apply le_antisymm ?_ bot_le
  intro z hz
  change z = 0
  have hm : z ∈ Quadratic.radical (L.residualQuadraticA D i) := hz
  have : z ∈ (⊥ : Submodule A (L.Residual D i)) := h ▸ hm
  exact this

theorem preResidual_finiteDimensional :
    letI := L.preResidualModule D i
    Module.Finite κ (L.PreResidual D i) := by
  exact ResidueScalars.finiteModule D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer
      D.reduction_kernel (L.piMultiple D i) (L.pi_smul_mem D i))

theorem residual_finiteDimensional :
    letI := L.residualModule D i
    Module.Finite κ (L.Residual D i) := by
  exact ResidueScalars.finiteModule D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer
      D.reduction_kernel (L.quadraticKernel D i)
      (fun x => L.piMultiple_le_quadraticKernel D i (L.pi_smul_mem D i x)))

instance preResidual_finite : Finite (L.PreResidual D i) := by
  letI := L.preResidualModule D i
  letI := L.preResidual_finiteDimensional D i
  exact Module.finite_of_finite κ

instance residual_finite : Finite (L.Residual D i) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  exact Module.finite_of_finite κ

/-- Zero residual polynomials produce the zero canonical space; no positive
even residual factor is introduced by this boundary case. -/
theorem residual_subsingleton_of_reduced_zero
    (hQ : ∀ x : L.normLattice D.uniformizer i, L.reducedIntegralQuadratic D i x = 0) :
    Subsingleton (L.Residual D i) := by
  letI := Module.compHom κ D.reduction
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply top_unique
  intro x _
  refine ⟨hQ x, ?_⟩
  intro y
  simp only [QuadraticMap.polar, hQ, sub_zero]

end BasedLattice
end LocalDensityMass
