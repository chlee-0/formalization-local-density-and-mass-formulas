import LocalDensityMass.Invariants.SmoothStageCongruenceUniformity
import LocalDensityMass.LocalDensity.Dyadic.DensitySmoothPointLimit
import Mathlib.Topology.UniformSpace.Pi

/-! The congruence topology of the whole-Cho points. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open Section07 Topology

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local notation "C" => L.wholeRhoFibreRing D
local notation "X" => (C →ₐ[A] A)
local notation "Q" k => (C →ₐ[A] CongruenceRing D.uniformizer (k + 1))

/-- The positive-depth reduction used by both comparisons. -/
abbrev gramReduction (k : ℕ) (x : X) : Q k :=
  (Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ (k + 1)})).comp x

local notation "red" => gramReduction L D

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [TopologicalSpace A] [IsTopologicalRing A]

/-- The whole-Cho reduction topology is its affine evaluation topology. -/
theorem choCongruenceTopology_eq_affine
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (hA : IsAdic (IsLocalRing.maximalIdeal A)) :
    (reductionUniformSpace red).toTopologicalSpace =
      (show TopologicalSpace X from affineIntegralPointTopology) := by
  letI : ∀ k, UniformSpace (Q k) := fun _ => ⊥
  letI : TopologicalSpace X := affineIntegralPointTopology
  letI : Algebra.FiniteType A C :=
    Algebra.FiniteType.equiv
      (inferInstance : Algebra.FiniteType A (L.geometricDilatationStage D m).carrier)
      (L.wholeRhoSourceAlgEquiv D m hm).symm
  let e := D.integralPointCongruenceHomeomorph (B := C) hA
  let ρ : X → ∀ k, Q k := fun x k => red k x
  have hUniform : (Pi.uniformSpace (fun k => Q k)).comap ρ = reductionUniformSpace red := by
    simp only [Pi.uniformSpace_eq, UniformSpace.comap_iInf, ← UniformSpace.comap_comap,
      reductionUniformSpace]
    all_goals rfl
  rw [← hUniform, UniformSpace.toTopologicalSpace_comap]
  change TopologicalSpace.induced (Subtype.val ∘ e) (Pi.uniformSpace (fun k => Q k)).toTopologicalSpace = _
  rw [← induced_compose]
  exact @Homeomorph.induced_eq X (D.CongruencePointLimit C) affineIntegralPointTopology
    inferInstance e

end LocalDensityMass.Manuscript.Section08
