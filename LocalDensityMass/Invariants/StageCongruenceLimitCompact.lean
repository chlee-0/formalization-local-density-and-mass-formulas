import LocalDensityMass.Foundations.FiniteGroups.FiniteAlgebraHom
import LocalDensityMass.Invariants.TerminalCongruenceHomeomorph
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas

/-! Compactness in the congruence point topology. -/

namespace LocalDensityMass

open IsLocalRing Manuscript.Section07

universe u

variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

namespace DyadicBase

variable {B : Type u} [CommRing B] [Algebra A B]

/-- Compatibility under every positive-depth reduction is a closed
condition in the product of the discrete point spaces. -/
theorem isClosed_congruencePointLimit :
    letI (k : ℕ) : TopologicalSpace (B →ₐ[A] CongruenceRing D.uniformizer (k + 1)) := ⊥
    IsClosed {w : ∀ k, B →ₐ[A] CongruenceRing D.uniformizer (k + 1) |
      ∀ j k (h : j ≤ k), (D.densityQuotientReductionLE
        (j + 1) (k + 1) (Nat.succ_le_succ h)).comp (w k) = w j} := by
  let Q (k : ℕ) := B →ₐ[A] CongruenceRing D.uniformizer (k + 1)
  let discreteTopology (k : ℕ) : TopologicalSpace (Q k) := ⊥
  let discrete (k : ℕ) : DiscreteTopology (Q k) := discreteTopology_bot _
  let reduce {j k : ℕ} (h : j ≤ k) (p : Q k) : Q j :=
    (D.densityQuotientReductionLE (j + 1) (k + 1) (Nat.succ_le_succ h)).comp p
  change IsClosed {w : ∀ k, Q k | ∀ j k (h : j ≤ k), reduce h (w k) = w j}
  have heq : {w : ∀ k, Q k | ∀ j k (h : j ≤ k), reduce h (w k) = w j} =
      ⋂ j, ⋂ k, ⋂ h : j ≤ k, {w : ∀ k, Q k | reduce h (w k) = w j} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  refine isClosed_iInter fun j => isClosed_iInter fun k => isClosed_iInter fun h => ?_
  have hc : Continuous (reduce h : Q k → Q j) := continuous_of_discreteTopology
  exact isClosed_eq (hc.comp (continuous_apply k)) (continuous_apply j)

/-- Finite generation makes every discrete point space finite. The
compatible families form a compact subspace of their product. -/
theorem compactSpace_congruencePointLimit [Algebra.FiniteType A B] :
    letI (k : ℕ) : TopologicalSpace (B →ₐ[A] CongruenceRing D.uniformizer (k + 1)) := ⊥
    CompactSpace (D.CongruencePointLimit B) := by
  let Q (k : ℕ) := B →ₐ[A] CongruenceRing D.uniformizer (k + 1)
  let discreteTopology (k : ℕ) : TopologicalSpace (Q k) := ⊥
  let finite (k : ℕ) : Finite (Q k) := by
    let finiteRing := D.quotient_finite (k + 1)
    exact FiniteAffinePoints.finiteAlgebraHom A B (CongruenceRing D.uniformizer (k + 1))
  let compact (k : ℕ) : CompactSpace (Q k) := Finite.compactSpace
  exact isCompact_iff_compactSpace.mp (D.isClosed_congruencePointLimit (B := B)).isCompact

/-- Distinct compatible families are separated in the product topology. -/
theorem t2Space_congruencePointLimit :
    letI (k : ℕ) : TopologicalSpace (B →ₐ[A] CongruenceRing D.uniformizer (k + 1)) := ⊥
    T2Space (D.CongruencePointLimit B) := by
  let Q (k : ℕ) := B →ₐ[A] CongruenceRing D.uniformizer (k + 1)
  let discreteTopology (k : ℕ) : TopologicalSpace (Q k) := ⊥
  let discrete (k : ℕ) : DiscreteTopology (Q k) := discreteTopology_bot _
  infer_instance

end DyadicBase

namespace BasedLattice

variable {F : Type u} [Field F] [Algebra A F] [IsFractionRing A F]
  {n : ℕ} (L : BasedLattice A F n)

local notation "B" => fun m => AffineEtaleReduction.GroupAlgebra.carrier (geometricDilatationStage L D m)
local notation "C" => L.wholeRhoFibreRing D
local notation "bound" => L.geometricDilatationStage_identityDefect D 0

/-- The congruence tower of every stage is compact Hausdorff. -/
theorem density_stageCongruenceLimit_compactHausdorff (m : ℕ) :
    letI (k : ℕ) : TopologicalSpace (B m →ₐ[A] CongruenceRing D.uniformizer (k + 1)) := ⊥
    CompactSpace (D.CongruencePointLimit (B m)) ∧ T2Space (D.CongruencePointLimit (B m)) :=
  ⟨D.compactSpace_congruencePointLimit, D.t2Space_congruencePointLimit⟩

/-- The placed homeomorphism transfers compactness to the whole integral
Cho model in its affine evaluation topology. -/
theorem density_IntegralPoint_compactSpace
    [IsAdicComplete (maximalIdeal A) A] [TopologicalSpace A] [IsTopologicalRing A]
    (m : ℕ) (hm : bound ≤ m) (hA : IsAdic (maximalIdeal A)) :
    letI : TopologicalSpace (C →ₐ[A] A) := affineIntegralPointTopology
    CompactSpace (C →ₐ[A] A) := by
  let pointTopology : TopologicalSpace (C →ₐ[A] A) := affineIntegralPointTopology
  let discreteTopology (k : ℕ) : TopologicalSpace (B m →ₐ[A] CongruenceRing D.uniformizer (k + 1)) := ⊥
  let compact : CompactSpace (D.CongruencePointLimit (B m)) :=
    (L.density_stageCongruenceLimit_compactHausdorff D m).1
  exact (L.densityIntegralStageLimitHomeomorph D m hm hA).symm.compactSpace

end BasedLattice

end LocalDensityMass
