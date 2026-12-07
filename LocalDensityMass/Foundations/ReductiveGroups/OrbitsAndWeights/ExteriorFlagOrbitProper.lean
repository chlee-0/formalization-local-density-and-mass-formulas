import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ClosedOrbitConstancy
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.ExteriorFlagBoundarySolvability
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ProjectiveOrbitDimension
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.RetainedBorelOrbitProper
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.SolvableStabilizerDimension

/-! The dimension comparison on the exterior flag orbit gives a proper
model for the retained line with the same whole Borel stabilizer. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open TauCeti TauCeti.Comodule TauCeti.HopfIdeal

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagOrbitProper

universe u

private theorem no_strict_dimension_drop
    {ambient orbit witness stabilizer witnessStabilizer : WithBot ENat}
    (h : ambient = orbit + stabilizer) (hw : ambient = witness + witnessStabilizer)
    (hstab : stabilizer ≤ witnessStabilizer)
    (ho : ∃ n : ℕ, orbit = n) (how : ∃ n : ℕ, witness = n)
    (hs : ∃ n : ℕ, stabilizer = n) (hsw : ∃ n : ℕ, witnessStabilizer = n) :
    ¬ orbit < witness := by
  obtain ⟨o, rfl⟩ := ho
  obtain ⟨w, rfl⟩ := how
  obtain ⟨s, rfl⟩ := hs
  obtain ⟨t, rfl⟩ := hsw
  intro hlo
  have sum := h.symm.trans hw
  change ((o : ENat) : WithBot ENat) + ((s : ENat) : WithBot ENat) =
    ((w : ENat) : WithBot ENat) + ((t : ENat) : WithBot ENat) at sum
  rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj, ← ENat.natCast_add,
    ← ENat.natCast_add, ENat.natCast_inj] at sum
  have less : o < w := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hlo)
  have le : s ≤ t := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hstab)
  omega

open BorelQuotientProperSupplier

variable {k M : Type u} [Field k] [IsAlgClosed k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  [_root_.IsReduced G] [IrreducibleSpace (PrimeSpectrum G)]
  [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

/-- A boundary orbit would have smaller dimension and a whole stabilizer of
dimension at most the witness's Borel stabilizer, contradicting dimension addition. -/
theorem isClosed_range_witnessOrbit {d : ℕ} (b : Basis (Fin d) k M) (m : M)
    (B : HopfIdeal k G) (hB : IsBorelOverAlgClosed k G B)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B)
    (hwitness : (k ∙ (exteriorFlagLine G b.flag).generator).stabilizerHopfIdeal G = B) :
    IsClosed (Set.range (projectiveOrbitMap (H := G) (exteriorFlagLine G b.flag).generator
      (exteriorFlagLine G b.flag).unimodular)) := by
  let w := exteriorFlagLine G b.flag
  have hw := ProjectiveOrbitDimension.dimension_add G w.generator w.unimodular B hwitness
  have how := ProjectiveOrbitDimension.exists_nat_orbit_dimension G w.generator w.unimodular
  have hsw := ProjectiveOrbitDimension.exists_nat_stabilizer_dimension G B
  apply isClosed_of_closure_subset
  intro x hx
  by_contra hxs
  obtain ⟨t, ht, hmem, -, hlt⟩ :=
    ExteriorFlagOrbitBoundary.exists_incident_vector_of_nonempty_witnessBoundary G b ⟨x, hx, hxs⟩
  let D : HopfIdeal k G := (k ∙ t).stabilizerHopfIdeal G
  have hsolv := ExteriorFlagBoundarySolvability.geometricallySolvable_witnessClosureStabilizer
    G b m B hB hline t ht hmem.1
  have hle := SolvableStabilizerDimension.solvableSubgroup_dimension_le_borel G (D := D) hB hsolv
  have ht' := ProjectiveOrbitDimension.dimension_add G t ht D rfl
  have hot := ProjectiveOrbitDimension.exists_nat_orbit_dimension G t ht
  have hst := ProjectiveOrbitDimension.exists_nat_stabilizer_dimension G D
  exact no_strict_dimension_drop ht' hw hle hot how hst hsw hlt

/-- The orbit map for a line with whole stabilizer Borel has closed
range, and its orbit scheme is proper over the base field. -/
theorem properAndClosedRangeOfBorelStabilizer (B : HopfIdeal k G)
    (hB : IsBorelOverAlgClosed k G B) (m : M) (hm : Module.IsUnimodular k m)
    (hline : (k ∙ m).stabilizerHopfIdeal G = B) :
    IsProper (projectiveOrbitToSpec (H := G) m hm) ∧
      IsClosed (Set.range (projectiveOrbitMap (H := G) m hm)) := by
  obtain ⟨_, b, -, hwitness⟩ := exists_borel_exteriorFlagLine G B hB m hm hline
  let w := exteriorFlagLine G b.flag
  have hclosed := isClosed_range_witnessOrbit G b m B hB hline hwitness
  have hproper := ClosedOrbitConstancy.orbit_proper G w.generator w.unimodular hclosed
  exact RetainedBorelOrbitProper.properAndClosedRangeOfSameStabilizer
    G B w.generator w.unimodular hwitness m hm hline hproper

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagOrbitProper
