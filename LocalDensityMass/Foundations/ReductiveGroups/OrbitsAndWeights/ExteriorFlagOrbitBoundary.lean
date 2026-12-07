import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.ExteriorFlagRationalAction
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedOrbit

/-! # The boundary of the exterior flag orbit -/

noncomputable section

open AlgebraicGeometry Module TopologicalSpace WithConv

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagOrbitBoundary

open TauCeti TauCeti.Comodule
open BorelQuotientProperSupplier ExteriorFlagIncidence ExteriorFlagRationalAction
open TensorProductEquations (Vanishes)

universe u

variable {k M : Type u} [Field k] [IsAlgClosed k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]
  {d : ℕ} (b : Basis (Fin d) k M)

local notation "witnessOrbit" => projectiveOrbitMap (H := G)
  (FiniteComoduleLine.generator (exteriorFlagLine G b.flag))
  (FiniteComoduleLine.unimodular (exteriorFlagLine G b.flag))
local notation "identityPoint" => AlgHom.kernelPoint (Bialgebra.counitAlgHom k G)

/-- The closure of the witness orbit lies in the closed incidence locus. -/
theorem closure_range_witnessOrbit_subset_flagIncidenceLocus :
    closure (Set.range witnessOrbit) ⊆ flagIncidenceLocus G b.flag := by
  letI : JacobsonSpace (Spec (CommRingCat.of k)) := by
    change JacobsonSpace (PrimeSpectrum k)
    infer_instance
  have hloc := isLocallyClosed_range_projectiveOrbitMap (H := G)
    (exteriorFlagLine G b.flag).generator (exteriorFlagLine G b.flag).unimodular
  have hrat := range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints
    (H := G) (exteriorFlagLine G b.flag).generator (exteriorFlagLine G b.flag).unimodular
  rw [← JacobsonSpace.closure_inter_closedPoints_eq_closure hloc, ← hrat]
  apply closure_minimal _ (isClosed_flagIncidenceLocus G b.flag)
  rintro _ ⟨g, rfl⟩
  exact projectiveOrbitMap_kernelPoint_mem_flagIncidenceLocus G b g

/-- A vector whose projective line lies in the closure satisfies the incidence equations. -/
theorem vanishes_flagIncidenceEquations_of_identity_mem_witnessClosure
    (t : (exteriorFlagLine G b.flag).carrier) (ht : Module.IsUnimodular k t)
    (hz : projectiveOrbitMap (H := G) t ht identityPoint ∈ closure (Set.range witnessOrbit)) :
    Vanishes (flagIncidenceEquations G b.flag) t := by
  have hi := closure_range_witnessOrbit_subset_flagIncidenceLocus G b hz
  change flagIncidenceEquations G b.flag ⊆
    (↑(projectiveOrbitMap (H := G) t ht identityPoint).asHomogeneousIdeal : Set _) at hi
  intro p hp
  have hev := mem_projectiveOrbitMap_kernelPoint_iff (H := G) t ht 1
    (flagIncidenceEquations_homogeneous G b.flag hp)
  simp only [map_one, Module.End.one_apply] at hev
  simp only [AlgHom.convOne_def, Algebra.ofId_self, AlgHom.id_comp] at hev
  exact hev.mp (hi hp)

/-- A nonempty boundary supplies an incident vector on the carrier
whose orbit has strictly smaller dimension than the witness orbit. -/
theorem exists_incident_vector_of_nonempty_witnessBoundary
    [IrreducibleSpace (PrimeSpectrum G)]
    (hne : (closure (Set.range witnessOrbit) \ Set.range witnessOrbit).Nonempty) :
    ∃ (t : (exteriorFlagLine G b.flag).carrier) (ht : Module.IsUnimodular k t),
      projectiveOrbitMap (H := G) t ht identityPoint ∈
          closure (Set.range witnessOrbit) \ Set.range witnessOrbit ∧
        Vanishes (flagIncidenceEquations G b.flag) t ∧
        topologicalKrullDim (Set.range (projectiveOrbitMap (H := G) t ht)) <
          topologicalKrullDim (Set.range witnessOrbit) := by
  have hclosed :=
    isClosed_closure_diff_range_projectiveOrbitMap (H := G)
      (exteriorFlagLine G b.flag).generator (exteriorFlagLine G b.flag).unimodular
  obtain ⟨x, hx, hxc⟩ := hclosed.exists_closed_singleton hne
  obtain ⟨t, ht, heq⟩ :=
    (ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq (H := G) x).mp hxc
  have hb : projectiveOrbitMap (H := G) t ht identityPoint ∈
      closure (Set.range witnessOrbit) \ Set.range witnessOrbit := heq.symm ▸ hx
  exact ⟨t, ht, hb, vanishes_flagIncidenceEquations_of_identity_mem_witnessClosure G b t ht hb.1,
    topologicalKrullDim_range_projectiveOrbitMap_lt (H := G)
      (exteriorFlagLine G b.flag).unimodular ht hb⟩

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagOrbitBoundary
