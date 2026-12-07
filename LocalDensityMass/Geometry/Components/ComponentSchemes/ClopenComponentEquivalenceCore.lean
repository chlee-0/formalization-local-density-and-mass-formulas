import LocalDensityMass.Geometry.Components.ComponentSchemes.FiniteComponentIdempotents

/-! Connected-component equivalence from whole clopen preimage descent.
The generic topological hypotheses are ordinary map data; field source consumers
construct continuity, surjectivity, finiteness and clopen descent internally. -/
noncomputable section
open TopologicalSpace Topology
namespace LocalDensityMass.ClopenComponents
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [Finite (ConnectedComponents X)] [Finite (ConnectedComponents Y)]
variable (f : X → Y) (hf : Continuous f)

omit [Finite (ConnectedComponents X)] [Finite (ConnectedComponents Y)] in
/-- Component class of the continuous map. -/
def map : ConnectedComponents X → ConnectedComponents Y := by
  exact (ConnectedComponents.continuous_coe.comp hf).connectedComponentsLift

omit [Finite (ConnectedComponents X)] [Finite (ConnectedComponents Y)] in
theorem map_mk (x : X) : map f hf (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) := rfl

/-- The whole clopen fibre of every genuine finite component class. -/
def fiber (c : ConnectedComponents X) : Clopens X := by
  letI := connectedComponents_discrete X
  exact ⟨ConnectedComponents.mk ⁻¹' {c},
    ⟨isClosed_singleton.preimage ConnectedComponents.continuous_coe,
      (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩⟩

omit [Finite (ConnectedComponents Y)] in
/-- No new component classes: clopen descent reflects equality of classes. -/
theorem map_injective
    (hcl : ∀ V : Clopens X, ∃ U : Clopens Y, f ⁻¹' (U : Set Y) = (V : Set X)) :
    Function.Injective (map f hf) := by
  intro c d hcd
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
  obtain ⟨U, hU⟩ := hcl (fiber (ConnectedComponents.mk x))
  have hx : x ∈ (fiber (ConnectedComponents.mk x) : Set X) := rfl
  have hfx : f x ∈ U := by
    change x ∈ f ⁻¹' (U : Set Y)
    rw [hU]
    exact hx
  have hy : f y ∈ connectedComponent (f x) := ConnectedComponents.coe_eq_coe'.mp hcd.symm
  have hfy := U.isClopen.connectedComponent_subset hfx hy
  have hyV : y ∈ (fiber (ConnectedComponents.mk x) : Set X) := by
    rw [← hU]
    exact hfy
  change ConnectedComponents.mk y = ConnectedComponents.mk x at hyV
  exact hyV.symm

omit [Finite (ConnectedComponents X)] [Finite (ConnectedComponents Y)] in
/-- Every component is attained by prime/point surjectivity. -/
theorem map_surjective (hs : Function.Surjective f) : Function.Surjective (map f hf) := by
  intro c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨ConnectedComponents.mk x, rfl⟩

/-- True equivalence preserves all point-class values. -/
def equivalence (hs : Function.Surjective f)
    (hcl : ∀ V : Clopens X, ∃ U : Clopens Y, f ⁻¹' (U : Set Y) = (V : Set X)) :
    ConnectedComponents X ≃ ConnectedComponents Y :=
  Equiv.ofBijective (map f hf) ⟨map_injective f hf hcl, map_surjective f hf hs⟩

omit [Finite (ConnectedComponents Y)] in
theorem equivalence_mk (hs : Function.Surjective f)
    (hcl : ∀ V : Clopens X, ∃ U : Clopens Y, f ⁻¹' (U : Set Y) = (V : Set X)) (x : X) :
    equivalence f hf hs hcl (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) := rfl

/-- Same equivalence is a homeomorphism of the finite quotients. -/
def homeomorphism (hs : Function.Surjective f)
    (hcl : ∀ V : Clopens X, ∃ U : Clopens Y, f ⁻¹' (U : Set Y) = (V : Set X)) :
    ConnectedComponents X ≃ₜ ConnectedComponents Y := by
  letI := connectedComponents_discrete X
  letI := connectedComponents_discrete Y
  exact ⟨equivalence f hf hs hcl, continuous_of_discreteTopology, continuous_of_discreteTopology⟩

omit [Finite (ConnectedComponents X)] [Finite (ConnectedComponents Y)] in
/-- Homeomorphisms induce true component equivalences on all point classes. -/
def homeoEquivalence (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := map e e.continuous
  invFun := map e.symm e.symm.continuous
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
    rw [e.symm_apply_apply]
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e (e.symm y)) = ConnectedComponents.mk y
    rw [e.apply_symm_apply]

end LocalDensityMass.ClopenComponents
