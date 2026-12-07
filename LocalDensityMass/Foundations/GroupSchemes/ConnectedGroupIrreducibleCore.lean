import LocalDensityMass.Foundations.AffineGeometry.Coordinates.IntegralAffineTargetCharts
import LocalDensityMass.Foundations.FlatDescent.GroupFlatFromOpen

/-! Generic translated integral opens prove connected reduced finite-type group
irreducibility. Proofs relocated literally from their broad formulation. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
noncomputable section
universe u
namespace LocalDensityMass.ConnectedGroupIrreducible
/-- Irreducible open neighborhoods make each component open. -/
theorem component_open {X : Type u} [TopologicalSpace X]
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsIrreducible U)
    (C : Set X) (hC : C ∈ irreducibleComponents X) : IsOpen C := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U,hU,hxU,hIU⟩ := hlocal x
  obtain ⟨D,hD,hUD⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible U hIU
  have hCD : C ⊆ D := by
    apply subset_trans (subset_closure_inter_of_isPreirreducible_of_isOpen hC.1.2 hU ⟨x,hx,hxU⟩)
    exact (isClosed_of_mem_irreducibleComponents D hD).closure_subset_iff.mpr (Set.inter_subset_right.trans hUD)
  have hDC : D ⊆ C := hC.2 hD.1 hCD
  exact ⟨U,hUD.trans hDC,hU,hxU⟩

theorem of_local {X : Type u} [TopologicalSpace X] [ConnectedSpace X]
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsIrreducible U) : IrreducibleSpace X := by
  let x : X := Classical.arbitrary X
  let C := irreducibleComponent x
  have hC : C ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  have hcl : IsClopen C := ⟨isClosed_of_mem_irreducibleComponents C hC,component_open hlocal C hC⟩
  have he : C = Set.univ := hcl.eq_univ ⟨x,mem_irreducibleComponent⟩
  apply (irreducibleSpace_def X).mpr
  change IsIrreducible (Set.univ : Set X)
  rw [← he]
  exact hC.1
end LocalDensityMass.ConnectedGroupIrreducible
namespace LocalDensityMass.ConnectedGroupIrreducible
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
  (G : Over (NaiveOrthogonal.Base (A := K))) [GrpObj G]
  [LocallyOfFiniteType G.hom] [IsNoetherian G.left] [IsReduced G.left]

/-- An integral open and rational translations cover all points
by irreducible opens, without an irreducible-neighborhood certificate. -/
theorem neighborhoods : ∀ x : G.left,
    ∃ U : Set G.left, IsOpen U ∧ x ∈ U ∧ IsIrreducible U := by
  letI : Nonempty G.left := ⟨η[G].left (IsLocalRing.closedPoint K)⟩
  obtain ⟨V,hV,hI⟩ := IntegralAffineTarget.exists_integral G.left
  letI := hI
  letI : Nonempty V.1 := nonempty_subtype.mpr hV
  intro x
  obtain ⟨g,v,hv⟩ := GroupFlatOpen.covers (𝟙 G) V.1.ι
    (fun p => ⟨p,Category.comp_id p⟩) x
  let j := GroupFlatOpen.translated (𝟙 G) V.1.ι g
  letI : IsOpenImmersion j := GroupFlatOpen.translated_open _ _ _
  refine ⟨Set.range j,j.isOpenEmbedding.isOpen_range,⟨v,hv⟩,?_⟩
  simpa only [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ V.1.toScheme).image j j.continuous.continuousOn

/-- Connected reduced finite-type closed-field groups are irreducible from
integral charts and translations. Smoothness is not an extra input. -/
theorem irreducible [ConnectedSpace G.left] : IrreducibleSpace G.left :=
  of_local (neighborhoods G)
end LocalDensityMass.ConnectedGroupIrreducible
