import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitNormalization

/-! Whole boundary orbits strictly lose dimension and their whole stabilizers grow.
Inclusion maximality is not used as a dimension maximum. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BoundaryOrbitDimension

/-- Embeddings with contained entire ranges give the dimension comparison. -/
theorem le_of_ranges {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X → Z) (g : Y → Z)
    (hf : IsEmbedding f) (hg : IsEmbedding g) (h : Set.range f ⊆ Set.range g) :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  let i : X → Y := fun x => (h (Set.mem_range_self x)).choose
  have hc : g ∘ i = f := funext fun x => (h (Set.mem_range_self x)).choose_spec
  have hi : IsInducing i := hg.isInducing.of_comp_iff.mp (hc.symm ▸ hf.isInducing)
  exact hi.topologicalKrullDim_le

/-- Constructibility detects the entire containment from closed-point containment. -/
theorem subset_of_closedPoints {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] [JacobsonSpace X] (S T : Set X)
    (hS : IsConstructible S) (hT : IsClosed T)
    (h : ∀ x ∈ S, IsClosed ({x} : Set X) → x ∈ T) : S ⊆ T := by
  have hc : IsConstructible T := by
    have ht : IsConstructible Tᶜ := (NoetherianSpace.isCompact Tᶜ).isConstructible hT.isOpen_compl
    simpa only [compl_compl] using ht.compl
  intro x hx
  by_contra hn
  obtain ⟨y,hy,hyc⟩ := ConstructibleImage.exists_closed (S \ T) (hS.sdiff hc) ⟨x,hx,hn⟩
  exact hy.2 (h y hy.1 hyc)
end LocalDensityMass.BoundaryOrbitDimension

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]

open SubspaceGraphChart Module Opposite
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {X Y Z : Over (NaiveOrthogonal.Base (A := K))}

variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (Module.finrank K (s.get t))) ⊕ (Fin (Module.finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))


local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))



attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group





/-- The entire ambient boundary is closed. -/
theorem quotientFieldFlagOrbitBoundary_closed
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsClosed (closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) \
        Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) := by
  rw [← L.quotientFieldFlagOrbitBoundary_range D m hm K s bs q]
  let iC := L.quotientFieldFlagOrbitClosureInclusion D m hm K s bs q
  let iB := L.quotientFieldFlagOrbitBoundaryInclusion D m hm K s bs q
  have hg := L.quotientFieldFlagOrbitBoundary_geometry D m hm K s bs q
  letI : IsClosedImmersion iC.left := hg.2.2.2.2.2.2.2.1
  letI : IsClosedImmersion iB.left := hg.2.2.2.2.2.2.2.2
  have hi : IsClosedImmersion (iB ≫ iC).left := by
    change IsClosedImmersion (iB.left ≫ iC.left)
    infer_instance
  exact (iB ≫ iC).left.isClosedEmbedding.isClosed_range

/-- Every regular translation preserves the whole ambient boundary. -/
theorem quotientFieldFlagOrbitBoundary_stable
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (g : SpecPoint ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (L.quotientFieldFlagClosedRegularIso D m hm K s g).hom.left ''
      (closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) \
        Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) =
      closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) \
        Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left := by
  have hi : Function.Injective (L.quotientFieldFlagClosedRegularIso D m hm K s g).hom.left :=
    (L.quotientFieldFlagClosedRegularIso D m hm K s g).hom.left.homeomorph.injective
  rw [Set.image_sdiff hi,
    L.quotientFieldFlagClosedOrbitMap_closure_stable D m hm K s bs q g,
    L.quotientFieldFlagClosedOrbitMap_image_stable D m hm K s bs q g]

/-- A represented boundary point has its entire whole orbit in the same boundary.
Closed-point transitivity alone is upgraded using constructibility. -/
theorem quotientFieldFlagOrbit_image_subset_boundary
    (q r : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hr : (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r).val ∈
      closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) \
        Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) :
    Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false r).left ⊆
      closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) \
        Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left := by
  letI := L.quotientFieldFiniteFlag_noetherianSpace D m hm K s
  letI := L.quotientFieldFiniteFlag_jacobsonSpace D m hm K s
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  apply BoundaryOrbitDimension.subset_of_closedPoints _ _
    (L.quotientFieldFlagClosedOrbitMap_constructible D m hm K s bs false r)
    (L.quotientFieldFlagOrbitBoundary_closed D m hm K s bs q)
  intro x hx hxc
  let z : closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left := ⟨x,hxc⟩
  have hz : z ∈ MulAction.orbit (SpecPoint ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
      (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r) := by
    rw [L.quotientFieldFlagClosedOrbitMap_closed_preimage D m hm K s bs r]
    exact hx
  obtain ⟨g,hg⟩ := hz
  have he : (L.quotientFieldFlagClosedRegularIso D m hm K s g).hom.left
      (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r).val = x := by
    change (L.quotientFieldFlagClosedRegularMap D m hm K s false g).left
      (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r).val = x
    rw [← L.quotientFieldFlagClosedTransform_value D m hm K s bs false g]
    exact congrArg Subtype.val hg
  have hs := L.quotientFieldFlagOrbitBoundary_stable D m hm K s bs q g
  rw [← hs]
  exact ⟨_,hr,he⟩

/-- Every orbit through a boundary point has strictly smaller whole dimension. -/
theorem quotientFieldFlagOrbit_dimension_lt_of_boundary
    (q r : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hr : (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r).val ∈
      closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) \
        Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) :
    topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs r).left <
      topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left := by
  let i := L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs r
  let j := L.quotientFieldFlagOrbitBoundaryInclusion D m hm K s bs q ≫
    L.quotientFieldFlagOrbitClosureInclusion D m hm K s bs q
  letI : IsImmersion i.left := L.quotientFieldFlagOrbitScheme_immersion D m hm K s bs r
  have hg := L.quotientFieldFlagOrbitBoundary_geometry D m hm K s bs q
  letI : IsClosedImmersion (L.quotientFieldFlagOrbitClosureInclusion D m hm K s bs q).left := hg.2.2.2.2.2.2.2.1
  letI : IsClosedImmersion (L.quotientFieldFlagOrbitBoundaryInclusion D m hm K s bs q).left := hg.2.2.2.2.2.2.2.2
  letI : IsClosedImmersion j.left := by
    change IsClosedImmersion (_ ≫ _)
    infer_instance
  have hc : Set.range i.left ⊆ Set.range j.left := by
    rw [L.quotientFieldFlagOrbitScheme_range D m hm K s bs r,
      L.quotientFieldFlagOrbitBoundary_range D m hm K s bs q]
    exact L.quotientFieldFlagOrbit_image_subset_boundary D m hm K s bs q r hr
  exact (BoundaryOrbitDimension.le_of_ranges i.left j.left i.left.isEmbedding j.left.isEmbedding hc).trans_lt
    (L.quotientFieldFlagOrbitBoundary_dimension_lt_orbit D m hm K s bs q)

/-- The same ambient dimension turns strict boundary orbit drop into whole stabilizer growth. -/
theorem quotientFieldFlagStabilizer_dimension_lt_of_boundary
    (q r : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hr : (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r).val ∈
      closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) \
        Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) :
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left <
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs r).left := by
  have hd := L.quotientFieldFlagOrbit_dimension_lt_of_boundary D m hm K s bs q r hr
  obtain ⟨h,o,t,hh,ho,ht,ha⟩ := L.quotientFieldFlagOrbit_nat_dimensions D m hm K s bs q
  obtain ⟨h',o',t',hh',ho',ht',ha'⟩ := L.quotientFieldFlagOrbit_nat_dimensions D m hm K s bs r
  have he : h = h' := by exact_mod_cast hh.symm.trans hh'
  rw [ho',ho] at hd
  have hod : o' < o := by exact_mod_cast hd
  rw [ht,ht']
  have htd : t < t' := by omega
  exact_mod_cast htd

/-- Nonclosedness supplies a represented boundary class with a larger whole stabilizer. -/
theorem quotientFieldFlagOrbit_nonclosed_larger_stabilizer
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hn : ¬ IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left)) :
    ∃ r : L.quotientFieldFlagClass D m hm K s (X := SpecPoint),
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left <
        topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs r).left := by
  have hne : (closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) \
        Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left).Nonempty := by
    by_contra he
    have hi : closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) ⊆
        Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left := by
      intro x hx
      by_contra hy
      exact he ⟨x,hx,hy⟩
    exact hn (closure_eq_iff_isClosed.mp (hi.antisymm subset_closure))
  letI := L.quotientFieldFiniteFlag_jacobsonSpace D m hm K s
  obtain ⟨x,hx,hxc⟩ := nonempty_inter_closedPoints hne
    (L.quotientFieldFlagOrbitBoundary_closed D m hm K s bs q).isLocallyClosed
  obtain ⟨r,hr⟩ := (L.quotientFieldFlagClosedPointEquiv D m hm K s bs).surjective ⟨x,hxc⟩
  refine ⟨r,L.quotientFieldFlagStabilizer_dimension_lt_of_boundary D m hm K s bs q r ?_⟩
  rw [hr]
  exact hx

/-- A dimension bound on ALL whole stabilizers implies closedness. The bound is EXPLICIT. -/
theorem quotientFieldFlagOrbit_closed_of_stabilizer_bound
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hb : ∀ r : L.quotientFieldFlagClass D m hm K s (X := SpecPoint),
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs r).left ≤
        topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left) :
    IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) := by
  by_contra hn
  obtain ⟨r,hr⟩ := L.quotientFieldFlagOrbit_nonclosed_larger_stabilizer D m hm K s bs q hn
  exact (not_lt_of_ge (hb r)) hr

/-- If the same chosen Borel orbit is nonclosed, a whole flag stabilizer has larger dimension.
This does not turn IsMaximal into a maximum or reduce that receiving stabilizer. -/
theorem quotientFieldBorelFlag_nonclosed_larger_stabilizer
    (bs0 : ∀ t : Fin ((L.quotientFieldBorelChevalleyFlag D m hm K)).length, Basis
      ((Fin (Module.finrank K (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))) ⊕
        (Fin (Module.finrank K (complement (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K)) :
    let s0 := L.quotientFieldBorelChevalleyFlag D m hm K
    let q0 := L.quotientFieldFlagBaseClass D m hm K s0 bs0
      (L.quotientFieldBorelFlag_ordered D m hm K)
    ¬ IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s0 bs0 false q0).left) →
    ∃ r : L.quotientFieldFlagClass D m hm K s0 (X := SpecPoint),
      topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left <
        topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s0 bs0 r).left := by
  dsimp only
  intro hn
  obtain ⟨r,hr⟩ := L.quotientFieldFlagOrbit_nonclosed_larger_stabilizer D m hm K
    (L.quotientFieldBorelChevalleyFlag D m hm K) bs0
    (L.quotientFieldFlagBaseClass D m hm K _ bs0
      (L.quotientFieldBorelFlag_ordered D m hm K)) hn
  let e := (Over.forget _).mapIso (L.quotientFieldBorelFlagHStabilizerIso D m hm K bs0)
  have he := e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom
  change topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left =
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K))).left at he
  exact ⟨r,he.trans_lt hr⟩

end LocalDensityMass.BasedLattice
