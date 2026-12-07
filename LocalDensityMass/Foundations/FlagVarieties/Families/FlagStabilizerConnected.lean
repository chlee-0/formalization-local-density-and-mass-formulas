import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitBoundaryComparison
import LocalDensityMass.Foundations.GroupSchemes.ReducedIdentityFactor

/-! The reduced identity component of each whole flag stabilizer.
Geometry and dimension are unconditional. Candidate status retains a solvable-series premise. No dimension maximum follows from IsMaximal. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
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
  quotientFieldFlagStabilizerGroup quotientFieldFlagStabilizer_group






/-- Reduced identity component of the same whole stabilizer fibre. -/
abbrev quotientFieldFlagStabilizerConnectedObject
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) := by
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).2
  exact SolvableConnectedComponent.object
    (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)

/-- Group structure on this component, not on a replacement stabilizer. -/
def quotientFieldFlagStabilizerConnectedGroup
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    GrpObj (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q) := by
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).2
  exact SolvableConnectedComponent.groupObject _
attribute [local instance] quotientFieldFlagStabilizerConnectedGroup

/-- Whole inclusion into the original, possibly nonreduced fibre. -/
def quotientFieldFlagStabilizerConnectedToWhole
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q ⟶
      L.quotientFieldFlagStabilizerFibre D m hm K s bs q := by
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).2
  exact SolvableConnectedComponent.inclusion _

/-- Composite into same H, retaining both inclusions. -/
def quotientFieldFlagStabilizerConnectedInclusion
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q ⟶
      L.quotientFieldAmbientConnectedObject D m hm K :=
  L.quotientFieldFlagStabilizerConnectedToWhole D m hm K s bs q ≫
    L.quotientFieldFlagStabilizerInclusion D m hm K s bs q

/-- Both whole inclusions are closed group maps. -/
theorem quotientFieldFlagStabilizerConnectedToWhole_geometry
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsMonHom (L.quotientFieldFlagStabilizerConnectedToWhole D m hm K s bs q) ∧
    IsClosedImmersion (L.quotientFieldFlagStabilizerConnectedToWhole D m hm K s bs q).left := by
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).2
  exact ⟨SolvableConnectedComponent.inclusion_isMonHom _, SolvableConnectedComponent.inclusion_closed _⟩

/-- The component is a closed subgroup of same H. -/
theorem quotientFieldFlagStabilizerConnectedInclusion_geometry
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsMonHom (L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q) ∧
    IsClosedImmersion (L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q).left := by
  letI := (L.quotientFieldFlagStabilizerConnectedToWhole_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizerConnectedToWhole_geometry D m hm K s bs q).2
  letI := L.quotientFieldFlagStabilizer_closed D m hm K s bs q
  constructor
  · exact inferInstanceAs (IsMonHom (_ ≫ _))
  · exact inferInstanceAs (IsClosedImmersion (_ ≫ _))

/-- Smoothness and connectedness are confined to the reduced component. -/
theorem quotientFieldFlagStabilizerConnected_geometry
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsAffine (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q).left ∧
    LocallyOfFiniteType (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q).hom ∧
    IsReduced (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q).left ∧
    Smooth (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q).hom ∧
    ConnectedSpace (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q).left := by
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).2
  have h := SolvableConnectedComponent.geometry
    (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,SolvableConnectedComponent.connected _⟩

/-- The dimension is that of the whole stabilizer, before any reduction. -/
theorem quotientFieldFlagStabilizerConnected_dimension
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    topologicalKrullDim (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q).left =
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left := by
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).2
  exact SolvableConnectedComponent.dimension _

/-- Connected reduced group maps lift exactly when the whole flag is fixed.
The restrictions apply to the group here, not to arbitrary Scheme tests. -/
theorem quotientFieldFlagStabilizerConnected_lift_iff
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (X : Over (NaiveOrthogonal.Base (A := K))) [GrpObj X]
    [IsReduced X.left] [ConnectedSpace X.left]
    (f : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) [IsMonHom f] :
    (∃! a : X ⟶ L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q,
      a ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q = f) ↔
    f ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      toUnit X ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).2
  letI := L.quotientFieldFlagStabilizer_mono D m hm K s bs q
  letI := (L.quotientFieldFlagStabilizerConnectedInclusion_geometry D m hm K s bs q).2
  letI : Mono (L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q) :=
    Over.mono_of_mono_left _
  rw [← L.quotientFieldFlagStabilizer_lift_iff D m hm K s bs q f]
  constructor
  · rintro ⟨a,ha,_⟩
    refine ⟨a ≫ L.quotientFieldFlagStabilizerConnectedToWhole D m hm K s bs q,ha,?_⟩
    intro b hb
    exact (cancel_mono (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q)).mp
      (hb.trans ha.symm)
  · rintro ⟨a,ha,_⟩
    letI : IsMonHom a := GroupSchemeKernel.factor_isMonHom
      (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q) f a ha
    let b := ReducedIdentityFactor.factor
      (L.quotientFieldFlagStabilizerFibre D m hm K s bs q) a
    have hb : b ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q = f := by
      rw [quotientFieldFlagStabilizerConnectedInclusion,← Category.assoc]
      exact (congrArg (fun z => z ≫ L.quotientFieldFlagStabilizerInclusion D m hm K s bs q)
        (ReducedIdentityFactor.factor_triangle _ a)).trans ha
    refine ⟨b,hb,?_⟩
    intro c hc
    exact (cancel_mono (L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q)).mp
      (hc.trans hb.symm)

/-- Candidate assembly retains the missing solvable-series premise explicitly. -/
def quotientFieldFlagStabilizerConnectedCandidate
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hsol : BorelSubgroup.HasSolvableSeries
      (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q)) :
    BorelSubgroup.Candidate (L.quotientFieldAmbientConnectedObject D m hm K) := by
  have h := L.quotientFieldFlagStabilizerConnected_geometry D m hm K s bs q
  have hi := L.quotientFieldFlagStabilizerConnectedInclusion_geometry D m hm K s bs q
  exact ⟨_,L.quotientFieldFlagStabilizerConnectedGroup D m hm K s bs q,
    L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q,
    hi.1,hi.2,h.1,h.2.2.2.1,h.2.2.2.2,hsol⟩

/-- The candidate retains the composite inclusion. -/
theorem quotientFieldFlagStabilizerConnectedCandidate_triangle
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hsol : BorelSubgroup.HasSolvableSeries
      (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q)) :
    (L.quotientFieldFlagStabilizerConnectedCandidate D m hm K s bs q hsol).inclusion =
      L.quotientFieldFlagStabilizerConnectedToWhole D m hm K s bs q ≫
        L.quotientFieldFlagStabilizerInclusion D m hm K s bs q := rfl

/-- Candidate assembly does not change the whole stabilizer dimension. -/
theorem quotientFieldFlagStabilizerConnectedCandidate_dimension
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hsol : BorelSubgroup.HasSolvableSeries
      (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q)) :
    topologicalKrullDim (L.quotientFieldFlagStabilizerConnectedCandidate D m hm K s bs q hsol).object.left =
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left :=
  L.quotientFieldFlagStabilizerConnected_dimension D m hm K s bs q

/-- Boundary membership gives larger dimension in the same reduced components. -/
theorem quotientFieldFlagStabilizerConnected_dimension_lt_of_boundary
    (q r : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hr : (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r).val ∈
      closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) \
        Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) :
    topologicalKrullDim (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q).left <
      topologicalKrullDim (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs r).left := by
  rw [L.quotientFieldFlagStabilizerConnected_dimension D m hm K s bs q,
    L.quotientFieldFlagStabilizerConnected_dimension D m hm K s bs r]
  exact L.quotientFieldFlagStabilizer_dimension_lt_of_boundary D m hm K s bs q r hr

/-- Nonclosedness at the same chosen Borel supplies a larger smooth connected subgroup.
No solvability of that subgroup, inclusion of the Borel, or contradiction to IsMaximal is asserted. -/
theorem quotientFieldBorelFlag_nonclosed_larger_connected_stabilizer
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
        topologicalKrullDim (L.quotientFieldFlagStabilizerConnectedObject D m hm K s0 bs0 r).left := by
  dsimp only
  intro hn
  obtain ⟨r,hr⟩ := L.quotientFieldBorelFlag_nonclosed_larger_stabilizer D m hm K bs0 hn
  refine ⟨r,?_⟩
  rw [L.quotientFieldFlagStabilizerConnected_dimension D m hm K _ bs0 r]
  exact hr


/-- Whole fixedness and a series supply the missing inclusion comparison.
The same chosen Borel is isomorphic to this component, with both triangles. -/
theorem quotientFieldBorelFlag_connected_stabilizer_iso_of_fixed
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hsol : BorelSubgroup.HasSolvableSeries
      (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q))
    (hfix : (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ≫
      L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      toUnit _ ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q) :
    ∃ e : (L.quotientFieldBorel D m hm K).object ≅
      L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q,
      e.hom ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q =
        (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ∧
      e.inv ≫ (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion =
        L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q ∧
      IsMonHom e.hom ∧ IsMonHom e.inv := by
  let B := L.quotientFieldBorelInAmbientConnected D m hm K
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  letI := BorelSubgroup.integral (L.quotientFieldAmbientConnectedObject D m hm K) B
  obtain ⟨f,hf,_⟩ := (L.quotientFieldFlagStabilizerConnected_lift_iff D m hm K s bs q
    B.object B.inclusion).mpr hfix
  let M := L.quotientFieldFlagStabilizerConnectedCandidate D m hm K s bs q hsol
  obtain ⟨g,hgg,hg,hfg,hgf⟩ := L.quotientFieldBorelInAmbientConnected_maximal D m hm K M f hf
  letI := (L.quotientFieldFlagStabilizerConnectedInclusion_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizerConnectedInclusion_geometry D m hm K s bs q).2
  letI : Mono (L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q) :=
    Over.mono_of_mono_left _
  have hfgp : IsMonHom f := GroupSchemeKernel.factor_isMonHom
    (L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q) B.inclusion f hf
  exact ⟨⟨f,g,hfg,hgf⟩,hf,hg,hfgp,hgg⟩

/-- This reverse comparison uses whole fixedness and solvability,
not a dimension maximum inferred from inclusion maximality. -/
theorem quotientFieldBorelFlag_stabilizer_dimension_eq_of_fixed
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hsol : BorelSubgroup.HasSolvableSeries
      (L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q))
    (hfix : (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ≫
      L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      toUnit _ ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q) :
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left =
      topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left := by
  obtain ⟨e,_⟩ := L.quotientFieldBorelFlag_connected_stabilizer_iso_of_fixed D m hm K s bs q hsol hfix
  have he := e.hom.left.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom.left
  exact (L.quotientFieldFlagStabilizerConnected_dimension D m hm K s bs q).symm.trans he.symm

end LocalDensityMass.BasedLattice
