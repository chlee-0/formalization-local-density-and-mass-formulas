import LocalDensityMass.Foundations.FlagVarieties.Families.FlagStabilizerSeries

/-! An auxiliary orbit with maximum whole stabilizer dimension in the
same represented flag space. This choice does not replace the chosen Borel. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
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
open SubspaceGraphChart
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group
  quotientFieldFlagStabilizerConnectedGroup
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (finrank K (s.get t))) ⊕ (Fin (finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))

/-- Finite dimensions choose a maximum whole stabilizer. Boundary growth
proves that this same class has closed whole orbit range. No completeness is assumed. -/
theorem quotientFieldFlag_exists_closed_maximum_stabilizer
    (q0 : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint),
      IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) ∧
      ∀ r : L.quotientFieldFlagClass D m hm K s (X := SpecPoint),
        topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs r).left ≤
          topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left := by
  classical
  obtain ⟨h,o0,t0,hh,ho0,ht0,ha0⟩ := L.quotientFieldFlagOrbit_nat_dimensions D m hm K s bs q0
  let f := fun q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint) =>
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left
  have hb (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
      ∃ t : ℕ, f q = (t : WithBot ENat) ∧ t ≤ h := by
    obtain ⟨h',o,t,hh',ho,ht,ha⟩ := L.quotientFieldFlagOrbit_nat_dimensions D m hm K s bs q
    have he : h = h' := by exact_mod_cast hh.symm.trans hh'
    exact ⟨t,ht,by omega⟩
  let ds := (Finset.range (h+1)).filter (fun t : ℕ => ∃ q, f q = (t : WithBot ENat))
  have hds : ds.Nonempty := by
    obtain ⟨t,ht,hth⟩ := hb q0
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hth),⟨q0,ht⟩⟩⟩
  obtain ⟨q,hq⟩ := (Finset.mem_filter.mp (Finset.max'_mem ds hds)).2
  have hmax (r : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) : f r ≤ f q := by
    obtain ⟨t,ht,hth⟩ := hb r
    have hm : t ∈ ds := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hth),⟨r,ht⟩⟩
    rw [ht,hq]
    exact_mod_cast Finset.le_max' ds t hm
  exact ⟨q,L.quotientFieldFlagOrbit_closed_of_stabilizer_bound D m hm K s bs q hmax,hmax⟩

/-- A represented point on a CLOSED whole orbit has at least that orbit's whole
stabilizer dimension. Constructibility detects the entire receiving image. -/
theorem quotientFieldFlagStabilizer_dimension_ge_of_closed_orbit_member
    (q r : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hc : IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left))
    (hr : (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r).val ∈
      Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) :
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left ≤
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs r).left := by
  letI := L.quotientFieldFiniteFlag_noetherianSpace D m hm K s
  letI := L.quotientFieldFiniteFlag_jacobsonSpace D m hm K s
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  obtain ⟨u,hu⟩ := (L.quotientFieldFlagClosedOrbitMap_image_iff_orbit D m hm K s bs q r).mp hr
  have hsub : Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false r).left ⊆
      Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left := by
    apply BoundaryOrbitDimension.subset_of_closedPoints _ _
      (L.quotientFieldFlagClosedOrbitMap_constructible D m hm K s bs false r) hc
    intro x hx hxc
    let z : closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left := ⟨x,hxc⟩
    have hz : z ∈ MulAction.orbit (SpecPoint ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
        (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r) := by
      rw [L.quotientFieldFlagClosedOrbitMap_closed_preimage]
      exact hx
    obtain ⟨g,hg⟩ := hz
    have hzq : z ∈ MulAction.orbit (SpecPoint ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
        (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q) := by
      refine ⟨g*u,?_⟩
      change (g*u) • (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q) = z
      change u • (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q) = _ at hu
      change g • (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r) = z at hg
      rw [mul_smul,hu,hg]
    rw [L.quotientFieldFlagClosedOrbitMap_closed_preimage] at hzq
    exact hzq
  let i := L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs r
  let j := L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q
  letI : IsImmersion i.left := L.quotientFieldFlagOrbitScheme_immersion D m hm K s bs r
  letI : IsImmersion j.left := L.quotientFieldFlagOrbitScheme_immersion D m hm K s bs q
  have hd : topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs r).left ≤
      topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left := by
    apply BoundaryOrbitDimension.le_of_ranges i.left j.left i.left.isEmbedding j.left.isEmbedding
    change Set.range (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs r).left ⊆
      Set.range (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q).left
    rw [L.quotientFieldFlagOrbitScheme_range,L.quotientFieldFlagOrbitScheme_range]
    exact hsub
  obtain ⟨h,o,t,hh,ho,ht,ha⟩ := L.quotientFieldFlagOrbit_nat_dimensions D m hm K s bs q
  obtain ⟨h',o',t',hh',ho',ht',ha'⟩ := L.quotientFieldFlagOrbit_nat_dimensions D m hm K s bs r
  have he : h = h' := by exact_mod_cast hh.symm.trans hh'
  rw [ho,ho'] at hd
  have hod : o' ≤ o := by exact_mod_cast hd
  rw [ht,ht']
  have htd : t ≤ t' := by omega
  exact_mod_cast htd

variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length, Basis
    ((Fin (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))) ⊕
      (Fin (finrank K (complement ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))

/-- An auxiliary represented class in the same chosen-Borel profile. The chosen Borel and its base-class are unchanged. -/
def quotientFieldBorelProfileFlagMaximumClass :
    L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint) :=
  (L.quotientFieldFlag_exists_closed_maximum_stabilizer D m hm K _ bs0
    (L.quotientFieldFlagBaseClass D m hm K _ bs0
      (L.quotientFieldBorelFlag_ordered D m hm K))).choose

/-- Every whole stabilizer in the same profile is bounded by this class. -/
theorem quotientFieldBorelProfileFlagMaximumClass_bound
    (r : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint)) :
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K _ bs0 r).left ≤
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K _ bs0
        (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).left :=
  (L.quotientFieldFlag_exists_closed_maximum_stabilizer D m hm K _ bs0
    (L.quotientFieldFlagBaseClass D m hm K _ bs0
      (L.quotientFieldBorelFlag_ordered D m hm K))).choose_spec.2 r

/-- The entire orbit of the selected class is closed in the same flag Scheme. -/
theorem quotientFieldBorelProfileFlagMaximumClass_closed :
    IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K _ bs0 false
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).left) :=
  (L.quotientFieldFlag_exists_closed_maximum_stabilizer D m hm K _ bs0
    (L.quotientFieldFlagBaseClass D m hm K _ bs0
      (L.quotientFieldBorelFlag_ordered D m hm K))).choose_spec.1

/-- This maximum is the dimension of a smooth connected solvable candidate
in same H. This bounds represented flag stabilizers, not all candidates in H. -/
theorem quotientFieldBorelProfileFlagMaximumClass_candidate_bound
    (r : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint)) :
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K _ bs0 r).left ≤
      topologicalKrullDim (L.quotientFieldBorelProfileFlagStabilizerCandidate D m hm K bs0
        (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).object.left := by
  rw [L.quotientFieldBorelProfileFlagStabilizerCandidate_dimension]
  exact L.quotientFieldBorelProfileFlagMaximumClass_bound D m hm K bs0 r

/-- The same originally chosen Borel is bounded by the auxiliary whole stabilizer. -/
theorem quotientFieldBorel_dimension_le_profile_maximum :
    topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left ≤
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K _ bs0
        (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).left := by
  let e := (Over.forget _).mapIso (L.quotientFieldBorelFlagHStabilizerIso D m hm K bs0)
  have he := e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom
  exact he.trans_le (L.quotientFieldBorelProfileFlagMaximumClass_bound D m hm K bs0 _)

/-- A precise conditional reduction: whole fixedness at a point of this closed orbit supplies
the reverse bound and closedness at the same chosen Borel flag.
Existence of a whole fixed point on this orbit is not asserted. -/
theorem quotientFieldBorelFlag_bound_and_closed_of_fixed_maximum
    (r : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint))
    (hr : (L.quotientFieldFlagClosedPointEquiv D m hm K _ bs0 r).val ∈
      Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K _ bs0 false
        (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).left)
    (hfix : (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ≫
      L.quotientFieldFlagClosedOrbitMap D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 false
        r =
      toUnit _ ≫ L.quotientFieldFlagClassEquiv D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0
        r) :
    (∀ r : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint),
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K _ bs0 r).left ≤
        topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left) ∧
    IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K _ bs0 false
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K))).left) := by
  have he := L.quotientFieldBorelProfileFlag_stabilizer_dimension_eq_of_fixed D m hm K bs0
    r hfix
  have hge := L.quotientFieldFlagStabilizer_dimension_ge_of_closed_orbit_member D m hm K _ bs0
    (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0) r
    (L.quotientFieldBorelProfileFlagMaximumClass_closed D m hm K bs0) hr
  have hb (r : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint)) :=
    (L.quotientFieldBorelProfileFlagMaximumClass_bound D m hm K bs0 r).trans (hge.trans_eq he)
  refine ⟨hb,?_⟩
  let e := (Over.forget _).mapIso (L.quotientFieldBorelFlagHStabilizerIso D m hm K bs0)
  have he0 := e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom
  apply L.quotientFieldFlagOrbit_closed_of_stabilizer_bound D m hm K _ bs0
  intro r
  exact (hb r).trans_eq he0

end LocalDensityMass.BasedLattice
