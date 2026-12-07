import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagMaximumOrbit

/-! Rational fixedness promotes to whole fixedness using reducedness
on the source only. No whole stabilizer is reduced or replaced. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineClosedSubgroupCoordinates
attribute [local instance] Over.cartesianMonoidalCategory
open AffineEtaleReduction
variable {k : Type u} [Field k] [IsAlgClosed k]
  {N G X : Over (NaiveOrthogonal.Base (A := k))}
  [IsAffine N.left] [IsAffine G.left] [IsAffine X.left]
  [LocallyOfFiniteType X.hom] [IsReduced X.left]
  (j : N ⟶ G) [IsClosedImmersion j.left] (f : X ⟶ G)

/-- Rational lifts kill the whole defining ideal on a reduced finite-type source.
The receiving closed subscheme N need not be reduced, smooth or a group. -/
theorem ker_le_of_rational_lifts
    (h : ∀ p : affine (A := k) k ⟶ X,
      ∃ q : affine (A := k) k ⟶ N, q ≫ j = p ≫ f) :
    RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom ≤
      RingHom.ker (NaiveOrthogonal.globalPullback f).toRingHom := by
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing X) := ComponentAffine.globalFiniteType X
  letI : Mono j := Over.mono_of_mono_left _
  intro x hx
  apply IsNilpotent.eq_zero
  apply ComponentGeometricPoint.nilpotent_of_all_points_zero (K := k)
  intro ε
  let p := affineMap ε ≫ (ComponentAffine.globalIso X).inv
  obtain ⟨q,hq⟩ := h p
  have hk := ((point_factor_iff j (affine (A := k) k) (p ≫ f)).mpr
    ⟨q,hq,fun b hb => (cancel_mono j).mp (hb.trans hq.symm)⟩) hx
  have he : coordinates (NaiveOrthogonal.globalRing G) ((p ≫ f) ≫ (ComponentAffine.globalIso G).hom) =
      ε.comp (NaiveOrthogonal.globalPullback f) := by
    simp only [p,Category.assoc]
    rw [← AffineFieldFlat.coordinate_expression,← affineMap_comp,coordinates_affineMap]
  have hz := congrArg (NaiveOrthogonal.affineGlobalEquiv (A := k) k) hk
  have hz' : ((NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom.comp
      (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) (affine (A := k) k)
        ((p ≫ f) ≫ (ComponentAffine.globalIso G).hom))) x = 0 := by
    exact hz.trans (map_zero _)
  rw [SchemeLinear.affine_field_coordinates,he] at hz'
  exact hz'

/-- A unique whole factor, not a factor through the reduction of N. -/
theorem unique_factor_of_rational_lifts
    (h : ∀ p : affine (A := k) k ⟶ X,
      ∃ q : affine (A := k) k ⟶ N, q ≫ j = p ≫ f) :
    ∃! a : X ⟶ N, a ≫ j = f := by
  apply (point_factor_iff j X f).mp
  rw [RepresentationProjectiveCharts.globalIso_coordinates]
  exact ker_le_of_rational_lifts j f h

end LocalDensityMass.AffineClosedSubgroupCoordinates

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

variable {X : Over (NaiveOrthogonal.Base (A := K))}
  [IsAffine X.left] [LocallyOfFiniteType X.hom] [IsReduced X.left]

/-- For a reduced finite-type affine source, rational tests detect whole
fixedness through the same whole stabilizer. X need not be connected or a group. -/
theorem quotientFieldFlag_whole_fixed_iff_rational
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (f : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    f ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      toUnit X ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q ↔
    ∀ a : SpecPoint ⟶ X,
      (a ≫ f) ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
        L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  constructor
  · intro h a
    have he := congrArg (fun z => a ≫ z) h
    have ha : a ≫ toUnit X = 𝟙 SpecPoint := Subsingleton.elim _ _
    simpa only [← Category.assoc,ha,Category.id_comp] using he
  · intro h
    letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
    letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
    letI := L.quotientFieldFlagStabilizer_closed D m hm K s bs q
    apply (L.quotientFieldFlagStabilizer_lift_iff D m hm K s bs q f).mp
    apply AffineClosedSubgroupCoordinates.unique_factor_of_rational_lifts
    intro p
    let e := ConnectedOpenGroupImage.baseIso (k := K)
    have ht : e.hom = toUnit (AffineEtaleReduction.affine (A := K) K) := Subsingleton.elim _ _
    have he := congrArg (fun z => e.hom ≫ z) (h (e.inv ≫ p))
    have hp : (p ≫ f) ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
        toUnit (AffineEtaleReduction.affine (A := K) K) ≫
          L.quotientFieldFlagClassEquiv D m hm K s bs q := by
      simp only [Category.assoc,Iso.hom_inv_id_assoc] at he
      rw [ht] at he
      exact he
    obtain ⟨a,ha,_⟩ := (L.quotientFieldFlagStabilizer_lift_iff D m hm K s bs q (p ≫ f)).mpr hp
    exact ⟨a,ha⟩

/-- The same correct CLOSED-point operator detects whole fixedness on that source.
This is a reduced-source promotion, not a declaration that every Scheme point is closed. -/
theorem quotientFieldFlag_whole_fixed_iff_closed_point_fixed
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (f : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    f ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      toUnit X ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q ↔
    ∀ a : SpecPoint ⟶ X,
      L.quotientFieldFlagClosedTransform D m hm K s bs false (a ≫ f)
        (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q) =
          L.quotientFieldFlagClosedPointEquiv D m hm K s bs q := by
  rw [L.quotientFieldFlag_whole_fixed_iff_rational D m hm K s bs q f]
  constructor
  · intro h a
    have he := h a
    rw [L.quotientFieldFlagClosedOrbitMap_tests] at he
    rw [L.quotientFieldFlagClosedTransform_class]
    exact congrArg (L.quotientFieldFlagClosedPointEquiv D m hm K s bs)
      ((L.quotientFieldFlagClassEquiv D m hm K s bs).injective he)
  · intro h a
    have he := h a
    rw [L.quotientFieldFlagClosedTransform_class] at he
    rw [L.quotientFieldFlagClosedOrbitMap_tests]
    exact congrArg (L.quotientFieldFlagClassEquiv D m hm K s bs)
      ((L.quotientFieldFlagClosedPointEquiv D m hm K s bs).injective he)

/-- The same chosen Borel supplies its reduced finite-type source geometry.
Only rational fixedness remains to be proved at the receiving flag. -/
theorem quotientFieldBorelFlag_whole_fixed_iff_closed_point_fixed
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ≫
      L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      toUnit _ ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q ↔
    ∀ a : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object,
      L.quotientFieldFlagClosedTransform D m hm K s bs false
        (a ≫ (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion)
        (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q) =
          L.quotientFieldFlagClosedPointEquiv D m hm K s bs q := by
  let B := L.quotientFieldBorelInAmbientConnected D m hm K
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  letI := BorelSubgroup.integral (L.quotientFieldAmbientConnectedObject D m hm K) B
  exact L.quotientFieldFlag_whole_fixed_iff_closed_point_fixed D m hm K s bs q B.inclusion

variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length, Basis
    ((Fin (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))) ⊕
      (Fin (finrank K (complement ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))

/-- An ordinary rational fixed point now gives the same-Borel group Iso.
The fixed-point premise hfp is explicit. Its existence is not asserted. -/
theorem quotientFieldBorelProfileFlag_connected_stabilizer_iso_of_rational_fixed
    (q : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint))
    (hfp : ∀ a : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object,
      L.quotientFieldFlagClosedTransform D m hm K _ bs0 false
        (a ≫ (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion)
        (L.quotientFieldFlagClosedPointEquiv D m hm K _ bs0 q) =
          L.quotientFieldFlagClosedPointEquiv D m hm K _ bs0 q) :
    ∃ e : (L.quotientFieldBorel D m hm K).object ≅
      L.quotientFieldFlagStabilizerConnectedObject D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 q,
      e.hom ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 q =
        (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ∧
      e.inv ≫ (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion =
        L.quotientFieldFlagStabilizerConnectedInclusion D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 q ∧
      IsMonHom e.hom ∧ IsMonHom e.inv := by
  exact L.quotientFieldBorelProfileFlag_connected_stabilizer_iso_of_fixed D m hm K bs0 q
    ((L.quotientFieldBorelFlag_whole_fixed_iff_closed_point_fixed D m hm K _ bs0 q).mpr hfp)

/-- Orbit membership and ordinary B(K)-fixedness suffice for the same
chosen Borel reverse flag-stabilizer bound and chosen closed orbit. Both remain premises. -/
theorem quotientFieldBorelFlag_bound_and_closed_of_rational_fixed_maximum
    (r : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint))
    (hr : (L.quotientFieldFlagClosedPointEquiv D m hm K _ bs0 r).val ∈
      Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K _ bs0 false
        (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).left)
    (hfp : ∀ a : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object,
      L.quotientFieldFlagClosedTransform D m hm K _ bs0 false
        (a ≫ (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion)
        (L.quotientFieldFlagClosedPointEquiv D m hm K _ bs0 r) =
          L.quotientFieldFlagClosedPointEquiv D m hm K _ bs0 r) :
    (∀ r : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint),
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K _ bs0 r).left ≤
        topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left) ∧
    IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K _ bs0 false
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K))).left) := by
  exact L.quotientFieldBorelFlag_bound_and_closed_of_fixed_maximum D m hm K bs0 r hr
    ((L.quotientFieldBorelFlag_whole_fixed_iff_closed_point_fixed D m hm K _ bs0 r).mpr hfp)

end LocalDensityMass.BasedLattice
