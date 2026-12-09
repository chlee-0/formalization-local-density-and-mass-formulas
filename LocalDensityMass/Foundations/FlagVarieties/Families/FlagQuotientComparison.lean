import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitGlobalQuotient
import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertInvariantSlice

/-! The quotient projection compared with the same flag Scheme.
No quotient object is replaced, and no arbitrary Scheme lift is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Topology
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.QuotientFlagComparison
variable {C : Type u} [Category C] [HasPullbacks C]
  {E X Z : C} (p : E ⟶ X) (f : X ⟶ Z)

/-- Epimorphic base changes of p detect a whole monomorphic factor.
The proof uses two pullbacks, not global lifts of arbitrary tests. -/
theorem mono_of_fibres
    (hep : ∀ {T : C} (a : T ⟶ X), Epi (pullback.snd p a))
    (hfib : ∀ (T : C) (x y : T ⟶ E),
      (x ≫ p) ≫ f = (y ≫ p) ≫ f → x ≫ p = y ≫ p) : Mono f := by
  constructor
  intro T a b hab
  let U := pullback p a
  let e : U ⟶ T := pullback.snd p a
  let V := pullback p (e ≫ b)
  let d : V ⟶ U := pullback.snd p (e ≫ b)
  let x : V ⟶ E := d ≫ pullback.fst p a
  let y : V ⟶ E := pullback.fst p (e ≫ b)
  let : Epi e := hep a
  let : Epi d := hep (e ≫ b)
  have hx : x ≫ p = d ≫ e ≫ a := by
    change (d ≫ pullback.fst p a) ≫ p = d ≫ e ≫ a
    rw [Category.assoc,pullback.condition,← Category.assoc]
  have hy : y ≫ p = d ≫ e ≫ b := by
    exact pullback.condition
  have hxy : x ≫ p = y ≫ p := hfib V x y (by
    rw [hx,hy,Category.assoc,Category.assoc,Category.assoc,Category.assoc,hab])
  apply (cancel_epi e).mp
  apply (cancel_epi d).mp
  exact hx.symm.trans (hxy.trans hy)
end LocalDensityMass.QuotientFlagComparison

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
open SubspaceGraphChart SchubertChartIndex
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group



local notation "E" => L.quotientFieldIncidenceGroup D m hm K
local notation "B" => L.quotientFieldBorel D m hm K
local notation "s0" => L.quotientFieldBorelChevalleyFlag D m hm K
local notation "hs0" => L.quotientFieldBorelFlag_ordered D m hm K
local notation "Z0" => L.quotientFieldFiniteFlagSpace D m hm K s0
local notation "Q0" => L.quotientFieldBorelOrbitGluedOver D m hm K
local notation "p0" => L.quotientFieldBorelOrbitGlobalMapOver D m hm K
local notation "o0" => L.quotientFieldFiniteFlagOrbitMap D m hm K s0 hs0 false
local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
  L.quotientFieldGraphInputBasis D m hm K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))
include bs0

/-- The same whole Borel inclusion is exactly the zero-flag stabilizer on every Scheme. -/
theorem quotientFieldBorelFlagOrbit_stabilizer_iff
    (T : Over (NaiveOrthogonal.Base (A := K))) (g : T ⟶ E) :
    (∃! b : T ⟶ (B).object, b ≫ (B).inclusion = g) ↔
      g ≫ o0 = L.quotientFieldFiniteFlagBasepoint D m hm K s0 hs0 T :=
  (L.quotientFieldBorelFlagFamily_lift_iff D m hm K bs0 g).trans
    (L.quotientFieldFlagOrbitFamily_same_iff D m hm K s0 bs0 hs0 false g)

omit bs0 in
/-- Multiplication retains the full E orbit map on every Scheme. -/
theorem quotientFieldBorelFlagOrbit_mul_tests
    (T : Over (NaiveOrthogonal.Base (A := K))) (x y : T ⟶ E) :
    lift x (y ≫ o0) ≫ L.quotientFieldFiniteFlagTransform D m hm K s0 false = (x*y) ≫ o0 := by
  rw [L.quotientFieldFiniteFlagOrbitMap_tests,
    L.quotientFieldFiniteFlagTransform_ordered_mul,
    L.quotientFieldFiniteFlagOrbitMap_tests]
  rfl

omit bs0 in
/-- The unit maps to the same whole base flag. -/
theorem quotientFieldBorelFlagOrbit_one
    (T : Over (NaiveOrthogonal.Base (A := K))) :
    (1 : T ⟶ E) ≫ o0 = L.quotientFieldFiniteFlagBasepoint D m hm K s0 hs0 T := by
  rw [L.quotientFieldFiniteFlagOrbitMap_tests]
  exact L.quotientFieldFiniteFlagTransform_one D m hm K s0 false T _

omit bs0 in
/-- The inverse difference detects the entire full E orbit kernel pair. -/
theorem quotientFieldBorelFlagOrbit_difference_iff
    (T : Over (NaiveOrthogonal.Base (A := K))) (x y : T ⟶ E) :
    x ≫ o0 = y ≫ o0 ↔
      (x⁻¹*y) ≫ o0 = L.quotientFieldFiniteFlagBasepoint D m hm K s0 hs0 T := by
  constructor
  · intro h
    rw [← L.quotientFieldBorelFlagOrbit_mul_tests D m hm K T x⁻¹ y,← h,
      L.quotientFieldBorelFlagOrbit_mul_tests D m hm K,inv_mul_cancel,L.quotientFieldBorelFlagOrbit_one D m hm K]
  · intro h
    have hh := congrArg (fun z => lift x z ≫ L.quotientFieldFiniteFlagTransform D m hm K s0 false) h
    rw [L.quotientFieldBorelFlagOrbit_mul_tests D m hm K,mul_inv_cancel_left] at hh
    exact (L.quotientFieldFiniteFlagOrbitMap_tests D m hm K s0 hs0 false T x).trans hh.symm

/-- The glued quotient and flag orbit have EXACTLY the same whole fibres. -/
theorem quotientFieldBorelQuotient_flag_fibres_iff
    (T : Over (NaiveOrthogonal.Base (A := K))) (x y : T ⟶ E) :
    x ≫ p0 = y ≫ p0 ↔ x ≫ o0 = y ≫ o0 :=
  (L.quotientFieldBorelOrbitGlobalMap_fibres_iff D m hm K T x y).trans
    ((L.quotientFieldBorelFlagOrbit_stabilizer_iff D m hm K bs0 T (x⁻¹*y)).trans
      (L.quotientFieldBorelFlagOrbit_difference_iff D m hm K T x y).symm)

/-- Whole flag orbit invariance under the Borel action. -/
theorem quotientFieldBorelFlagOrbit_right_invariant :
    RightInvariantAffine.action (B).inclusion ≫ o0 = fst E (B).object ≫ o0 := by
  apply (L.quotientFieldBorelQuotient_flag_fibres_iff D m hm K bs0 _ _ _).mp
  exact L.quotientFieldBorelOrbitGlobalMap_right_invariant D m hm K

/-- The quotient has a unique regular factor into same Z. -/
theorem quotientFieldBorelQuotientFlag_exists_unique :
    ∃! f : Q0 ⟶ Z0, p0 ≫ f = o0 :=
  L.quotientFieldBorelOrbitGlobalQuotient_exists_unique D m hm K o0
    (L.quotientFieldBorelFlagOrbit_right_invariant D m hm K bs0)

/-- Regular comparison from the glued quotient, not a replacement quotient. -/
def quotientFieldBorelQuotientFlagMap : Q0 ⟶ Z0 :=
  (L.quotientFieldBorelQuotientFlag_exists_unique D m hm K bs0).choose

/-- Triangle retains the entire quotient projection and orbit map. -/
theorem quotientFieldBorelQuotientFlagMap_triangle :
    p0 ≫ L.quotientFieldBorelQuotientFlagMap D m hm K bs0 = o0 :=
  (L.quotientFieldBorelQuotientFlag_exists_unique D m hm K bs0).choose_spec.1

/-- Faithfully flat quotient pullbacks give monomorphism on all Scheme tests.
No test is assumed reduced, affine, nonempty or globally liftable. -/
theorem quotientFieldBorelQuotientFlagMap_mono :
    Mono (L.quotientFieldBorelQuotientFlagMap D m hm K bs0) := by
  apply QuotientFlagComparison.mono_of_fibres p0
  · intro T a
    let := L.quotientFieldBorelOrbitGlobalBaseChangeMap_isRegularEpi D m hm K a
    infer_instance
  · intro T x y h
    apply (L.quotientFieldBorelQuotient_flag_fibres_iff D m hm K bs0 T x y).mpr
    simpa only [Category.assoc,L.quotientFieldBorelQuotientFlagMap_triangle] using h


local notation "q0" => L.quotientFieldFlagBaseClass D m hm K s0 bs0 hs0
local notation "O0" => L.quotientFieldFlagOrbitScheme D m hm K s0 bs0 q0
local notation "pi0" => L.quotientFieldFlagOrbitProjection D m hm K s0 bs0 q0
local notation "i0" => L.quotientFieldFlagOrbitSchemeInclusion D m hm K s0 bs0 q0
local notation "h0" => L.quotientFieldAmbientConnectedInclusion D m hm K

/-- The H orbit maps uniquely into the glued quotient.
Both quotient projections stay literal, and descent uses faithfully flat covers. -/
theorem quotientFieldBorelOrbitToQuotient_exists_unique :
    ∃! r : O0 ⟶ Q0, pi0 ≫ r = h0 ≫ p0 := by
  have hg := L.quotientFieldFlagOrbitProjection_fppf D m hm K s0 bs0 q0
  let := hg.1
  let := hg.2.1
  let := hg.2.2.1
  apply AffineCoverMorphismDescent.exists_unique_factor pi0 (h0 ≫ p0)
  intro T x y h
  apply (L.quotientFieldBorelQuotient_flag_fibres_iff D m hm K bs0 T (x ≫ h0) (y ≫ h0)).mpr
  have he := congrArg (fun a => a ≫ i0) h
  rw [Category.assoc,L.quotientFieldFlagOrbitProjection_inclusion,
    Category.assoc,L.quotientFieldFlagOrbitProjection_inclusion,
    L.quotientFieldFlagBaseClass_orbit] at he
  simpa only [Category.assoc] using he

/-- The whole orbit-to-quotient map, derived from the two projections. -/
def quotientFieldBorelOrbitToQuotient : O0 ⟶ Q0 :=
  (L.quotientFieldBorelOrbitToQuotient_exists_unique D m hm K bs0).choose

/-- Projection triangle into the quotient. -/
theorem quotientFieldBorelOrbitToQuotient_triangle :
    pi0 ≫ L.quotientFieldBorelOrbitToQuotient D m hm K bs0 = h0 ≫ p0 :=
  (L.quotientFieldBorelOrbitToQuotient_exists_unique D m hm K bs0).choose_spec.1

/-- Both maps agree whole in same Z, not only on field or underlying points. -/
theorem quotientFieldBorelOrbitToQuotient_flag_triangle :
    L.quotientFieldBorelOrbitToQuotient D m hm K bs0 ≫
      L.quotientFieldBorelQuotientFlagMap D m hm K bs0 = i0 := by
  let := (L.quotientFieldFlagOrbitProjection_effectiveEpi D m hm K s0 bs0 q0).1
  apply (cancel_epi pi0).mp
  rw [← Category.assoc,L.quotientFieldBorelOrbitToQuotient_triangle,
    Category.assoc,L.quotientFieldBorelQuotientFlagMap_triangle,
    ← L.quotientFieldFlagBaseClass_orbit,
    L.quotientFieldFlagOrbitProjection_inclusion]

/-- The orbit is exactly the pullback of the quotient
along its same orbit inclusion. No identification of all E with H is assumed. -/
def quotientFieldBorelOrbitQuotientPullbackIso :
    O0 ≅ pullback (L.quotientFieldBorelQuotientFlagMap D m hm K bs0) i0 where
  hom := pullback.lift (L.quotientFieldBorelOrbitToQuotient D m hm K bs0) (𝟙 _)
    ((L.quotientFieldBorelOrbitToQuotient_flag_triangle D m hm K bs0).trans (Category.id_comp _).symm)
  inv := pullback.snd _ _
  hom_inv_id := pullback.lift_snd _ _ _
  inv_hom_id := by
    let := L.quotientFieldBorelQuotientFlagMap_mono D m hm K bs0
    apply pullback.hom_ext
    · apply (cancel_mono (L.quotientFieldBorelQuotientFlagMap D m hm K bs0)).mp
      simp only [Category.assoc,pullback.lift_fst]
      rw [L.quotientFieldBorelOrbitToQuotient_flag_triangle,pullback.condition]
      simp only [Category.id_comp]
    · simp only [Category.assoc,pullback.lift_snd,Category.comp_id,Category.id_comp]

/-- Both regular arrows and both quotient/orbit projections of that whole Iso. -/
theorem quotientFieldBorelOrbitQuotientPullbackIso_projections :
    (L.quotientFieldBorelOrbitQuotientPullbackIso D m hm K bs0).hom ≫ pullback.fst _ _ =
      L.quotientFieldBorelOrbitToQuotient D m hm K bs0 ∧
    (L.quotientFieldBorelOrbitQuotientPullbackIso D m hm K bs0).hom ≫ pullback.snd _ _ = 𝟙 O0 ∧
    (L.quotientFieldBorelOrbitQuotientPullbackIso D m hm K bs0).inv ≫
      L.quotientFieldBorelOrbitToQuotient D m hm K bs0 = pullback.fst _ _ := by
  refine ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _,?_⟩
  let := L.quotientFieldBorelQuotientFlagMap_mono D m hm K bs0
  apply (cancel_mono (L.quotientFieldBorelQuotientFlagMap D m hm K bs0)).mp
  change (pullback.snd _ _ ≫ L.quotientFieldBorelOrbitToQuotient D m hm K bs0) ≫ _ = _
  rw [Category.assoc,L.quotientFieldBorelOrbitToQuotient_flag_triangle,pullback.condition]


/-- The same chosen orbit is proper; its closedness is supplied internally. -/
theorem quotientFieldBorelChosenOrbit_proper : IsProper (O0).hom :=
  L.quotientFieldFlagClosedOrbit_proper D m hm K s0 bs0 q0
    (L.quotientFieldBorelFlag_bound_and_closed D m hm K bs0).2

/-- The orbit embeds CLOSED in the quotient.
Only the comparison map's monomorphism supplies separatedness here. -/
theorem quotientFieldBorelOrbitToQuotient_closed :
    IsClosedImmersion (L.quotientFieldBorelOrbitToQuotient D m hm K bs0).left := by
  let := L.quotientFieldBorelQuotientFlagMap_mono D m hm K bs0
  have hi : IsClosedImmersion (i0).left := L.quotientFieldFlagOrbitScheme_closed D m hm K s0 bs0 q0
    (L.quotientFieldBorelFlag_bound_and_closed D m hm K bs0).2
  have hc : IsClosedImmersion ((L.quotientFieldBorelOrbitToQuotient D m hm K bs0).left ≫
      (L.quotientFieldBorelQuotientFlagMap D m hm K bs0).left) := by
    change IsClosedImmersion (L.quotientFieldBorelOrbitToQuotient D m hm K bs0 ≫
      L.quotientFieldBorelQuotientFlagMap D m hm K bs0).left
    rw [L.quotientFieldBorelOrbitToQuotient_flag_triangle]
    exact hi
  exact IsClosedImmersion.of_comp (L.quotientFieldBorelOrbitToQuotient D m hm K bs0).left
    (L.quotientFieldBorelQuotientFlagMap D m hm K bs0).left

/-- The pullback of the quotient over the chosen closed orbit is proper. -/
theorem quotientFieldBorelOrbitQuotientPullback_proper :
    IsProper (pullback (L.quotientFieldBorelQuotientFlagMap D m hm K bs0) i0).hom := by
  let := L.quotientFieldBorelChosenOrbit_proper D m hm K bs0
  let e := L.quotientFieldBorelOrbitQuotientPullbackIso D m hm K bs0
  have hp : IsProper (e.inv.left ≫ (O0).hom) := inferInstance
  rw [e.inv.w] at hp
  exact hp

/-- Every Scheme test retains both whole inverse equations, including empty and nonreduced tests. -/
theorem quotientFieldBorelOrbitQuotientPullback_tests
    (T : Over (NaiveOrthogonal.Base (A := K))) (x : T ⟶ O0)
    (y : T ⟶ pullback (L.quotientFieldBorelQuotientFlagMap D m hm K bs0) i0) :
    (x ≫ (L.quotientFieldBorelOrbitQuotientPullbackIso D m hm K bs0).hom) ≫
      (L.quotientFieldBorelOrbitQuotientPullbackIso D m hm K bs0).inv = x ∧
    (y ≫ (L.quotientFieldBorelOrbitQuotientPullbackIso D m hm K bs0).inv) ≫
      (L.quotientFieldBorelOrbitQuotientPullbackIso D m hm K bs0).hom = y :=
  ⟨by simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id],
    by simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩

end LocalDensityMass.BasedLattice
