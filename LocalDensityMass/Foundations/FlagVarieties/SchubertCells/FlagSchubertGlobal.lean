import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertOverlap
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagRationalAction

/-! Whole global rank loci from the same closed graph receivers.
No affine cells, Schubert filtration, invariant slice or fixed point is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
universe u
namespace LocalDensityMass.SubspaceGraphChart
attribute [local instance] Over.cartesianMonoidalCategory basisGluedChartOver_open
  schubertMinorInclusion_closed
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
  (c : Basis (I' ⊕ J') k V) (p : ℕ)

/-- Whole compatibility on all Scheme tests, for the unchanged fixed reference. -/
theorem schubertChart_compat (T : Scheme.{u}) (b b' : Basis (I ⊕ J) k V)
    (q q' : T ⟶ (object k I J).left)
    (h : q ≫ (basisGluedChartOver b).left = q' ≫ (basisGluedChartOver b').left) :
    (∃ z : T ⟶ (schubertMinorObject b c p).left, z ≫ (schubertMinorInclusion b c p).left = q) ↔
    (∃ z : T ⟶ (schubertMinorObject b' c p).left, z ≫ (schubertMinorInclusion b' c p).left = q') := by
  let X := Over.mk (q ≫ (object k I J).hom)
  let a : X ⟶ object k I J := Over.homMk q rfl
  have hw : q' ≫ (object k I J).hom = X.hom := by
    rw [← (basisGluedChartOver b').w,← Category.assoc,← h,Category.assoc,(basisGluedChartOver b).w]
    rfl
  let a' : X ⟶ object k I J := Over.homMk q' hw
  have he : a ≫ basisGluedChartOver b = a' ≫ basisGluedChartOver b' := Over.OverMorphism.ext h
  letI : Mono (schubertMinorInclusion b c p) := Over.mono_of_mono_left _
  letI : Mono (schubertMinorInclusion b' c p) := Over.mono_of_mono_left _
  exact (incidence_scheme_lift_iff (schubertMinorInclusion b c p) a).trans
    ((schubertMinor_glued_lift_iff b b' c p X a a' he).trans
      (incidence_scheme_lift_iff (schubertMinorInclusion b' c p) a').symm)

/-- Gluing datum of the OLD whole minor receivers. -/
def schubertGlueData : Scheme.GlueData.{u} := ClosedAtlasGlue.glueData
  (fun _ : Basis (I ⊕ J) k V => (object k I J).left)
  (fun b => (schubertMinorObject b c p).left)
  (fun b => (basisGluedChartOver b).left) (fun b => (schubertMinorInclusion b c p).left)
  (schubertChart_compat c p)

/-- Global rank receiver on the same graph Scheme. -/
def schubertGlued : Scheme := (schubertGlueData (I := I) (J := J) c p).glued

def schubertGluedChart (b : Basis (I ⊕ J) k V) :
    (schubertMinorObject b c p).left ⟶ schubertGlued (I := I) (J := J) c p :=
  (schubertGlueData (I := I) (J := J) c p).ι b

theorem schubertGluedChart_open (b : Basis (I ⊕ J) k V) :
    IsOpenImmersion (schubertGluedChart c p b) := Scheme.GlueData.ι_isOpenImmersion _ _

theorem schubertGluedChart_cover (x : schubertGlued (I := I) (J := J) c p) :
    ∃ b, ∃ y, schubertGluedChart c p b y = x := Scheme.GlueData.ι_jointly_surjective _ x

def schubertGluedInclusion : schubertGlued (I := I) (J := J) c p ⟶
    (basisGluedOver (k := k) (V := V) (I := I) (J := J)).left :=
  ClosedAtlasGlue.toAmbient _ _ _ _ (schubertChart_compat c p)

theorem schubertGluedChart_triangle (b : Basis (I ⊕ J) k V) :
    schubertGluedChart c p b ≫ schubertGluedInclusion c p =
      (schubertMinorInclusion b c p).left ≫ (basisGluedChartOver b).left :=
  ClosedAtlasGlue.chart_toAmbient _ _ _ _ (schubertChart_compat c p) b

/-- Each OLD whole minor receiver is exactly the preimage of its open chart. -/
theorem schubertGluedChart_square (b : Basis (I ⊕ J) k V) :
    IsPullback (schubertGluedChart c p b) (schubertMinorInclusion b c p).left
      (schubertGluedInclusion c p) (basisGluedChartOver b).left :=
  ClosedAtlasGlue.chart_square _ _ _ _ (schubertChart_compat c p) b

theorem schubertGluedInclusion_closed :
    IsClosedImmersion (schubertGluedInclusion (I := I) (J := J) c p) :=
  ClosedAtlasGlue.toAmbient_closed _ _ _ _ (schubertChart_compat c p)
    basisGluedChart_jointly_surjective (fun b => schubertMinorInclusion_closed b c p)
attribute [local instance] schubertGluedInclusion_closed

/-- Whole ideal-sheaf data of this global closed inclusion. -/
def schubertGlobalIdeal : (basisGluedOver (k := k) (V := V) (I := I) (J := J)).left.IdealSheafData :=
  (schubertGluedInclusion (I := I) (J := J) c p).ker

/-- The global whole ideal restricts to the OLD chart kernel, not its radical. -/
theorem schubertGlobalIdeal_chart (b : Basis (I ⊕ J) k V) :
    (schubertGlobalIdeal (I := I) (J := J) c p).comap (basisGluedChartOver b).left =
      (schubertMinorInclusion b c p).left.ker := by
  let h := (schubertGluedChart_square c p b).flip
  rw [← h.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  rfl

def schubertGluedOver : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk (schubertGluedInclusion (I := I) (J := J) c p ≫
    (basisGluedOver (k := k) (V := V) (I := I) (J := J)).hom)

def schubertGluedInclusionOver : schubertGluedOver (I := I) (J := J) c p ⟶
    basisGluedOver (k := k) (V := V) (I := I) (J := J) :=
  Over.homMk (schubertGluedInclusion c p) rfl

theorem schubertGluedInclusionOver_mono : Mono (schubertGluedInclusionOver (I := I) (J := J) c p) :=
by
  letI := schubertGluedInclusion_closed (I := I) (J := J) c p
  haveI : Mono (schubertGluedInclusion (I := I) (J := J) c p) := inferInstance
  apply (Over.forget _).mono_of_mono_map
  exact inferInstanceAs (Mono (schubertGluedInclusion (I := I) (J := J) c p))

def schubertGluedChartOver (b : Basis (I ⊕ J) k V) :
    schubertMinorObject b c p ⟶ schubertGluedOver (I := I) (J := J) c p :=
  Over.homMk (schubertGluedChart c p b) (by
    change schubertGluedChart c p b ≫ schubertGluedInclusion c p ≫ _ = _
    rw [← Category.assoc,schubertGluedChart_triangle,Category.assoc,(basisGluedChartOver b).w,
      (schubertMinorInclusion b c p).w])

theorem schubertGluedChartOver_triangle (b : Basis (I ⊕ J) k V) :
    schubertGluedChartOver c p b ≫ schubertGluedInclusionOver c p =
      schubertMinorInclusion b c p ≫ basisGluedChartOver b :=
  Over.OverMorphism.ext (schubertGluedChart_triangle c p b)

/-- All Scheme chart tests detect the minor equations through the global receiver. -/
theorem schubertGlued_lift_iff (b : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ object k I J) :
    (∃! z : X ⟶ schubertGluedOver (I := I) (J := J) c p,
      z ≫ schubertGluedInclusionOver c p = q ≫ basisGluedChartOver b) ↔
    ∀ (r : Fin p → J') (t : Fin p → I), ((incidenceMatrix b c (coordinates q) 0).submatrix r t).det = 0 := by
  letI := schubertGluedInclusionOver_mono (I := I) (J := J) c p
  letI : Mono (schubertMinorInclusion b c p) := Over.mono_of_mono_left _
  rw [← schubertMinor_lift_iff b c p X q]
  constructor
  · rintro ⟨z,hz,_⟩
    let a := OrbitAtlasRelation.chartLift (schubertGluedChartOver c p b)
      (schubertMinorInclusion b c p) (schubertGluedInclusionOver c p) (basisGluedChartOver b)
      (schubertGluedChart_square c p b) z q hz
    have ha : a ≫ schubertMinorInclusion b c p = q :=
      (OrbitAtlasRelation.chartLift_projections _ _ _ _ _ _ _ _).2
    exact ⟨a,ha,fun t ht => (cancel_mono (schubertMinorInclusion b c p)).mp (ht.trans ha.symm)⟩
  · rintro ⟨a,ha,_⟩
    have hz : (a ≫ schubertGluedChartOver c p b) ≫ schubertGluedInclusionOver c p =
        q ≫ basisGluedChartOver b := by
      rw [Category.assoc,schubertGluedChartOver_triangle,← Category.assoc,ha]
    exact ⟨_,hz,fun z he => (cancel_mono (schubertGluedInclusionOver c p)).mp (he.trans hz.symm)⟩

/-- The global lift of a rational family is its exact vector rank condition. -/
theorem schubertGlued_rationalFamily_iff (b : Basis (I ⊕ J) k V)
    (F : FramedQuotientFamily (V := V) J (NaiveOrthogonal.affineTest (A := k) k)) :
    (∃! z : NaiveOrthogonal.affineTest (A := k) k ⟶ schubertGluedOver (I := I) (J := J) c p,
      z ≫ schubertGluedInclusionOver c p = nativeQuotientFamilyClassifier b F) ↔
    Fintype.card I < finrank k ↥(rationalFamilySubspace b F ⊓ rationalGraphSubspace c 0) + p := by
  obtain ⟨d,q,hq⟩ := rationalChart_exists (nativeQuotientFamilyClassifier b F)
  rw [← hq,schubertGlued_lift_iff,← schubertMinor_lift_iff,schubertMinor_field_lift_iff,
    ← rationalFamilySubspace_of_chart b d F q hq]
end LocalDensityMass.SubspaceGraphChart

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
open SubspaceGraphChart
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))

/-- GLOBAL rank receiver in EACH stage, with that stage's rank. -/
def quotientFieldFlagGlobalRankReceiver (i : Fin s.length)
    (U : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)) (p : ℕ) :=
  schubertGluedOver (I := Fin (finrank K (s.get i)))
    (J := Fin (finrank K (complement (s.get i))))
    (L.quotientFieldSubspaceGraphBasis D m hm K U) p

def quotientFieldFlagGlobalRankInclusion (i : Fin s.length)
    (U : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)) (p : ℕ) :
    L.quotientFieldFlagGlobalRankReceiver D m hm K s i U p ⟶
      L.quotientFieldFiniteFlagGraph D m hm K s i :=
  schubertGluedInclusionOver _ p

theorem quotientFieldFlagGlobalRankInclusion_closed (i : Fin s.length)
    (U : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)) (p : ℕ) :
    IsClosedImmersion (L.quotientFieldFlagGlobalRankInclusion D m hm K s i U p).left :=
  schubertGluedInclusion_closed _ p

/-- A finite family of whole rank conditions is a closed receiver in same Z. -/
def quotientFieldFlagSchubertReceiver
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (p : Fin s.length × Fin R.length → ℕ) :=
  FiniteIncidenceLocus.object (L.quotientFieldFiniteFlagSpace D m hm K s)
    (fun ia : Fin s.length × Fin R.length => L.quotientFieldFiniteFlagGraph D m hm K s ia.1)
    (fun ia => L.quotientFieldFlagGlobalRankReceiver D m hm K s ia.1 (R.get ia.2) (p ia))
    (fun ia => L.quotientFieldFlagGlobalRankInclusion D m hm K s ia.1 (R.get ia.2) (p ia))
    (fun ia => L.quotientFieldFiniteFlagProjection D m hm K s ia.1)

def quotientFieldFlagSchubertInclusion
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (p : Fin s.length × Fin R.length → ℕ) :
    L.quotientFieldFlagSchubertReceiver D m hm K s R p ⟶
      L.quotientFieldFiniteFlagSpace D m hm K s :=
  FiniteIncidenceLocus.inclusion _ _ _ _ _

theorem quotientFieldFlagSchubertInclusion_closed
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (p : Fin s.length × Fin R.length → ℕ) :
    IsClosedImmersion (L.quotientFieldFlagSchubertInclusion D m hm K s R p).left :=
  FiniteIncidenceLocus.inclusion_closed _ _ _ _ _
    (fun ia => L.quotientFieldFlagGlobalRankInclusion_closed D m hm K s ia.1 (R.get ia.2) (p ia))

/-- Every test has a unique whole lift exactly when every stage lifts. -/
theorem quotientFieldFlagSchubert_lift_iff
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (p : Fin s.length × Fin R.length → ℕ)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    (∃! z : X ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R p = x) ↔
    ∀ ia : Fin s.length × Fin R.length,
      ∃! z : X ⟶ L.quotientFieldFlagGlobalRankReceiver D m hm K s ia.1 (R.get ia.2) (p ia),
      z ≫ L.quotientFieldFlagGlobalRankInclusion D m hm K s ia.1 (R.get ia.2) (p ia) =
        x ≫ L.quotientFieldFiniteFlagProjection D m hm K s ia.1 := by
  letI (ia : Fin s.length × Fin R.length) : IsClosedImmersion
      (L.quotientFieldFlagGlobalRankInclusion D m hm K s ia.1 (R.get ia.2) (p ia)).left :=
    L.quotientFieldFlagGlobalRankInclusion_closed D m hm K s ia.1 (R.get ia.2) (p ia)
  letI (ia : Fin s.length × Fin R.length) : Mono
      (L.quotientFieldFlagGlobalRankInclusion D m hm K s ia.1 (R.get ia.2) (p ia)) :=
    Over.mono_of_mono_left _
  exact FiniteIncidenceLocus.lift_iff _ _ _ _ _ X x

variable (bs : ∀ i : Fin s.length, Basis
    (Fin (finrank K (s.get i)) ⊕ Fin (finrank K (complement (s.get i)))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))

/-- Exact represented-field criterion. Every extracted subspace and stage rank is retained. -/
theorem quotientFieldFlagSchubert_rational_iff
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (p : Fin s.length × Fin R.length → ℕ)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (∃! z : NaiveOrthogonal.affineTest (A := K) K ⟶
      L.quotientFieldFlagSchubertReceiver D m hm K s R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R p =
        toUnit (NaiveOrthogonal.affineTest (A := K) K) ≫
          L.quotientFieldFlagClassEquiv D m hm K s bs q) ↔
    ∀ ia : Fin s.length × Fin R.length,
      finrank K (s.get ia.1) < finrank K ↥(
        L.quotientFieldFlagRationalSubspace D m hm K s bs q ia.1 ⊓ R.get ia.2) + p ia := by
  rw [L.quotientFieldFlagSchubert_lift_iff]
  apply forall_congr'
  intro ia
  have he : nativeQuotientFamilyClassifier (bs ia.1)
      ((L.quotientFieldFlagRationalFamily D m hm K s bs q).val ia.1) =
      (toUnit (NaiveOrthogonal.affineTest (A := K) K) ≫
        L.quotientFieldFlagClassEquiv D m hm K s bs q) ≫
          L.quotientFieldFiniteFlagProjection D m hm K s ia.1 := by
    rw [← L.quotientFieldFlagClassifier_stage,
      L.quotientFieldFlagRationalFamily_classifier]
  rw [← he]
  have h := schubertGlued_rationalFamily_iff
    (L.quotientFieldSubspaceGraphBasis D m hm K (R.get ia.2)) (p ia) (bs ia.1)
    ((L.quotientFieldFlagRationalFamily D m hm K s bs q).val ia.1)
  have hU : rationalGraphSubspace (L.quotientFieldSubspaceGraphBasis D m hm K (R.get ia.2)) 0 =
      R.get ia.2 := rationalGraphSubspace_adapted_zero _
  rw [hU] at h
  simp only [Fintype.card_fin] at h
  dsimp only [quotientFieldFlagRationalSubspace,
    quotientFieldFlagGlobalRankInclusion,quotientFieldFlagGlobalRankReceiver]
  convert h using 1 <;> rfl
end LocalDensityMass.BasedLattice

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
open SubspaceGraphChart
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  (bs : ∀ i : Fin s.length, Basis
    (Fin (finrank K (s.get i)) ⊕ Fin (finrank K (complement (s.get i)))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))

/-- The usual simultaneous intersection inequalities for every allowable rank table. -/
theorem quotientFieldFlagSchubert_intersection_iff
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (d : Fin s.length × Fin R.length → ℕ)
    (hd : ∀ ia, d ia ≤ finrank K (s.get ia.1))
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (∃! z : NaiveOrthogonal.affineTest (A := K) K ⟶
      L.quotientFieldFlagSchubertReceiver D m hm K s R
        (fun ia => finrank K (s.get ia.1) - d ia + 1),
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R _ =
        toUnit (NaiveOrthogonal.affineTest (A := K) K) ≫
          L.quotientFieldFlagClassEquiv D m hm K s bs q) ↔
    ∀ ia : Fin s.length × Fin R.length, d ia ≤ finrank K ↥(
      L.quotientFieldFlagRationalSubspace D m hm K s bs q ia.1 ⊓ R.get ia.2) := by
  rw [L.quotientFieldFlagSchubert_rational_iff]
  apply forall_congr'
  intro ia
  have hi := hd ia
  omega
end LocalDensityMass.BasedLattice
