import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceGlue
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OpenAtlasCartesian

/-! Comparison with the same old ambient chart gluing, with whole chart squares. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u}
  [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  {O : Over (NaiveOrthogonal.Base (A := k))} (d : O ⟶ puncturedCone b) [Mono d]

/-- The EXISTING old target gluing datum's glued Scheme. -/
def targetChartGlued : Scheme := (targetChartGlueData (k := k) (n := n)).glued

def targetChartGluedChart (i : Fin n) : (affine (A := k) (chartRing (k := k) i)).left ⟶
    targetChartGlued (k := k) (n := n) := (targetChartGlueData (k := k)).ι ⟨i⟩

instance targetChartGluedChart_open (i : Fin n) :
    IsOpenImmersion (targetChartGluedChart (k := k) i) :=
  (targetChartGlueData (k := k)).ι_isOpenImmersion ⟨i⟩

theorem targetChartGluedChart_overlap (i j : Fin n) :
    (overlapSchemeIso (k := k) i j).hom.left ≫ targetChartInclusion j i ≫
      targetChartGluedChart j = targetChartInclusion i j ≫ targetChartGluedChart i :=
  (targetChartGlueData (k := k)).glue_condition ⟨i⟩ ⟨j⟩

/-- Same old Cij is the entire intersection of the two ambient charts. -/
theorem targetChartGluedChart_square (i j : Fin n) :
    IsPullback (targetChartInclusion (k := k) i j)
      ((overlapSchemeIso (k := k) i j).hom.left ≫ targetChartInclusion j i)
      (targetChartGluedChart i) (targetChartGluedChart j) :=
  ⟨⟨(targetChartGluedChart_overlap i j).symm⟩,
    ⟨(targetChartGlueData (k := k)).vPullbackConeIsLimit ⟨i⟩ ⟨j⟩⟩⟩

/-- The whole slice/old-chart overlap square is the pullback. -/
theorem orbitSliceOverlap_chart_square (i j : Fin n) :
    IsPullback (orbitSliceOverlapInclusion b d i j).left
      (orbitSliceOverlapToChart b d i j).left (orbitSliceToChart b d i).left
      (targetChartInclusion (k := k) i j) :=
  (IsPullback.of_hasPullback (orbitSliceToChart b d i)
    (localizationInclusion (k := k) (coordinate (k := k) i j))).map (Over.forget _)

variable (tau : ∀ i j : Fin n, orbitSliceOverlap b d i j ⟶ orbitSliceOverlap b d j i)
  (htau : ∀ i j, tau i j ≫ orbitSliceOverlapToChart b d j i =
    orbitSliceOverlapToChart b d i j ≫ (overlapSchemeIso (k := k) i j).hom)

include htau in
/-- Whole old transition triangles make the local comparison maps agree. -/
theorem orbitComparison_pair (i j : Fin n) :
    (orbitSliceOverlapInclusion b d i j).left ≫ (orbitSliceToChart b d i).left ≫
      targetChartGluedChart i =
    (tau i j).left ≫ (orbitSliceOverlapInclusion b d j i).left ≫
      (orbitSliceToChart b d j).left ≫ targetChartGluedChart j := by
  have h := congrArg (fun f => f.left) (htau i j)
  simp only [Over.comp_left] at h
  rw [← Category.assoc,(orbitSliceOverlap_chart_square b d i j).w,Category.assoc,
    ← targetChartGluedChart_overlap,← Category.assoc,← h,Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun f => (tau i j).left ≫ f ≫ targetChartGluedChart j)
    (orbitSliceOverlap_chart_square b d j i).w.symm

/-- Regular comparison from same X to EXISTING ambient target gluing. -/
def orbitComparison : orbitSliceGlued b d tau htau ⟶ targetChartGlued (k := k) (n := n) := by
  fapply Multicoequalizer.desc
  · exact fun i => (orbitSliceToChart b d i.down).left ≫ targetChartGluedChart i.down
  rintro ⟨i,j⟩
  exact orbitComparison_pair b d tau htau i.down j.down

theorem orbitComparison_chart (i : Fin n) :
    orbitSliceGluedChart b d tau htau i ≫ orbitComparison b d tau htau =
      (orbitSliceToChart b d i).left ≫ targetChartGluedChart i :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- All points of the ambient gluing lie in one of its old charts. -/
theorem targetChartGluedChart_joint (x : targetChartGlued (k := k) (n := n)) :
    ∃ i : Fin n, ∃ y : (affine (A := k) (chartRing (k := k) i)).left,
      targetChartGluedChart i y = x := by
  obtain ⟨i,y,h⟩ := (targetChartGlueData (k := k) (n := n)).ι_jointly_surjective x
  exact ⟨i.down,y,h⟩

/-- The same structural maps on the existing old ambient datum glue over Spec k. -/
def targetChartGluedBase : targetChartGlued (k := k) (n := n) ⟶ NaiveOrthogonal.Base (A := k) := by
  fapply Multicoequalizer.desc
  · exact fun i => (affine (A := k) (chartRing (k := k) i.down)).hom
  rintro ⟨i,j⟩
  exact (localizationInclusion (k := k) (coordinate (k := k) i.down j.down)).w.trans
    ((overlapSchemeIso (k := k) i.down j.down).hom ≫
      localizationInclusion (k := k) (coordinate (k := k) j.down i.down)).w.symm

theorem targetChartGluedChart_base (i : Fin n) :
    targetChartGluedChart (k := k) i ≫ targetChartGluedBase =
      (affine (A := k) (chartRing (k := k) i)).hom :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The comparison has the whole same Spec k triangle. -/
theorem orbitComparison_base :
    orbitComparison b d tau htau ≫ targetChartGluedBase = orbitSliceGluedBase b d tau htau := by
  apply (orbitSliceGlueData b d tau htau).openCover.hom_ext
  intro i
  change orbitSliceGluedChart b d tau htau i.down ≫ _ = orbitSliceGluedChart b d tau htau i.down ≫ _
  rw [← Category.assoc,orbitComparison_chart,Category.assoc,targetChartGluedChart_base,
    orbitSliceGluedChart_base]
  exact (orbitSliceToChart b d i.down).w

local instance comparisonSourceChartOpen (i : Fin n) :
    IsOpenImmersion (orbitSliceGluedChart b d tau htau i) := orbitSliceGluedChart_open b d tau htau i

/-- Exact all-point chart preimage, derived from source and target overlap squares. -/
theorem orbitComparison_chart_preimage (i : Fin n) :
    orbitComparison b d tau htau ⁻¹ᵁ (targetChartGluedChart (k := k) i).opensRange =
      (orbitSliceGluedChart b d tau htau i).opensRange :=
  OpenAtlasCartesian.chart_preimage
    (fun i => (orbitSlice b d i).left) (fun i => (affine (A := k) (chartRing (k := k) i)).left)
    (orbitSliceGluedChart b d tau htau) targetChartGluedChart
    (fun i => (orbitSliceToChart b d i).left) (orbitComparison b d tau htau)
    (orbitComparison_chart b d tau htau) (orbitSliceGluedChart_jointly_surjective b d tau htau)
    (fun i j => (orbitSliceOverlap b d i j).left)
    (fun i j => (affine (A := k) (overlapRing (k := k) i j)).left)
    (fun i j => (orbitSliceOverlapInclusion b d i j).left)
    (fun i j => (tau i j).left ≫ (orbitSliceOverlapInclusion b d j i).left)
    (fun i j => (orbitSliceOverlapToChart b d i j).left) targetChartInclusion
    (fun i j => (overlapSchemeIso (k := k) i j).hom.left ≫ targetChartInclusion j i)
    (orbitSliceOverlap_chart_square b d) targetChartGluedChart_square
    (fun i j => (orbitSliceGluedChart_isPullback b d tau htau i j).w) i

/-- Whole comparison square, by the open-immersion universal property. -/
theorem orbitComparison_chart_square (i : Fin n) :
    IsPullback (orbitSliceGluedChart b d tau htau i) (orbitSliceToChart b d i).left
      (orbitComparison b d tau htau) (targetChartGluedChart i) :=
  (IsOpenImmersion.isPullback (orbitSliceToChart b d i).left
    (orbitSliceGluedChart b d tau htau i) (targetChartGluedChart i)
    (orbitComparison b d tau htau) (orbitComparison_chart b d tau htau i)
    (orbitComparison_chart_preimage b d tau htau i)).flip

/-- Same Zi is isomorphic to the entire ambient chart pullback. -/
def orbitComparisonChartIso (i : Fin n) : (orbitSlice b d i).left ≅
    pullback (orbitComparison b d tau htau) (targetChartGluedChart i) :=
  (orbitComparison_chart_square b d tau htau i).isoPullback

/-- All FOUR hom/inv projections retain the slice and old ambient chart maps. -/
theorem orbitComparisonChartIso_projections (i : Fin n) :
    (orbitComparisonChartIso b d tau htau i).hom ≫ pullback.fst _ _ =
      orbitSliceGluedChart b d tau htau i ∧
    (orbitComparisonChartIso b d tau htau i).hom ≫ pullback.snd _ _ =
      (orbitSliceToChart b d i).left ∧
    (orbitComparisonChartIso b d tau htau i).inv ≫ orbitSliceGluedChart b d tau htau i =
      pullback.fst _ _ ∧
    (orbitComparisonChartIso b d tau htau i).inv ≫ (orbitSliceToChart b d i).left =
      pullback.snd _ _ :=
  ⟨IsPullback.isoPullback_hom_fst _,IsPullback.isoPullback_hom_snd _,
    IsPullback.isoPullback_inv_fst _,IsPullback.isoPullback_inv_snd _⟩

/-- Both inverse equations for the full chart pullback. -/
theorem orbitComparisonChartIso_inverses (i : Fin n) :
    (orbitComparisonChartIso b d tau htau i).hom ≫ (orbitComparisonChartIso b d tau htau i).inv = 𝟙 _ ∧
    (orbitComparisonChartIso b d tau htau i).inv ≫ (orbitComparisonChartIso b d tau htau i).hom = 𝟙 _ :=
  ⟨Iso.hom_inv_id _,Iso.inv_hom_id _⟩

/-- The global comparison is a Mono, derived from the chart squares. -/
theorem orbitComparison_mono : Mono (orbitComparison b d tau htau) := by
  apply OpenAtlasCartesian.property_of_squares
    (fun i => (orbitSlice b d i).left) (fun i => (affine (A := k) (chartRing (k := k) i)).left)
    (orbitSliceGluedChart b d tau htau) targetChartGluedChart
    (fun i => (orbitSliceToChart b d i).left) (orbitComparison b d tau htau)
    (MorphismProperty.monomorphisms Scheme) targetChartGluedChart_joint
    (orbitComparison_chart_square b d tau htau)
  intro i
  change Mono (orbitSliceToChart b d i).left
  infer_instance

/-- Uniqueness among whole maps with the same chart restrictions. -/
theorem orbitComparison_unique (f : orbitSliceGlued b d tau htau ⟶ targetChartGlued (k := k) (n := n))
    (hf : ∀ i, orbitSliceGluedChart b d tau htau i ≫ f =
      (orbitSliceToChart b d i).left ≫ targetChartGluedChart i) : f = orbitComparison b d tau htau := by
  apply (orbitSliceGlueData b d tau htau).openCover.hom_ext
  intro i
  exact (hf i.down).trans (orbitComparison_chart b d tau htau i.down).symm

end LocalDensityMass.RepresentationProjectiveCharts
