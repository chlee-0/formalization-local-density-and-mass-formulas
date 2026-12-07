import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceDomain

/-! Orbit slice overlap, with the same old source intersection. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u}
  [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)

/-- Whole old localization points have an invertible receiving coordinate. -/
theorem overlapPoint_coordinate_unit (i j : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ affine (A := k) (overlapRing (k := k) i j)) :
    IsUnit (normalizedCoordinates i (q ≫ localizationInclusion (k := k) (coordinate (k := k) i j)) j) := by
  change IsUnit ((NaiveOrthogonal.affineOverHomEquiv _ X
    (q ≫ affineMap (IsScalarTower.toAlgHom k (chartRing (k := k) i) (overlapRing (k := k) i j)))) (coordinate i j))
  rw [ComponentAffine.coordinates_spec_comp]
  exact (overlapCoordinate_unit i j).map
    (NaiveOrthogonal.affineOverHomEquiv (overlapRing (k := k) i j) X q).toRingHom

/-- A whole old chart/localization pair forces both source units. -/
theorem orbitPairChart_coordinate_unit (i j : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ orbitCoordinateSource b E r v i)
    (f : X ⟶ affine (A := k) (overlapRing (k := k) i j))
    (he : q ≫ orbitChart b E r v i =
      f ≫ localizationInclusion (k := k) (coordinate (k := k) i j)) :
    IsUnit (coneCoordinates b ((q ≫ orbitCoordinateInclusion b E r v i) ≫ coneOrbit b E r v) j) := by
  have hu := overlapPoint_coordinate_unit i j f
  rw [← he,orbitChart_on_tests,normalizeCone_coordinates] at hu
  have h := congrFun (reconstruct
    (coneCoordinates b ((q ≫ orbitCoordinateInclusion b E r v i) ≫ coneOrbit b E r v)) i
    (orbitSourceCoordinate_unit b E r v i q)) j
  rw [h]
  exact (orbitSourceCoordinate_unit b E r v i q).mul hu

/-- The inverse is a whole lift into the same old Wi intersection Wj. -/
def orbitPairChartLift (i j : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ orbitCoordinateSource b E r v i)
    (f : X ⟶ affine (A := k) (overlapRing (k := k) i j))
    (he : q ≫ orbitChart b E r v i =
      f ≫ localizationInclusion (k := k) (coordinate (k := k) i j)) :
    X ⟶ orbitPairSource b E r v i j :=
  orbitPairLift b E r v (q ≫ orbitCoordinateInclusion b E r v i) i j
    (orbitSourceCoordinate_unit b E r v i q)
    (orbitPairChart_coordinate_unit b E r v i j q f he)

theorem orbitPairChartLift_left (i j : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ orbitCoordinateSource b E r v i)
    (f : X ⟶ affine (A := k) (overlapRing (k := k) i j))
    (he : q ≫ orbitChart b E r v i =
      f ≫ localizationInclusion (k := k) (coordinate (k := k) i j)) :
    orbitPairChartLift b E r v i j q f he ≫
      orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j) = q := by
  letI := orbitCoordinateInclusion_mono b E r v i
  apply (cancel_mono (orbitCoordinateInclusion b E r v i)).mp
  rw [Category.assoc,orbitPairRestriction_inclusion]
  exact orbitPairLift_fac b E r v _ i j _ _

theorem orbitPairChartLift_localized (i j : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ orbitCoordinateSource b E r v i)
    (f : X ⟶ affine (A := k) (overlapRing (k := k) i j))
    (he : q ≫ orbitChart b E r v i =
      f ≫ localizationInclusion (k := k) (coordinate (k := k) i j)) :
    orbitPairChartLift b E r v i j q f he ≫ orbitPairLocalizedChart b E r v i j = f := by
  letI := overlapLocalizationInclusion_mono (k := k) i j
  apply (cancel_mono (localizationInclusion (k := k) (coordinate (k := k) i j))).mp
  rw [Category.assoc,(orbitPairLocalizedChart_factors b E r v i j).1]
  change (orbitPairChartLift b E r v i j q f he ≫
    orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j)) ≫ orbitChart b E r v i =
      f ≫ localizationInclusion (k := k) (coordinate (k := k) i j)
  rw [orbitPairChartLift_left]
  exact he

variable {O : Over (NaiveOrthogonal.Base (A := k))}
  (d : O ⟶ puncturedCone b) [Mono d]
  (p : Unitriangular.glObject k 1 ⊗ E ⟶ O)
  (hp : p ≫ d ≫ puncturedConeInclusion b = saturatedConeOrbit b E r v)

/-- Zi pulled back along the same old target principal-open inclusion. -/
abbrev orbitSliceOverlap (i j : Fin n) :=
  pullback (orbitSliceToChart b d i) (localizationInclusion (k := k) (coordinate (k := k) i j))

def orbitSliceOverlapInclusion (i j : Fin n) : orbitSliceOverlap b d i j ⟶ orbitSlice b d i :=
  pullback.fst _ _

def orbitSliceOverlapToChart (i j : Fin n) : orbitSliceOverlap b d i j ⟶
    affine (A := k) (overlapRing (k := k) i j) := pullback.snd _ _

instance orbitSliceOverlapToChart_mono (i j : Fin n) : Mono (orbitSliceOverlapToChart b d i j) := by
  dsimp only [orbitSliceOverlapToChart]
  infer_instance

instance orbitSliceOverlapInclusion_mono (i j : Fin n) : Mono (orbitSliceOverlapInclusion b d i j) := by
  letI := overlapLocalizationInclusion_mono (k := k) i j
  dsimp only [orbitSliceOverlapInclusion]
  infer_instance

theorem orbitSliceOverlapInclusion_open (i j : Fin n) :
    IsOpenImmersion (orbitSliceOverlapInclusion b d i j).left := by
  have hs : IsPullback (pullback.fst (orbitSliceToChart b d i) (localizationInclusion (k := k) (coordinate (k := k) i j))).left
      (pullback.snd (orbitSliceToChart b d i) (localizationInclusion (k := k) (coordinate (k := k) i j))).left
      (orbitSliceToChart b d i).left (localizationInclusion (k := k) (coordinate (k := k) i j)).left :=
    (IsPullback.of_hasPullback _ _).map (Over.forget _)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hs.flip
    (localizationInclusion_isOpenImmersion (k := k) _)

/-- Same Wij, same old localized chart, and Zi overlap. -/
def orbitSourcePairToSliceOverlap (i j : Fin n) :
    orbitPairSource b E r v i j ⟶ orbitSliceOverlap b d i j :=
  pullback.lift
    (orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j) ≫
      orbitSourceToSlice b E r v d p hp i)
    (orbitPairLocalizedChart b E r v i j) (by
      rw [Category.assoc,orbitSourceToSlice_chart]
      exact (orbitPairLocalizedChart_factors b E r v i j).1.symm)

theorem orbitSourcePairToSliceOverlap_projections (i j : Fin n) :
    orbitSourcePairToSliceOverlap b E r v d p hp i j ≫ orbitSliceOverlapInclusion b d i j =
      orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j) ≫
        orbitSourceToSlice b E r v d p hp i ∧
    orbitSourcePairToSliceOverlap b E r v d p hp i j ≫ orbitSliceOverlapToChart b d i j =
      orbitPairLocalizedChart b E r v i j :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

/-- The pair open is the entire base change, with both projections. -/
def orbitSourcePairSlicePullbackIso (i j : Fin n) :
    orbitPairSource b E r v i j ≅
      pullback (orbitSourceToSlice b E r v d p hp i) (orbitSliceOverlapInclusion b d i j) where
  hom := pullback.lift
    (orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j))
    (orbitSourcePairToSliceOverlap b E r v d p hp i j)
    (orbitSourcePairToSliceOverlap_projections b E r v d p hp i j).1.symm
  inv := orbitPairChartLift b E r v i j (pullback.fst _ _)
    (pullback.snd _ _ ≫ orbitSliceOverlapToChart b d i j) (by
      have h := congrArg (fun f => f ≫ orbitSliceToChart b d i)
        (pullback.condition (f := orbitSourceToSlice b E r v d p hp i) (g := orbitSliceOverlapInclusion b d i j))
      simpa only [Category.assoc,orbitSourceToSlice_chart,orbitSliceOverlapInclusion,
        orbitSliceOverlapToChart,pullback.condition,orbitChart,coordinateProjection] using h)
  hom_inv_id := by
    letI := orbitPairInclusion_mono b E r v i j
    apply (cancel_mono (orbitPairInclusion b E r v i j)).mp
    simp only [Category.id_comp,Category.assoc,orbitPairChartLift,orbitPairLift_fac]
    rw [← Category.assoc,pullback.lift_fst,orbitPairRestriction_inclusion]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc,pullback.lift_fst,orbitPairChartLift_left,Category.id_comp]
    · simp only [Category.assoc,pullback.lift_snd,Category.id_comp]
      apply (cancel_mono (orbitSliceOverlapInclusion b d i j)).mp
      rw [Category.assoc,(orbitSourcePairToSliceOverlap_projections b E r v d p hp i j).1,
        ← Category.assoc,orbitPairChartLift_left]
      exact pullback.condition


theorem orbitSourcePairSlicePullbackIso_hom_projections (i j : Fin n) :
    (orbitSourcePairSlicePullbackIso b E r v d p hp i j).hom ≫ pullback.fst _ _ =
      orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j) ∧
    (orbitSourcePairSlicePullbackIso b E r v d p hp i j).hom ≫ pullback.snd _ _ =
      orbitSourcePairToSliceOverlap b E r v d p hp i j :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

theorem orbitSourcePairSlicePullbackIso_inv_projections (i j : Fin n) :
    (orbitSourcePairSlicePullbackIso b E r v d p hp i j).inv ≫
      orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j) = pullback.fst _ _ ∧
    (orbitSourcePairSlicePullbackIso b E r v d p hp i j).inv ≫
      orbitSourcePairToSliceOverlap b E r v d p hp i j = pullback.snd _ _ := by
  constructor
  · rw [← (orbitSourcePairSlicePullbackIso_hom_projections b E r v d p hp i j).1,Iso.inv_hom_id_assoc]
  · rw [← (orbitSourcePairSlicePullbackIso_hom_projections b E r v d p hp i j).2,Iso.inv_hom_id_assoc]

theorem orbitSourcePairSlice_scheme_square (i j : Fin n) :
    IsPullback (orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j)).left
      (orbitSourcePairToSliceOverlap b E r v d p hp i j).left
      (orbitSourceToSlice b E r v d p hp i).left (orbitSliceOverlapInclusion b d i j).left := by
  have h : IsPullback (orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j))
      (orbitSourcePairToSliceOverlap b E r v d p hp i j)
      (orbitSourceToSlice b E r v d p hp i) (orbitSliceOverlapInclusion b d i j) :=
    (IsPullback.of_hasPullback _ _).of_iso
      (orbitSourcePairSlicePullbackIso b E r v d p hp i j).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using (orbitSourcePairSlicePullbackIso_inv_projections b E r v d p hp i j).1.symm)
      (by simpa using (orbitSourcePairSlicePullbackIso_inv_projections b E r v d p hp i j).2.symm)
      (by simp) (by simp)
  exact h.map (Over.forget _)

theorem orbitSourcePairToSliceOverlap_fppf (i j : Fin n)
    [IsAffineHom (orbitSourceToSlice b E r v d p hp i).left]
    [Flat (orbitSourceToSlice b E r v d p hp i).left]
    [Surjective (orbitSourceToSlice b E r v d p hp i).left]
    [LocallyOfFinitePresentation (orbitSourceToSlice b E r v d p hp i).left] :
    IsAffineHom (orbitSourcePairToSliceOverlap b E r v d p hp i j).left ∧
    Flat (orbitSourcePairToSliceOverlap b E r v d p hp i j).left ∧
    Surjective (orbitSourcePairToSliceOverlap b E r v d p hp i j).left ∧
    LocallyOfFinitePresentation (orbitSourcePairToSliceOverlap b E r v d p hp i j).left :=
  ⟨MorphismProperty.of_isPullback (P := @IsAffineHom) (orbitSourcePairSlice_scheme_square b E r v d p hp i j) inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) (orbitSourcePairSlice_scheme_square b E r v d p hp i j) inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) (orbitSourcePairSlice_scheme_square b E r v d p hp i j) inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) (orbitSourcePairSlice_scheme_square b E r v d p hp i j) inferInstance⟩

/-- Swap the coordinate order while retaining the same inclusion in E. -/
def orbitPairReverse (i j : Fin n) :
    orbitPairSource b E r v i j ⟶ orbitPairSource b E r v j i :=
  orbitPairLift b E r v (orbitPairInclusion b E r v i j) j i
    (by simpa only [Category.id_comp] using
      orbitPairCoordinate_unit b E r v i j j (orbitOverlap_right_unit E b r v i j) (𝟙 _))
    (by simpa only [Category.id_comp] using
      orbitPairCoordinate_unit b E r v i j i (orbitOverlap_left_unit E b r v i j) (𝟙 _))

theorem orbitPairReverse_inclusion (i j : Fin n) :
    orbitPairReverse b E r v i j ≫ orbitPairInclusion b E r v j i =
      orbitPairInclusion b E r v i j := orbitPairLift_fac b E r v _ j i _ _

def orbitPairReverseIso (i j : Fin n) :
    orbitPairSource b E r v i j ≅ orbitPairSource b E r v j i where
  hom := orbitPairReverse b E r v i j
  inv := orbitPairReverse b E r v j i
  hom_inv_id := by
    letI := orbitPairInclusion_mono b E r v i j
    apply (cancel_mono (orbitPairInclusion b E r v i j)).mp
    rw [Category.assoc,orbitPairReverse_inclusion,orbitPairReverse_inclusion,Category.id_comp]
  inv_hom_id := by
    letI := orbitPairInclusion_mono b E r v j i
    apply (cancel_mono (orbitPairInclusion b E r v j i)).mp
    rw [Category.assoc,orbitPairReverse_inclusion,orbitPairReverse_inclusion,Category.id_comp]

theorem orbitPairReverse_inverse (i j : Fin n) :
    orbitPairReverse b E r v i j ≫ orbitPairReverse b E r v j i = 𝟙 _ :=
  (orbitPairReverseIso b E r v i j).hom_inv_id

theorem orbitPairReverse_self (i : Fin n) :
    orbitPairReverse b E r v i i = 𝟙 _ := by
  letI := orbitPairInclusion_mono b E r v i i
  apply (cancel_mono (orbitPairInclusion b E r v i i)).mp
  rw [orbitPairReverse_inclusion,Category.id_comp]

theorem orbitPairReverse_left (i j : Fin n) :
    orbitPairReverse b E r v i j ≫
      orbitPairRestriction b E r v j i j (orbitOverlap_left_unit E b r v j i) =
      orbitPairRestriction b E r v i j j (orbitOverlap_right_unit E b r v i j) := by
  letI := orbitCoordinateInclusion_mono b E r v j
  apply (cancel_mono (orbitCoordinateInclusion b E r v j)).mp
  rw [Category.assoc,orbitPairRestriction_inclusion,
    orbitPairReverse_inclusion,orbitPairRestriction_inclusion]

theorem orbitPairReverse_chart (i j : Fin n) :
    orbitPairReverse b E r v i j ≫
      orbitPairChart b E r v j i j (orbitOverlap_left_unit E b r v j i) =
      orbitPairChart b E r v i j j (orbitOverlap_right_unit E b r v i j) := by
  simpa only [orbitPairChart,Category.assoc] using
    congrArg (fun f => f ≫ orbitChart b E r v j) (orbitPairReverse_left b E r v i j)

theorem orbitPairReverse_localized (i j : Fin n) :
    orbitPairReverse b E r v i j ≫ orbitPairLocalizedChart b E r v j i =
      orbitPairLocalizedOppositeChart b E r v i j := by
  letI := overlapLocalizationInclusion_mono (k := k) j i
  apply (cancel_mono (localizationInclusion (k := k) (coordinate (k := k) j i))).mp
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => orbitPairReverse b E r v i j ≫ f)
      (orbitPairLocalizedChart_factors b E r v j i).1).trans
      ((orbitPairReverse_chart b E r v i j).trans
        (orbitPairLocalizedChart_factors b E r v i j).2.symm))

def orbitSourcePairToOppositeSliceOverlap (i j : Fin n) :
    orbitPairSource b E r v i j ⟶ orbitSliceOverlap b d j i :=
  orbitPairReverse b E r v i j ≫ orbitSourcePairToSliceOverlap b E r v d p hp j i

theorem orbitSourcePairToOppositeSliceOverlap_projections (i j : Fin n) :
    orbitSourcePairToOppositeSliceOverlap b E r v d p hp i j ≫ orbitSliceOverlapInclusion b d j i =
      orbitPairRestriction b E r v i j j (orbitOverlap_right_unit E b r v i j) ≫
        orbitSourceToSlice b E r v d p hp j ∧
    orbitSourcePairToOppositeSliceOverlap b E r v d p hp i j ≫ orbitSliceOverlapToChart b d j i =
      orbitPairLocalizedOppositeChart b E r v i j := by
  constructor
  · rw [orbitSourcePairToOppositeSliceOverlap,Category.assoc,
      (orbitSourcePairToSliceOverlap_projections b E r v d p hp j i).1,
      ← Category.assoc,orbitPairReverse_left]
  · rw [orbitSourcePairToOppositeSliceOverlap,Category.assoc,
      (orbitSourcePairToSliceOverlap_projections b E r v d p hp j i).2,
      orbitPairReverse_localized]

theorem orbitSourcePairToOppositeSliceOverlap_fppf (i j : Fin n)
    [IsAffineHom (orbitSourceToSlice b E r v d p hp j).left]
    [Flat (orbitSourceToSlice b E r v d p hp j).left]
    [Surjective (orbitSourceToSlice b E r v d p hp j).left]
    [LocallyOfFinitePresentation (orbitSourceToSlice b E r v d p hp j).left] :
    IsAffineHom (orbitSourcePairToOppositeSliceOverlap b E r v d p hp i j).left ∧
    Flat (orbitSourcePairToOppositeSliceOverlap b E r v d p hp i j).left ∧
    Surjective (orbitSourcePairToOppositeSliceOverlap b E r v d p hp i j).left ∧
    LocallyOfFinitePresentation (orbitSourcePairToOppositeSliceOverlap b E r v d p hp i j).left := by
  have hg := orbitSourcePairToSliceOverlap_fppf b E r v d p hp j i
  letI := hg.1
  letI := hg.2.1
  letI := hg.2.2.1
  letI := hg.2.2.2
  letI : IsIso (orbitPairReverse b E r v i j).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (orbitPairReverseIso b E r v i j).hom))
  change IsAffineHom ((orbitPairReverse b E r v i j).left ≫ _ ) ∧
    Flat ((orbitPairReverse b E r v i j).left ≫ _) ∧
    Surjective ((orbitPairReverse b E r v i j).left ≫ _) ∧
    LocallyOfFinitePresentation ((orbitPairReverse b E r v i j).left ≫ _)
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

end LocalDensityMass.RepresentationProjectiveCharts


namespace LocalDensityMass.WholeFactorChoice
open CategoryTheory
universe v
variable {C : Type u} [Category.{v} C] {X Y Z : C}
  (p : X ⟶ Y) (f : X ⟶ Z) (h : ∃! b : Y ⟶ Z, p ≫ b = f)

/-- Choose a whole factor only from a PROVED existence and uniqueness statement. -/
def hom : Y ⟶ Z := h.choose

theorem triangle : p ≫ hom p f h = f := h.choose_spec.1

end LocalDensityMass.WholeFactorChoice


namespace LocalDensityMass.WholeOverlapComparison
open CategoryTheory
universe v
variable {C : Type u} [Category.{v} C] {W W' Y Z : C}

theorem inverse_of_source_reverse (p : W ⟶ Y) (q : W ⟶ Z)
    (p' : W' ⟶ Z) (q' : W' ⟶ Y) (r : W ⟶ W')
    (a b : Z ⟶ Y) [Epi q] (ha : q ≫ a = p)
    (hrp : r ≫ p' = q) (hrq : r ≫ q' = p) (hb : p' ≫ b = q') : a = b := by
  apply (cancel_epi q).mp
  exact ha.trans (hrq.symm.trans
    ((congrArg (fun f => r ≫ f) hb.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ b) hrp))))

end LocalDensityMass.WholeOverlapComparison
