import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPair
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveDomainOverlap

/-! Same source overlaps and local kernel-pair comparison squares.
The target overlap and transition are the old localization charts;
no replacement Proj, quotient representability or covering assertion. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
  (b : Basis (Fin n) k V) (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)

/-- LITERALLY the old D(a_i*a_j), with its structural map. -/
abbrev orbitPairSource (i j : Fin n) : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk ((orbitSourcePairOpen E b r v i j).ι ≫ E.hom)

def orbitPairInclusion (i j : Fin n) : orbitPairSource b E r v i j ⟶ E :=
  Over.homMk (orbitSourcePairOpen E b r v i j).ι rfl

theorem orbitPairInclusion_mono (i j : Fin n) : Mono (orbitPairInclusion b E r v i j) := by
  constructor
  intro X p q h
  apply Over.OverMorphism.ext
  exact (cancel_mono (orbitSourcePairOpen E b r v i j).ι).mp (congrArg (fun f => f.left) h)

/-- Same old homOfLE source restriction, retaining the base-map. -/
def orbitPairRestriction (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    orbitPairSource b E r v i j ⟶ orbitCoordinateSource b E r v p :=
  Over.homMk (E.left.homOfLE (orbitSourcePair_le E b r v i j p hp)) (by
    change E.left.homOfLE _ ≫ (_ ≫ E.hom) = _
    rw [← Category.assoc,Scheme.homOfLE_ι]
    rfl)

theorem orbitPairRestriction_inclusion (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    orbitPairRestriction b E r v i j p hp ≫ orbitCoordinateInclusion b E r v p =
      orbitPairInclusion b E r v i j := by
  apply Over.OverMorphism.ext
  change E.left.homOfLE (orbitSourcePair_le E b r v i j p hp) ≫ (orbitSourceOpen E b r v p).ι = _
  exact Scheme.homOfLE_ι _ _

/-- Unit coordinates on every test of the same overlap. -/
theorem orbitPairCoordinate_unit (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p))
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ orbitPairSource b E r v i j) :
    IsUnit (coneCoordinates b ((q ≫ orbitPairInclusion b E r v i j) ≫ coneOrbit b E r v) p) := by
  have h := orbitSourceCoordinate_unit b E r v p
    (q ≫ orbitPairRestriction b E r v i j p hp)
  simpa only [Category.assoc,orbitPairRestriction_inclusion] using h

/-- Restriction of the same old p-chart to the intersection. -/
def orbitPairChart (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :=
  orbitPairRestriction b E r v i j p hp ≫ orbitChart b E r v p

/-- Both target-open inclusions and old transition retained as whole scheme maps. -/
theorem orbitPairChart_old_transition (i j : Fin n) :
    (orbitPairChart b E r v i j i (orbitOverlap_left_unit E b r v i j)).left =
      orbitSourcePairChart E b r v i j ≫ (localizationInclusion (k := k) (coordinate (k := k) i j)).left ∧
    (orbitPairChart b E r v i j j (orbitOverlap_right_unit E b r v i j)).left =
      orbitSourcePairOppositeChart E b r v i j ≫ (localizationInclusion (k := k) (coordinate (k := k) j i)).left ∧
    orbitSourcePairChart E b r v i j ≫ (overlapSchemeIso (k := k) i j).hom.left =
      orbitSourcePairOppositeChart E b r v i j := by
  refine ⟨?_,?_,orbitSourcePair_transition E b r v i j⟩
  · change (E.left.homOfLE (orbitSourcePair_le E b r v i j i (orbitOverlap_left_unit E b r v i j))) ≫ (orbitChart b E r v i).left = _
    rw [orbitChart,orbitNormalization_eq_old]
    exact orbitSourcePair_chart_left E b r v i j
  · change (E.left.homOfLE (orbitSourcePair_le E b r v i j j (orbitOverlap_right_unit E b r v i j))) ≫ (orbitChart b E r v j).left = _
    rw [orbitChart,orbitNormalization_eq_old]
    exact orbitSourcePair_chart_right E b r v i j

theorem orbitSourceOpen_preimage_of_coordinate_unit {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ E) (i : Fin n) (hi : IsUnit (coneCoordinates b (q ≫ coneOrbit b E r v) i)) :
    q.left ⁻¹ᵁ orbitSourceOpen E b r v i = ⊤ := by
  have hp := coneOrbit_preimage_coordinate b E r v i
  change (coneOrbit b E r v).left ⁻¹ᵁ coneCoordinateOpen b i = _ at hp
  rw [← hp,← Scheme.Hom.comp_preimage]
  change (q ≫ coneOrbit b E r v).left ⁻¹ᵁ coneCoordinateOpen b i = ⊤
  rw [coneCoordinateOpen,coneCoordinateOpen_preimage,X.left.basicOpen_of_isUnit hi]

/-- Lift through the same two-coordinate source intersection. -/
def orbitPairLift {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ E) (i j : Fin n)
    (hi : IsUnit (coneCoordinates b (q ≫ coneOrbit b E r v) i))
    (hj : IsUnit (coneCoordinates b (q ≫ coneOrbit b E r v) j)) :
    X ⟶ orbitPairSource b E r v i j :=
  Over.homMk (IsOpenImmersion.lift (orbitSourcePairOpen E b r v i j).ι q.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change x ∈ q.left ⁻¹ᵁ orbitSourcePairOpen E b r v i j
    rw [orbitSourcePair_intersection,Scheme.Hom.preimage_inf,
      orbitSourceOpen_preimage_of_coordinate_unit b E r v q i hi,orbitSourceOpen_preimage_of_coordinate_unit b E r v q j hj,inf_top_eq]
    trivial)) (by
      change IsOpenImmersion.lift _ _ _ ≫ (_ ≫ _) = _
      rw [← Category.assoc,IsOpenImmersion.lift_fac]
      exact Over.w q)

theorem orbitPairLift_fac {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ E) (i j : Fin n)
    (hi : IsUnit (coneCoordinates b (q ≫ coneOrbit b E r v) i))
    (hj : IsUnit (coneCoordinates b (q ≫ coneOrbit b E r v) j)) :
    orbitPairLift b E r v q i j hi hj ≫ orbitPairInclusion b E r v i j = q := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

variable (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H]
  (jH : H ⟶ E) [IsMonHom jH] [Mono jH] (hv : PrimitiveProjective.Primitive v)
  (hs : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E),
    RepresentationProjectiveOrbit.orbitClass E b r v hv X p =
      RepresentationProjectiveOrbit.baseClass v hv X ↔ ∃! h : X ⟶ H,h ≫ jH = p)

include hs in
/-- Same right translation preserves the source overlap. -/
def orbitPairRightAction (i j : Fin n) : orbitPairSource b E r v i j ⊗ H ⟶
    orbitPairSource b E r v i j :=
  orbitPairLift b E r v
    ((fst _ _ ≫ orbitPairInclusion b E r v i j) * (snd _ _ ≫ jH)) i j (by
      rw [coneOrbit_right b E H r jH v hv (chartStabilizer_line b E r v H jH hv hs),coneRescale_coordinates]
      exact (lineUnit b E H r jH v hv (chartStabilizer_line b E r v H jH hv hs) (snd _ _)).isUnit.mul
        (orbitPairCoordinate_unit b E r v i j i (orbitOverlap_left_unit E b r v i j) (fst _ _))) (by
      rw [coneOrbit_right b E H r jH v hv (chartStabilizer_line b E r v H jH hv hs),coneRescale_coordinates]
      exact (lineUnit b E H r jH v hv (chartStabilizer_line b E r v H jH hv hs) (snd _ _)).isUnit.mul
        (orbitPairCoordinate_unit b E r v i j j (orbitOverlap_right_unit E b r v i j) (fst _ _)))

include hs in
theorem orbitPairRightAction_inclusion (i j : Fin n) :
    orbitPairRightAction b E r v H jH hv hs i j ≫ orbitPairInclusion b E r v i j =
      (fst _ _ ≫ orbitPairInclusion b E r v i j) * (snd _ _ ≫ jH) :=
  orbitPairLift_fac b E r v _ i j _ _

include hs in
/-- Restriction on both projections agrees with previous regular right action. -/
theorem orbitPairRightAction_restrict (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    orbitPairRightAction b E r v H jH hv hs i j ≫ orbitPairRestriction b E r v i j p hp =
      (orbitPairRestriction b E r v i j p hp ⊗ₘ 𝟙 H) ≫
        orbitSourceRightAction b E H r jH v hv (chartStabilizer_line b E r v H jH hv hs) p := by
  letI := orbitCoordinateInclusion_mono b E r v p
  apply (cancel_mono (orbitCoordinateInclusion b E r v p)).mp
  rw [Category.assoc,orbitPairRestriction_inclusion,orbitPairRightAction_inclusion,
    Category.assoc,orbitSourceRightAction_triangle,MonObj.comp_mul]
  simp only [← Category.assoc]
  rw [tensorHom_fst,tensorHom_snd,Category.comp_id,Category.assoc,
    orbitPairRestriction_inclusion]

include hs in
/-- Whole previous chart invariance remains true on the same source overlap. -/
theorem orbitPairRightAction_chart (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    orbitPairRightAction b E r v H jH hv hs i j ≫ orbitPairChart b E r v i j p hp =
      fst (orbitPairSource b E r v i j) H ≫ orbitPairChart b E r v i j p hp := by
  change _ ≫ (_ ≫ orbitChart b E r v p) = _ ≫ (_ ≫ orbitChart b E r v p)
  rw [← Category.assoc,orbitPairRightAction_restrict,Category.assoc]
  have h := orbitSourceRightAction_chart b E H r jH v hv (chartStabilizer_line b E r v H jH hv hs) p
  change _ ≫ orbitChart b E r v p = _ ≫ orbitChart b E r v p at h
  rw [h,← Category.assoc,tensorHom_fst,Category.assoc]

include hs in
/-- Every overlap pair retains the UNIQUE subgroup difference. -/
theorem orbitPairChart_fibres (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p))
    (X : Over (NaiveOrthogonal.Base (A := k))) (q z : X ⟶ orbitPairSource b E r v i j) :
    q ≫ orbitPairChart b E r v i j p hp = z ≫ orbitPairChart b E r v i j p hp ↔
    ∃! h : X ⟶ H,h ≫ jH = (q ≫ orbitPairInclusion b E r v i j)⁻¹ *
      (z ≫ orbitPairInclusion b E r v i j) := by
  have h := orbitChart_fibres b E r v H jH hv hs p X
    (q ≫ orbitPairRestriction b E r v i j p hp)
    (z ≫ orbitPairRestriction b E r v i j p hp)
  simpa only [orbitPairChart,Category.assoc,orbitPairRestriction_inclusion] using h

include hs in
/-- Overlap chart kernel pair, with the same source intersection and subgroup. -/
def orbitPairKernelIso (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    orbitPairSource b E r v i j ⊗ H ≅
      pullback (orbitPairChart b E r v i j p hp) (orbitPairChart b E r v i j p hp) := by
  letI := orbitPairInclusion_mono b E r v i j
  exact OrbitChartKernelPair.iso jH (orbitPairInclusion b E r v i j)
    (orbitPairChart b E r v i j p hp) (orbitPairRightAction b E r v H jH hv hs i j)
    (ha := orbitPairRightAction_inclusion b E r v H jH hv hs i j)
    (hf := orbitPairRightAction_chart b E r v H jH hv hs i j p hp)
    (hF := fun X q z h => (orbitPairChart_fibres b E r v H jH hv hs i j p hp X q z).mp h)

include hs in
theorem orbitPairKernelIso_fst (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    (orbitPairKernelIso b E r v H jH hv hs i j p hp).hom ≫
      pullback.fst _ _ = fst _ _ := pullback.lift_fst _ _ _

include hs in
theorem orbitPairKernelIso_snd (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    (orbitPairKernelIso b E r v H jH hv hs i j p hp).hom ≫
      pullback.snd _ _ = orbitPairRightAction b E r v H jH hv hs i j := pullback.lift_snd _ _ _

/-- Restriction map on kernel pairs, retaining both projections. -/
def orbitPairKernelRestriction (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    pullback (orbitPairChart b E r v i j p hp) (orbitPairChart b E r v i j p hp) ⟶
      pullback (orbitChart b E r v p) (orbitChart b E r v p) :=
  pullback.lift (pullback.fst _ _ ≫ orbitPairRestriction b E r v i j p hp)
    (pullback.snd _ _ ≫ orbitPairRestriction b E r v i j p hp) (by
      simpa only [Category.assoc,orbitPairChart] using
        (pullback.condition (f := orbitPairChart b E r v i j p hp) (g := orbitPairChart b E r v i j p hp)))

theorem orbitPairKernelRestriction_fst (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    orbitPairKernelRestriction b E r v i j p hp ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ orbitPairRestriction b E r v i j p hp := pullback.lift_fst _ _ _

theorem orbitPairKernelRestriction_snd (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    orbitPairKernelRestriction b E r v i j p hp ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ orbitPairRestriction b E r v i j p hp := pullback.lift_snd _ _ _

include hs in
/-- Entire comparison square with the same single-chart kernel pair. -/
theorem orbitPairKernel_square (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    (orbitPairRestriction b E r v i j p hp ⊗ₘ 𝟙 H) ≫
      (orbitChartKernelPairIso b E r v H jH hv hs p).hom =
    (orbitPairKernelIso b E r v H jH hv hs i j p hp).hom ≫
      orbitPairKernelRestriction b E r v i j p hp := by
  apply pullback.hom_ext
  · rw [Category.assoc,orbitChartKernelPairIso_fst,tensorHom_fst,
      Category.assoc,orbitPairKernelRestriction_fst,← Category.assoc,orbitPairKernelIso_fst]
  · rw [Category.assoc,orbitChartKernelPairIso_snd,
      Category.assoc,orbitPairKernelRestriction_snd,← Category.assoc,orbitPairKernelIso_snd]
    exact (orbitPairRightAction_restrict b E r v H jH hv hs i j p hp).symm

include hs in
/-- Both inverse comparisons retain the canonical restrictions. -/
theorem orbitPairKernel_square_inverse (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    orbitPairKernelRestriction b E r v i j p hp ≫
      (orbitChartKernelPairIso b E r v H jH hv hs p).inv =
    (orbitPairKernelIso b E r v H jH hv hs i j p hp).inv ≫
      (orbitPairRestriction b E r v i j p hp ⊗ₘ 𝟙 H) := by
  apply (cancel_epi (orbitPairKernelIso b E r v H jH hv hs i j p hp).hom).mp
  rw [← Category.assoc,← orbitPairKernel_square,Category.assoc,Iso.hom_inv_id,Category.comp_id,
    ← Category.assoc,Iso.hom_inv_id,Category.id_comp]

include hs in
/-- The overlap inverse retains the same subgroup difference. -/
theorem orbitPairKernelIso_difference (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    (orbitPairKernelIso b E r v H jH hv hs i j p hp).inv ≫ (snd _ _ ≫ jH) =
      (pullback.fst (orbitPairChart b E r v i j p hp) _ ≫ orbitPairInclusion b E r v i j)⁻¹ *
      (pullback.snd (orbitPairChart b E r v i j p hp) _ ≫ orbitPairInclusion b E r v i j) := by
  letI := orbitPairInclusion_mono b E r v i j
  simp only [orbitPairKernelIso,OrbitChartKernelPair.iso,OrbitChartKernelPair.fromPair,
    lift_snd_assoc,OrbitChartKernelPair.differenceLift_inclusion,OrbitChartKernelPair.difference]

include hs in
/-- Change of old chart on the same intersection, via the same subgroup pair. -/
def orbitPairKernelTransition (i j p q : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p))
    (hq : IsUnit (orbitOverlapCoordinates E b r v i j q)) :
    pullback (orbitPairChart b E r v i j p hp) (orbitPairChart b E r v i j p hp) ≅
      pullback (orbitPairChart b E r v i j q hq) (orbitPairChart b E r v i j q hq) :=
  (orbitPairKernelIso b E r v H jH hv hs i j p hp).symm.trans
    (orbitPairKernelIso b E r v H jH hv hs i j q hq)

include hs in
/-- Both canonical projections are literally preserved by chart change. -/
theorem orbitPairKernelTransition_projections (i j p q : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p))
    (hq : IsUnit (orbitOverlapCoordinates E b r v i j q)) :
    (orbitPairKernelTransition b E r v H jH hv hs i j p q hp hq).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ∧
    (orbitPairKernelTransition b E r v H jH hv hs i j p q hp hq).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ := by
  constructor
  · apply (cancel_epi (orbitPairKernelIso b E r v H jH hv hs i j p hp).hom).mp
    simp only [orbitPairKernelTransition,Iso.trans_hom,Iso.symm_hom,
      Category.assoc,orbitPairKernelIso_fst]
    rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  · apply (cancel_epi (orbitPairKernelIso b E r v H jH hv hs i j p hp).hom).mp
    simp only [orbitPairKernelTransition,Iso.trans_hom,Iso.symm_hom,
      Category.assoc,orbitPairKernelIso_snd]
    rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp]

include hs in
/-- The inverse pair, hence the genuine Borel difference, is independent of the chart. -/
theorem orbitPairKernelTransition_inverse (i j p q : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p))
    (hq : IsUnit (orbitOverlapCoordinates E b r v i j q)) :
    (orbitPairKernelTransition b E r v H jH hv hs i j p q hp hq).hom ≫
      (orbitPairKernelIso b E r v H jH hv hs i j q hq).inv =
    (orbitPairKernelIso b E r v H jH hv hs i j p hp).inv := by
  simp only [orbitPairKernelTransition,Iso.trans_hom,Iso.symm_hom,
    Category.assoc,Iso.hom_inv_id,Category.comp_id]

end LocalDensityMass.RepresentationProjectiveCharts
