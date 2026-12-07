import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPairOverlap

/-! Triple intersections and coherence of same chart
kernel pairs. All target charts/transitions are the existing ones. -/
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

/-- The three old indices; repeated indices are allowed. -/
def orbitTripleIndex (i j l : Fin n) (s : Fin 3) : Fin n := ![i,j,l] s

/-- LITERALLY the old pair open intersected with the third open. -/
def orbitTripleOpen (i j l : Fin n) : E.left.Opens :=
  orbitSourcePairOpen E b r v i j ⊓ orbitSourceOpen E b r v l

abbrev orbitTripleSource (i j l : Fin n) : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk ((orbitTripleOpen b E r v i j l).ι ≫ E.hom)

def orbitTripleInclusion (i j l : Fin n) : orbitTripleSource b E r v i j l ⟶ E :=
  Over.homMk (orbitTripleOpen b E r v i j l).ι rfl

theorem orbitTripleInclusion_mono (i j l : Fin n) : Mono (orbitTripleInclusion b E r v i j l) := by
  constructor
  intro X p q h
  apply Over.OverMorphism.ext
  exact (cancel_mono (orbitTripleOpen b E r v i j l).ι).mp (congrArg (fun f => f.left) h)

theorem orbitTripleOpen_le (i j l : Fin n) (s : Fin 3) :
    orbitTripleOpen b E r v i j l ≤ orbitSourceOpen E b r v (orbitTripleIndex i j l s) := by
  fin_cases s
  · exact (inf_le_left : orbitTripleOpen b E r v i j l ≤ _).trans
      (by rw [orbitSourcePair_intersection]; exact inf_le_left)
  · exact (inf_le_left : orbitTripleOpen b E r v i j l ≤ _).trans
      (by rw [orbitSourcePair_intersection]; exact inf_le_right)
  · exact inf_le_right

/-- Canonical homOfLE with the structural map. -/
def orbitTripleRestriction (i j l : Fin n) (s : Fin 3) :
    orbitTripleSource b E r v i j l ⟶ orbitCoordinateSource b E r v (orbitTripleIndex i j l s) :=
  Over.homMk (E.left.homOfLE (orbitTripleOpen_le b E r v i j l s)) (by
    change E.left.homOfLE _ ≫ (_ ≫ E.hom) = _
    rw [← Category.assoc,Scheme.homOfLE_ι]
    rfl)

theorem orbitTripleRestriction_inclusion (i j l : Fin n) (s : Fin 3) :
    orbitTripleRestriction b E r v i j l s ≫
      orbitCoordinateInclusion b E r v (orbitTripleIndex i j l s) =
    orbitTripleInclusion b E r v i j l := by
  apply Over.OverMorphism.ext
  exact Scheme.homOfLE_ι _ (orbitTripleOpen_le b E r v i j l s)

/-- Every test retains all three receiving coordinate units. -/
theorem orbitTripleCoordinate_unit (i j l : Fin n) (s : Fin 3)
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ orbitTripleSource b E r v i j l) :
    IsUnit (coneCoordinates b ((q ≫ orbitTripleInclusion b E r v i j l) ≫ coneOrbit b E r v)
      (orbitTripleIndex i j l s)) := by
  have h := orbitSourceCoordinate_unit b E r v (orbitTripleIndex i j l s)
    (q ≫ orbitTripleRestriction b E r v i j l s)
  simpa only [Category.assoc,orbitTripleRestriction_inclusion] using h

/-- Regular lift through the common open. -/
def orbitTripleLift {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ E) (i j l : Fin n)
    (hu : ∀ s : Fin 3, IsUnit (coneCoordinates b (q ≫ coneOrbit b E r v) (orbitTripleIndex i j l s))) :
    X ⟶ orbitTripleSource b E r v i j l :=
  Over.homMk (IsOpenImmersion.lift (orbitTripleOpen b E r v i j l).ι q.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change x ∈ q.left ⁻¹ᵁ orbitTripleOpen b E r v i j l
    rw [orbitTripleOpen,orbitSourcePair_intersection,Scheme.Hom.preimage_inf,Scheme.Hom.preimage_inf,
      orbitSourceOpen_preimage_of_coordinate_unit b E r v q i (hu 0),
      orbitSourceOpen_preimage_of_coordinate_unit b E r v q j (hu 1),
      orbitSourceOpen_preimage_of_coordinate_unit b E r v q l (hu 2),inf_top_eq,inf_top_eq]
    trivial)) (by
      change IsOpenImmersion.lift _ _ _ ≫ (_ ≫ _) = _
      rw [← Category.assoc,IsOpenImmersion.lift_fac]
      exact Over.w q)

theorem orbitTripleLift_fac {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ E) (i j l : Fin n)
    (hu : ∀ s : Fin 3, IsUnit (coneCoordinates b (q ≫ coneOrbit b E r v) (orbitTripleIndex i j l s))) :
    orbitTripleLift b E r v q i j l hu ≫ orbitTripleInclusion b E r v i j l = q := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

def orbitTripleChart (i j l : Fin n) (s : Fin 3) :=
  orbitTripleRestriction b E r v i j l s ≫ orbitChart b E r v (orbitTripleIndex i j l s)

/-- Restriction to ANY old pair of the three source opens. -/
def orbitTriplePairRestriction (i j l : Fin n) (s t : Fin 3) :
    orbitTripleSource b E r v i j l ⟶
      orbitPairSource b E r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) :=
  Over.homMk (E.left.homOfLE (by
    rw [orbitSourcePair_intersection]
    exact le_inf (orbitTripleOpen_le b E r v i j l s) (orbitTripleOpen_le b E r v i j l t))) (by
      change E.left.homOfLE _ ≫ (_ ≫ E.hom) = _
      rw [← Category.assoc,Scheme.homOfLE_ι]
      rfl)

theorem orbitTriplePairRestriction_inclusion (i j l : Fin n) (s t : Fin 3) :
    orbitTriplePairRestriction b E r v i j l s t ≫
      orbitPairInclusion b E r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) =
    orbitTripleInclusion b E r v i j l := by
  apply Over.OverMorphism.ext
  change E.left.homOfLE (show orbitTripleOpen b E r v i j l ≤
    orbitSourcePairOpen E b r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) from by
      rw [orbitSourcePair_intersection]
      exact le_inf (orbitTripleOpen_le b E r v i j l s) (orbitTripleOpen_le b E r v i j l t)) ≫
    (orbitSourcePairOpen E b r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)).ι = _
  exact Scheme.homOfLE_ι _ _

/-- Canonical restriction through an old pair agrees with the single open. -/
theorem orbitTriplePairRestriction_coordinate (i j l : Fin n) (s t p : Fin 3)
    (hp : IsUnit (orbitOverlapCoordinates E b r v
      (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) (orbitTripleIndex i j l p))) :
    orbitTriplePairRestriction b E r v i j l s t ≫
      orbitPairRestriction b E r v _ _ _ hp = orbitTripleRestriction b E r v i j l p := by
  letI := orbitCoordinateInclusion_mono b E r v (orbitTripleIndex i j l p)
  apply (cancel_mono (orbitCoordinateInclusion b E r v (orbitTripleIndex i j l p))).mp
  rw [Category.assoc,orbitPairRestriction_inclusion,
    orbitTriplePairRestriction_inclusion,orbitTripleRestriction_inclusion]

/-- Whole charts restrict through the old pair by exact morphism equality. -/
theorem orbitTriplePairRestriction_chart (i j l : Fin n) (s t p : Fin 3)
    (hp : IsUnit (orbitOverlapCoordinates E b r v
      (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) (orbitTripleIndex i j l p))) :
    orbitTriplePairRestriction b E r v i j l s t ≫ orbitPairChart b E r v _ _ _ hp =
      orbitTripleChart b E r v i j l p := by
  rw [orbitPairChart,← Category.assoc,orbitTriplePairRestriction_coordinate]
  rfl

/-- Both old localization inclusions and whole transition restrict to same common source. -/
theorem orbitTripleChart_old_transition (i j l : Fin n) (s t : Fin 3) :
    (orbitTripleChart b E r v i j l s).left =
      (orbitTriplePairRestriction b E r v i j l s t).left ≫
      orbitSourcePairChart E b r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) ≫
      (localizationInclusion (k := k) (coordinate (k := k) (orbitTripleIndex i j l s) (orbitTripleIndex i j l t))).left ∧
    (orbitTripleChart b E r v i j l t).left =
      (orbitTriplePairRestriction b E r v i j l s t).left ≫
      orbitSourcePairOppositeChart E b r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) ≫
      (localizationInclusion (k := k) (coordinate (k := k) (orbitTripleIndex i j l t) (orbitTripleIndex i j l s))).left ∧
    (orbitTriplePairRestriction b E r v i j l s t).left ≫
      orbitSourcePairChart E b r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) ≫
      (overlapSchemeIso (k := k) (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)).hom.left =
    (orbitTriplePairRestriction b E r v i j l s t).left ≫
      orbitSourcePairOppositeChart E b r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) := by
  have h := orbitPairChart_old_transition b E r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)
  refine ⟨?_,?_,?_⟩
  · rw [← orbitTriplePairRestriction_chart b E r v i j l s t s
      (orbitOverlap_left_unit E b r v _ _),Over.comp_left,h.1]
  · rw [← orbitTriplePairRestriction_chart b E r v i j l s t t
      (orbitOverlap_right_unit E b r v _ _),Over.comp_left,h.2.1]
  · rw [orbitSourcePair_transition]

variable (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H]
  (jH : H ⟶ E) [IsMonHom jH] [Mono jH] (hv : PrimitiveProjective.Primitive v)
  (hs : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E),
    RepresentationProjectiveOrbit.orbitClass E b r v hv X p =
      RepresentationProjectiveOrbit.baseClass v hv X ↔ ∃! h : X ⟶ H,h ≫ jH = p)

include hs in
def orbitTripleRightAction (i j l : Fin n) : orbitTripleSource b E r v i j l ⊗ H ⟶
    orbitTripleSource b E r v i j l :=
  orbitTripleLift b E r v
    ((fst _ _ ≫ orbitTripleInclusion b E r v i j l) * (snd _ _ ≫ jH)) i j l (by
      intro s
      rw [coneOrbit_right b E H r jH v hv (chartStabilizer_line b E r v H jH hv hs),coneRescale_coordinates]
      exact (lineUnit b E H r jH v hv (chartStabilizer_line b E r v H jH hv hs) (snd _ _)).isUnit.mul
        (orbitTripleCoordinate_unit b E r v i j l s (fst _ _)))

include hs in
theorem orbitTripleRightAction_inclusion (i j l : Fin n) :
    orbitTripleRightAction b E r v H jH hv hs i j l ≫ orbitTripleInclusion b E r v i j l =
      (fst _ _ ≫ orbitTripleInclusion b E r v i j l) * (snd _ _ ≫ jH) :=
  orbitTripleLift_fac b E r v _ i j l _

include hs in
theorem orbitTripleRightAction_restrict (i j l : Fin n) (s : Fin 3) :
    orbitTripleRightAction b E r v H jH hv hs i j l ≫ orbitTripleRestriction b E r v i j l s =
      (orbitTripleRestriction b E r v i j l s ⊗ₘ 𝟙 H) ≫
        orbitSourceRightAction b E H r jH v hv (chartStabilizer_line b E r v H jH hv hs) (orbitTripleIndex i j l s) := by
  letI := orbitCoordinateInclusion_mono b E r v (orbitTripleIndex i j l s)
  apply (cancel_mono (orbitCoordinateInclusion b E r v (orbitTripleIndex i j l s))).mp
  rw [Category.assoc,orbitTripleRestriction_inclusion,orbitTripleRightAction_inclusion,
    Category.assoc,orbitSourceRightAction_triangle,MonObj.comp_mul]
  simp only [← Category.assoc]
  rw [tensorHom_fst,tensorHom_snd,Category.comp_id,Category.assoc,orbitTripleRestriction_inclusion]

include hs in
theorem orbitTripleRightAction_chart (i j l : Fin n) (s : Fin 3) :
    orbitTripleRightAction b E r v H jH hv hs i j l ≫ orbitTripleChart b E r v i j l s =
      fst _ _ ≫ orbitTripleChart b E r v i j l s := by
  change _ ≫ (_ ≫ orbitChart b E r v _) = _ ≫ (_ ≫ orbitChart b E r v _)
  rw [← Category.assoc,orbitTripleRightAction_restrict,Category.assoc]
  have h := orbitSourceRightAction_chart b E H r jH v hv (chartStabilizer_line b E r v H jH hv hs) (orbitTripleIndex i j l s)
  change _ ≫ orbitChart b E r v _ = _ ≫ orbitChart b E r v _ at h
  rw [h,← Category.assoc,tensorHom_fst,Category.assoc]

include hs in
def orbitTripleKernelIso (i j l : Fin n) (s : Fin 3) :
    orbitTripleSource b E r v i j l ⊗ H ≅
      pullback (orbitTripleChart b E r v i j l s) (orbitTripleChart b E r v i j l s) := by
  letI := orbitTripleInclusion_mono b E r v i j l
  apply OrbitChartKernelPair.iso jH (orbitTripleInclusion b E r v i j l)
    (orbitTripleChart b E r v i j l s) (orbitTripleRightAction b E r v H jH hv hs i j l)
    (ha := orbitTripleRightAction_inclusion b E r v H jH hv hs i j l)
    (hf := orbitTripleRightAction_chart b E r v H jH hv hs i j l s)
  intro X p q h
  have he := orbitChart_fibres b E r v H jH hv hs (orbitTripleIndex i j l s) X
    (p ≫ orbitTripleRestriction b E r v i j l s) (q ≫ orbitTripleRestriction b E r v i j l s)
  simpa only [Category.assoc,orbitTripleRestriction_inclusion] using
    he.mp (by simpa only [orbitTripleChart,Category.assoc] using h)

include hs in
theorem orbitTripleKernelIso_projections (i j l : Fin n) (s : Fin 3) :
    (orbitTripleKernelIso b E r v H jH hv hs i j l s).hom ≫ pullback.fst _ _ = fst _ _ ∧
    (orbitTripleKernelIso b E r v H jH hv hs i j l s).hom ≫ pullback.snd _ _ =
      orbitTripleRightAction b E r v H jH hv hs i j l :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

include hs in
def orbitTripleKernelTransition (i j l : Fin n) (s t : Fin 3) :=
  (orbitTripleKernelIso b E r v H jH hv hs i j l s).symm.trans
    (orbitTripleKernelIso b E r v H jH hv hs i j l t)

include hs in
theorem orbitTripleKernelTransition_projections (i j l : Fin n) (s t : Fin 3) :
    (orbitTripleKernelTransition b E r v H jH hv hs i j l s t).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitTripleKernelTransition b E r v H jH hv hs i j l s t).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  constructor
  · apply (cancel_epi (orbitTripleKernelIso b E r v H jH hv hs i j l s).hom).mp
    simp only [orbitTripleKernelTransition,Iso.trans_hom,Iso.symm_hom,Category.assoc,
      (orbitTripleKernelIso_projections b E r v H jH hv hs i j l t).1,
      (orbitTripleKernelIso_projections b E r v H jH hv hs i j l s).1]
    rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  · apply (cancel_epi (orbitTripleKernelIso b E r v H jH hv hs i j l s).hom).mp
    simp only [orbitTripleKernelTransition,Iso.trans_hom,Iso.symm_hom,Category.assoc,
      (orbitTripleKernelIso_projections b E r v H jH hv hs i j l t).2,
      (orbitTripleKernelIso_projections b E r v H jH hv hs i j l s).2]
    rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp]

include hs in
theorem orbitTripleKernelTransition_inverse (i j l : Fin n) (s t : Fin 3) :
    (orbitTripleKernelTransition b E r v H jH hv hs i j l s t).hom ≫
      (orbitTripleKernelIso b E r v H jH hv hs i j l t).inv =
      (orbitTripleKernelIso b E r v H jH hv hs i j l s).inv := by
  simp only [orbitTripleKernelTransition,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]

include hs in
theorem orbitTripleKernelTransition_id (i j l : Fin n) (s : Fin 3) :
    (orbitTripleKernelTransition b E r v H jH hv hs i j l s s).hom = 𝟙 _ :=
  Iso.inv_hom_id _

include hs in
theorem orbitTripleKernelTransition_cocycle (i j l : Fin n) (s t w : Fin 3) :
    (orbitTripleKernelTransition b E r v H jH hv hs i j l s t).hom ≫
      (orbitTripleKernelTransition b E r v H jH hv hs i j l t w).hom =
      (orbitTripleKernelTransition b E r v H jH hv hs i j l s w).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc,
      (orbitTripleKernelTransition_projections b E r v H jH hv hs i j l t w).1,
      (orbitTripleKernelTransition_projections b E r v H jH hv hs i j l s t).1,
      (orbitTripleKernelTransition_projections b E r v H jH hv hs i j l s w).1]
  · rw [Category.assoc,
      (orbitTripleKernelTransition_projections b E r v H jH hv hs i j l t w).2,
      (orbitTripleKernelTransition_projections b E r v H jH hv hs i j l s t).2,
      (orbitTripleKernelTransition_projections b E r v H jH hv hs i j l s w).2]

include hs in
/-- Same difference on the entire universal restricted-chart kernel pair. -/
theorem orbitTripleKernelIso_difference (i j l : Fin n) (s : Fin 3) :
    (orbitTripleKernelIso b E r v H jH hv hs i j l s).inv ≫ (snd _ _ ≫ jH) =
      (pullback.fst (orbitTripleChart b E r v i j l s) _ ≫ orbitTripleInclusion b E r v i j l)⁻¹ *
      (pullback.snd (orbitTripleChart b E r v i j l s) _ ≫ orbitTripleInclusion b E r v i j l) := by
  letI := orbitTripleInclusion_mono b E r v i j l
  simp only [orbitTripleKernelIso,OrbitChartKernelPair.iso,OrbitChartKernelPair.fromPair,
    lift_snd_assoc,OrbitChartKernelPair.differenceLift_inclusion,OrbitChartKernelPair.difference]

/-- Both canonical projections restrict to the same old pair kernel pair. -/
def orbitTripleKernelPairRestriction (i j l : Fin n) (s t p : Fin 3)
    (hp : IsUnit (orbitOverlapCoordinates E b r v
      (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) (orbitTripleIndex i j l p))) :
    pullback (orbitTripleChart b E r v i j l p) (orbitTripleChart b E r v i j l p) ⟶
      pullback (orbitPairChart b E r v _ _ _ hp) (orbitPairChart b E r v _ _ _ hp) :=
  pullback.lift (pullback.fst _ _ ≫ orbitTriplePairRestriction b E r v i j l s t)
    (pullback.snd _ _ ≫ orbitTriplePairRestriction b E r v i j l s t) (by
      rw [Category.assoc,orbitTriplePairRestriction_chart,
        Category.assoc,orbitTriplePairRestriction_chart]
      exact pullback.condition)

theorem orbitTripleKernelPairRestriction_fst (i j l : Fin n) (s t p : Fin 3)
    (hp : IsUnit (orbitOverlapCoordinates E b r v
      (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) (orbitTripleIndex i j l p))) :
    orbitTripleKernelPairRestriction b E r v i j l s t p hp ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ orbitTriplePairRestriction b E r v i j l s t := pullback.lift_fst _ _ _

theorem orbitTripleKernelPairRestriction_snd (i j l : Fin n) (s t p : Fin 3)
    (hp : IsUnit (orbitOverlapCoordinates E b r v
      (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) (orbitTripleIndex i j l p))) :
    orbitTripleKernelPairRestriction b E r v i j l s t p hp ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ orbitTriplePairRestriction b E r v i j l s t := pullback.lift_snd _ _ _

include hs in
/-- Right restrictions to every old pair commute on the entire product. -/
theorem orbitTripleRightAction_pair (i j l : Fin n) (s t : Fin 3) :
    orbitTripleRightAction b E r v H jH hv hs i j l ≫ orbitTriplePairRestriction b E r v i j l s t =
      (orbitTriplePairRestriction b E r v i j l s t ⊗ₘ 𝟙 H) ≫
        orbitPairRightAction b E r v H jH hv hs (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) := by
  letI := orbitPairInclusion_mono b E r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)
  apply (cancel_mono (orbitPairInclusion b E r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t))).mp
  rw [Category.assoc,orbitTriplePairRestriction_inclusion,orbitTripleRightAction_inclusion,
    Category.assoc,orbitPairRightAction_inclusion,MonObj.comp_mul]
  simp only [← Category.assoc]
  rw [tensorHom_fst,tensorHom_snd,Category.comp_id,Category.assoc,orbitTriplePairRestriction_inclusion]

include hs in
/-- Whole comparison square with each old pair kernel comparison. -/
theorem orbitTripleKernel_pair_square (i j l : Fin n) (s t p : Fin 3)
    (hp : IsUnit (orbitOverlapCoordinates E b r v
      (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) (orbitTripleIndex i j l p))) :
    (orbitTriplePairRestriction b E r v i j l s t ⊗ₘ 𝟙 H) ≫
      (orbitPairKernelIso b E r v H jH hv hs _ _ _ hp).hom =
    (orbitTripleKernelIso b E r v H jH hv hs i j l p).hom ≫
      orbitTripleKernelPairRestriction b E r v i j l s t p hp := by
  apply pullback.hom_ext
  · rw [Category.assoc,orbitPairKernelIso_fst,tensorHom_fst,
      Category.assoc,orbitTripleKernelPairRestriction_fst,← Category.assoc,
      (orbitTripleKernelIso_projections b E r v H jH hv hs i j l p).1]
  · rw [Category.assoc,orbitPairKernelIso_snd,
      Category.assoc,orbitTripleKernelPairRestriction_snd,← Category.assoc,
      (orbitTripleKernelIso_projections b E r v H jH hv hs i j l p).2]
    exact (orbitTripleRightAction_pair b E r v H jH hv hs i j l s t).symm

include hs in
/-- Whole inverse comparison square with the same old pair kernel comparison. -/
theorem orbitTripleKernel_pair_square_inverse (i j l : Fin n) (s t p : Fin 3)
    (hp : IsUnit (orbitOverlapCoordinates E b r v
      (orbitTripleIndex i j l s) (orbitTripleIndex i j l t) (orbitTripleIndex i j l p))) :
    orbitTripleKernelPairRestriction b E r v i j l s t p hp ≫
      (orbitPairKernelIso b E r v H jH hv hs _ _ _ hp).inv =
    (orbitTripleKernelIso b E r v H jH hv hs i j l p).inv ≫
      (orbitTriplePairRestriction b E r v i j l s t ⊗ₘ 𝟙 H) := by
  apply (cancel_epi (orbitTripleKernelIso b E r v H jH hv hs i j l p).hom).mp
  rw [← Category.assoc,← orbitTripleKernel_pair_square,Category.assoc,Iso.hom_inv_id,Category.comp_id,
    ← Category.assoc,Iso.hom_inv_id,Category.id_comp]

include hs in
/-- The triple-chart change restricts to the same previous pair chart change. -/
theorem orbitTripleKernelTransition_restrict (i j l : Fin n) (s t : Fin 3) :
    (orbitTripleKernelTransition b E r v H jH hv hs i j l s t).hom ≫
      orbitTripleKernelPairRestriction b E r v i j l s t t (orbitOverlap_right_unit E b r v _ _) =
    orbitTripleKernelPairRestriction b E r v i j l s t s (orbitOverlap_left_unit E b r v _ _) ≫
      (orbitPairKernelTransition b E r v H jH hv hs _ _ _ _
        (orbitOverlap_left_unit E b r v _ _) (orbitOverlap_right_unit E b r v _ _)).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc,orbitTripleKernelPairRestriction_fst,← Category.assoc,
      (orbitTripleKernelTransition_projections b E r v H jH hv hs i j l s t).1,
      Category.assoc,(orbitPairKernelTransition_projections b E r v H jH hv hs _ _ _ _ _ _).1,
      orbitTripleKernelPairRestriction_fst]
  · rw [Category.assoc,orbitTripleKernelPairRestriction_snd,← Category.assoc,
      (orbitTripleKernelTransition_projections b E r v H jH hv hs i j l s t).2,
      Category.assoc,(orbitPairKernelTransition_projections b E r v H jH hv hs _ _ _ _ _ _).2,
      orbitTripleKernelPairRestriction_snd]

end LocalDensityMass.RepresentationProjectiveCharts
