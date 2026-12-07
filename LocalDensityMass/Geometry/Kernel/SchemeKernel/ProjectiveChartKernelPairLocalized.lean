import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPairCoherence

/-! Canonical comparison with the same old localized overlap targets.
Only cancellation of the target inclusion is used. No quotient or cover claim. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.OrbitChartKernelPair
section
variable {C : Type*} [Category* C] [HasPullbacks C] {W T U : C}
  (f : W ⟶ T) (F : W ⟶ U) (j : T ⟶ U) [Mono j] (h : f ≫ j = F)

/-- Cancelling a Mono target inclusion compares categorical pullbacks. -/
def monoTargetIso : pullback f f ≅ pullback F F where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    rw [← h,← Category.assoc,← Category.assoc,pullback.condition])
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    apply (cancel_mono j).mp
    simpa only [Category.assoc,h] using (pullback.condition (f := F) (g := F)))
  hom_inv_id := by apply pullback.hom_ext <;> simp only [Category.assoc,pullback.lift_fst,
    pullback.lift_snd,Category.id_comp]
  inv_hom_id := by apply pullback.hom_ext <;> simp only [Category.assoc,pullback.lift_fst,
    pullback.lift_snd,Category.id_comp]

theorem monoTargetIso_hom_projections :
    (monoTargetIso f F j h).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (monoTargetIso f F j h).hom ≫ pullback.snd _ _ = pullback.snd _ _ :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

theorem monoTargetIso_inv_projections :
    (monoTargetIso f F j h).inv ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (monoTargetIso f F j h).inv ≫ pullback.snd _ _ = pullback.snd _ _ :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩
end
end LocalDensityMass.OrbitChartKernelPair
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
  (b : Basis (Fin n) k V) (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)

/-- The same old localization inclusion is Mono in the base-category. -/
theorem overlapLocalizationInclusion_mono (i j : Fin n) :
    Mono (localizationInclusion (k := k) (coordinate (k := k) i j)) := by
  letI := localizationInclusion_isOpenImmersion (k := k) (coordinate (k := k) i j)
  constructor
  intro X p q h
  apply Over.OverMorphism.ext
  exact (cancel_mono (localizationInclusion (k := k) (coordinate (k := k) i j)).left).mp
    (congrArg (fun f => f.left) h)

/-- Whole old source-overlap chart, packaged over its scalar field. -/
def orbitPairLocalizedChart (i j : Fin n) :
    orbitPairSource b E r v i j ⟶ affine (A := k) (overlapRing (k := k) i j) :=
  Over.homMk (orbitSourcePairChart E b r v i j) (by
      rw [← Over.w (localizationInclusion (k := k) (coordinate (k := k) i j)),
        ← Category.assoc,← (orbitPairChart_old_transition b E r v i j).1]
      exact Over.w (orbitPairChart b E r v i j i (orbitOverlap_left_unit E b r v i j)))

/-- Whole old opposite chart on the same source, through the old target transition. -/
def orbitPairLocalizedOppositeChart (i j : Fin n) :=
  orbitPairLocalizedChart b E r v i j ≫ (overlapSchemeIso (k := k) i j).hom

theorem orbitPairLocalizedChart_old (i j : Fin n) :
    (orbitPairLocalizedChart b E r v i j).left = orbitSourcePairChart E b r v i j ∧
    (orbitPairLocalizedOppositeChart b E r v i j).left = orbitSourcePairOppositeChart E b r v i j :=
  ⟨rfl,orbitSourcePair_transition E b r v i j⟩

theorem orbitPairLocalizedChart_factors (i j : Fin n) :
    orbitPairLocalizedChart b E r v i j ≫ localizationInclusion (k := k) (coordinate (k := k) i j) =
      orbitPairChart b E r v i j i (orbitOverlap_left_unit E b r v i j) ∧
    orbitPairLocalizedOppositeChart b E r v i j ≫ localizationInclusion (k := k) (coordinate (k := k) j i) =
      orbitPairChart b E r v i j j (orbitOverlap_right_unit E b r v i j) := by
  constructor
  · apply Over.OverMorphism.ext
    exact (orbitPairChart_old_transition b E r v i j).1.symm
  · apply Over.OverMorphism.ext
    change (orbitSourcePairChart E b r v i j ≫ (overlapSchemeIso (k := k) i j).hom.left) ≫ _ = _
    rw [orbitSourcePair_transition]
    exact (orbitPairChart_old_transition b E r v i j).2.1.symm

/-- Localized-target kernel pair to the same previous ambient-target kernel pair. -/
def orbitPairLocalizedComparison (i j : Fin n) := by
  letI := overlapLocalizationInclusion_mono (k := k) i j
  exact OrbitChartKernelPair.monoTargetIso _ _ _ (orbitPairLocalizedChart_factors b E r v i j).1

def orbitPairLocalizedOppositeComparison (i j : Fin n) := by
  letI := overlapLocalizationInclusion_mono (k := k) j i
  exact OrbitChartKernelPair.monoTargetIso _ _ _ (orbitPairLocalizedChart_factors b E r v i j).2

theorem orbitPairLocalizedComparison_projections (i j : Fin n) :
    (orbitPairLocalizedComparison b E r v i j).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitPairLocalizedComparison b E r v i j).hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    (orbitPairLocalizedComparison b E r v i j).inv ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitPairLocalizedComparison b E r v i j).inv ≫ pullback.snd _ _ = pullback.snd _ _ := by
  exact ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _,pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

theorem orbitPairLocalizedOppositeComparison_projections (i j : Fin n) :
    (orbitPairLocalizedOppositeComparison b E r v i j).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitPairLocalizedOppositeComparison b E r v i j).hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    (orbitPairLocalizedOppositeComparison b E r v i j).inv ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitPairLocalizedOppositeComparison b E r v i j).inv ≫ pullback.snd _ _ = pullback.snd _ _ := by
  exact ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _,pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

/-- The old target transition induces the canonical map fixing both projections. -/
def orbitPairLocalizedTransition (i j : Fin n) :=
  OrbitChartKernelPair.monoTargetIso (orbitPairLocalizedChart b E r v i j)
    (orbitPairLocalizedOppositeChart b E r v i j) (overlapSchemeIso (k := k) i j).hom rfl

theorem orbitPairLocalizedTransition_projections (i j : Fin n) :
    (orbitPairLocalizedTransition b E r v i j).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitPairLocalizedTransition b E r v i j).hom ≫ pullback.snd _ _ = pullback.snd _ _ :=
  OrbitChartKernelPair.monoTargetIso_hom_projections _ _ _ _

/-- Same whole localized chart restricted to the previous common source. -/
def orbitTripleLocalizedChart (i j l : Fin n) (s t : Fin 3) :=
  orbitTriplePairRestriction b E r v i j l s t ≫
    orbitPairLocalizedChart b E r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)

theorem orbitTripleLocalizedChart_factors (i j l : Fin n) (s t : Fin 3) :
    orbitTripleLocalizedChart b E r v i j l s t ≫
      localizationInclusion (k := k) (coordinate (k := k) (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)) =
      orbitTripleChart b E r v i j l s := by
  rw [orbitTripleLocalizedChart,Category.assoc,
    (orbitPairLocalizedChart_factors b E r v _ _).1,orbitTriplePairRestriction_chart]

/-- Common-source localized pullback versus same previous ambient pullback. -/
def orbitTripleLocalizedComparison (i j l : Fin n) (s t : Fin 3) := by
  letI := overlapLocalizationInclusion_mono (k := k) (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)
  exact OrbitChartKernelPair.monoTargetIso _ _ _ (orbitTripleLocalizedChart_factors b E r v i j l s t)

theorem orbitTripleLocalizedComparison_projections (i j l : Fin n) (s t : Fin 3) :
    (orbitTripleLocalizedComparison b E r v i j l s t).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitTripleLocalizedComparison b E r v i j l s t).hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    (orbitTripleLocalizedComparison b E r v i j l s t).inv ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitTripleLocalizedComparison b E r v i j l s t).inv ≫ pullback.snd _ _ = pullback.snd _ _ := by
  exact ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _,pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

/-- Both common-projections restrict to the old localized pair target. -/
def orbitTripleLocalizedKernelRestriction (i j l : Fin n) (s t : Fin 3) :
    pullback (orbitTripleLocalizedChart b E r v i j l s t) (orbitTripleLocalizedChart b E r v i j l s t) ⟶
      pullback (orbitPairLocalizedChart b E r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t))
        (orbitPairLocalizedChart b E r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)) :=
  pullback.lift (pullback.fst (orbitTripleLocalizedChart b E r v i j l s t) _ ≫
      orbitTriplePairRestriction b E r v i j l s t)
    (pullback.snd (orbitTripleLocalizedChart b E r v i j l s t) _ ≫
      orbitTriplePairRestriction b E r v i j l s t) (by
    simpa only [Category.assoc,orbitTripleLocalizedChart] using
      (pullback.condition (f := orbitTripleLocalizedChart b E r v i j l s t) (g := orbitTripleLocalizedChart b E r v i j l s t)))

theorem orbitTripleLocalizedKernelRestriction_projections (i j l : Fin n) (s t : Fin 3) :
    orbitTripleLocalizedKernelRestriction b E r v i j l s t ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ orbitTriplePairRestriction b E r v i j l s t ∧
    orbitTripleLocalizedKernelRestriction b E r v i j l s t ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ orbitTriplePairRestriction b E r v i j l s t :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

/-- Entire Mono-target comparison commutes with the same previous ambient restriction. -/
theorem orbitTripleLocalizedComparison_restrict (i j l : Fin n) (s t : Fin 3) :
    orbitTripleLocalizedKernelRestriction b E r v i j l s t ≫
      (orbitPairLocalizedComparison b E r v (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)).hom =
    (orbitTripleLocalizedComparison b E r v i j l s t).hom ≫
      orbitTripleKernelPairRestriction b E r v i j l s t s (orbitOverlap_left_unit E b r v _ _) := by
  apply pullback.hom_ext
  · rw [Category.assoc,(orbitPairLocalizedComparison_projections b E r v _ _).1,
      (orbitTripleLocalizedKernelRestriction_projections b E r v i j l s t).1,
      Category.assoc,orbitTripleKernelPairRestriction_fst,← Category.assoc,
      (orbitTripleLocalizedComparison_projections b E r v i j l s t).1]
  · rw [Category.assoc,(orbitPairLocalizedComparison_projections b E r v _ _).2.1,
      (orbitTripleLocalizedKernelRestriction_projections b E r v i j l s t).2,
      Category.assoc,orbitTripleKernelPairRestriction_snd,← Category.assoc,
      (orbitTripleLocalizedComparison_projections b E r v i j l s t).2.1]

variable (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H]
  (jH : H ⟶ E) [IsMonHom jH] [Mono jH] (hv : PrimitiveProjective.Primitive v)
  (hs : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E),
    RepresentationProjectiveOrbit.orbitClass E b r v hv X p =
      RepresentationProjectiveOrbit.baseClass v hv X ↔ ∃! h : X ⟶ H,h ≫ jH = p)

include hs in
/-- Same Borel right translation identifies the localized-target kernel pair. -/
def orbitPairLocalizedKernelIso (i j : Fin n) :=
  (orbitPairKernelIso b E r v H jH hv hs i j i (orbitOverlap_left_unit E b r v i j)).trans
    (orbitPairLocalizedComparison b E r v i j).symm

include hs in
def orbitPairLocalizedOppositeKernelIso (i j : Fin n) :=
  (orbitPairKernelIso b E r v H jH hv hs i j j (orbitOverlap_right_unit E b r v i j)).trans
    (orbitPairLocalizedOppositeComparison b E r v i j).symm

include hs in
theorem orbitPairLocalizedKernelIso_projections (i j : Fin n) :
    (orbitPairLocalizedKernelIso b E r v H jH hv hs i j).hom ≫ pullback.fst _ _ = fst _ _ ∧
    (orbitPairLocalizedKernelIso b E r v H jH hv hs i j).hom ≫ pullback.snd _ _ =
      orbitPairRightAction b E r v H jH hv hs i j := by
  simp only [orbitPairLocalizedKernelIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    (orbitPairLocalizedComparison_projections b E r v i j).2.2.1,
    (orbitPairLocalizedComparison_projections b E r v i j).2.2.2,
    orbitPairKernelIso_fst,orbitPairKernelIso_snd,and_self]

include hs in
theorem orbitPairLocalizedKernel_square (i j : Fin n) :
    (orbitPairLocalizedKernelIso b E r v H jH hv hs i j).hom ≫
      (orbitPairLocalizedComparison b E r v i j).hom =
      (orbitPairKernelIso b E r v H jH hv hs i j i (orbitOverlap_left_unit E b r v i j)).hom := by
  simp only [orbitPairLocalizedKernelIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]

include hs in
theorem orbitPairLocalizedKernel_inverse_square (i j : Fin n) :
    (orbitPairLocalizedComparison b E r v i j).hom ≫
      (orbitPairKernelIso b E r v H jH hv hs i j i (orbitOverlap_left_unit E b r v i j)).inv =
      (orbitPairLocalizedKernelIso b E r v H jH hv hs i j).inv := rfl

include hs in
/-- Old ambient chart change and old localized target transition give the same whole square. -/
theorem orbitPairLocalizedTransition_square (i j : Fin n) :
    (orbitPairLocalizedTransition b E r v i j).hom ≫
      (orbitPairLocalizedOppositeComparison b E r v i j).hom =
    (orbitPairLocalizedComparison b E r v i j).hom ≫
      (orbitPairKernelTransition b E r v H jH hv hs i j i j
        (orbitOverlap_left_unit E b r v i j) (orbitOverlap_right_unit E b r v i j)).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc,(orbitPairLocalizedOppositeComparison_projections b E r v i j).1,
      (orbitPairLocalizedTransition_projections b E r v i j).1,Category.assoc,
      (orbitPairKernelTransition_projections b E r v H jH hv hs i j i j _ _).1,
      (orbitPairLocalizedComparison_projections b E r v i j).1]
  · rw [Category.assoc,(orbitPairLocalizedOppositeComparison_projections b E r v i j).2.1,
      (orbitPairLocalizedTransition_projections b E r v i j).2,Category.assoc,
      (orbitPairKernelTransition_projections b E r v H jH hv hs i j i j _ _).2,
      (orbitPairLocalizedComparison_projections b E r v i j).2.1]
include hs in
/-- The inverse retains the Borel difference on the whole localized pullback. -/
theorem orbitPairLocalizedKernelIso_difference (i j : Fin n) :
    (orbitPairLocalizedKernelIso b E r v H jH hv hs i j).inv ≫ (snd _ _ ≫ jH) =
      (pullback.fst (orbitPairLocalizedChart b E r v i j) _ ≫ orbitPairInclusion b E r v i j)⁻¹ *
      (pullback.snd (orbitPairLocalizedChart b E r v i j) _ ≫ orbitPairInclusion b E r v i j) := by
  rw [orbitPairLocalizedKernelIso,Iso.trans_inv,Iso.symm_inv,Category.assoc,
    orbitPairKernelIso_difference,MonObj.comp_mul,GrpObj.comp_inv]
  simp only [← Category.assoc,
    (orbitPairLocalizedComparison_projections b E r v i j).1,
    (orbitPairLocalizedComparison_projections b E r v i j).2.1]

include hs in
/-- The old target transition preserves the entire inverse Borel pair. -/
theorem orbitPairLocalizedTransition_inverse (i j : Fin n) :
    (orbitPairLocalizedTransition b E r v i j).hom ≫
      (orbitPairLocalizedOppositeKernelIso b E r v H jH hv hs i j).inv =
      (orbitPairLocalizedKernelIso b E r v H jH hv hs i j).inv := by
  change _ ≫ ((orbitPairLocalizedOppositeComparison b E r v i j).hom ≫ _) = _
  rw [← Category.assoc,orbitPairLocalizedTransition_square b E r v H jH hv hs,Category.assoc,
    orbitPairKernelTransition_inverse]
  rfl

include hs in
/-- Same common source times Borel is the localized-target pullback. -/
def orbitTripleLocalizedKernelIso (i j l : Fin n) (s t : Fin 3) :=
  (orbitTripleKernelIso b E r v H jH hv hs i j l s).trans
    (orbitTripleLocalizedComparison b E r v i j l s t).symm

include hs in
theorem orbitTripleLocalizedKernelIso_projections (i j l : Fin n) (s t : Fin 3) :
    (orbitTripleLocalizedKernelIso b E r v H jH hv hs i j l s t).hom ≫ pullback.fst _ _ = fst _ _ ∧
    (orbitTripleLocalizedKernelIso b E r v H jH hv hs i j l s t).hom ≫ pullback.snd _ _ =
      orbitTripleRightAction b E r v H jH hv hs i j l := by
  simp only [orbitTripleLocalizedKernelIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    (orbitTripleLocalizedComparison_projections b E r v i j l s t).2.2.1,
    (orbitTripleLocalizedComparison_projections b E r v i j l s t).2.2.2]
  exact orbitTripleKernelIso_projections b E r v H jH hv hs i j l s

include hs in
theorem orbitTripleLocalizedKernel_square (i j l : Fin n) (s t : Fin 3) :
    (orbitTripleLocalizedKernelIso b E r v H jH hv hs i j l s t).hom ≫
      (orbitTripleLocalizedComparison b E r v i j l s t).hom =
      (orbitTripleKernelIso b E r v H jH hv hs i j l s).hom := by
  simp only [orbitTripleLocalizedKernelIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]

include hs in
theorem orbitTripleLocalizedKernel_inverse_square (i j l : Fin n) (s t : Fin 3) :
    (orbitTripleLocalizedComparison b E r v i j l s t).hom ≫
      (orbitTripleKernelIso b E r v H jH hv hs i j l s).inv =
      (orbitTripleLocalizedKernelIso b E r v H jH hv hs i j l s t).inv := rfl

include hs in
theorem orbitTripleLocalizedKernelIso_difference (i j l : Fin n) (s t : Fin 3) :
    (orbitTripleLocalizedKernelIso b E r v H jH hv hs i j l s t).inv ≫ (snd _ _ ≫ jH) =
      (pullback.fst (orbitTripleLocalizedChart b E r v i j l s t) _ ≫ orbitTripleInclusion b E r v i j l)⁻¹ *
      (pullback.snd (orbitTripleLocalizedChart b E r v i j l s t) _ ≫ orbitTripleInclusion b E r v i j l) := by
  rw [orbitTripleLocalizedKernelIso,Iso.trans_inv,Iso.symm_inv,Category.assoc,
    orbitTripleKernelIso_difference,MonObj.comp_mul,GrpObj.comp_inv]
  simp only [← Category.assoc,
    (orbitTripleLocalizedComparison_projections b E r v i j l s t).1,
    (orbitTripleLocalizedComparison_projections b E r v i j l s t).2.1]

include hs in
/-- The old Borel comparison square itself holds over the same localized target. -/
theorem orbitTripleLocalizedKernel_pair_square (i j l : Fin n) (s t : Fin 3) :
    (orbitTripleLocalizedKernelIso b E r v H jH hv hs i j l s t).hom ≫
      orbitTripleLocalizedKernelRestriction b E r v i j l s t =
    (orbitTriplePairRestriction b E r v i j l s t ⊗ₘ 𝟙 H) ≫
      (orbitPairLocalizedKernelIso b E r v H jH hv hs (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc,(orbitTripleLocalizedKernelRestriction_projections b E r v i j l s t).1,
      ← Category.assoc,(orbitTripleLocalizedKernelIso_projections b E r v H jH hv hs i j l s t).1,
      Category.assoc,(orbitPairLocalizedKernelIso_projections b E r v H jH hv hs _ _).1,tensorHom_fst]
  · rw [Category.assoc,(orbitTripleLocalizedKernelRestriction_projections b E r v i j l s t).2,
      ← Category.assoc,(orbitTripleLocalizedKernelIso_projections b E r v H jH hv hs i j l s t).2,
      Category.assoc,(orbitPairLocalizedKernelIso_projections b E r v H jH hv hs _ _).2]
    exact orbitTripleRightAction_pair b E r v H jH hv hs i j l s t

include hs in
theorem orbitTripleLocalizedKernel_pair_inverse_square (i j l : Fin n) (s t : Fin 3) :
    orbitTripleLocalizedKernelRestriction b E r v i j l s t ≫
      (orbitPairLocalizedKernelIso b E r v H jH hv hs (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)).inv =
    (orbitTripleLocalizedKernelIso b E r v H jH hv hs i j l s t).inv ≫
      (orbitTriplePairRestriction b E r v i j l s t ⊗ₘ 𝟙 H) := by
  apply (cancel_epi (orbitTripleLocalizedKernelIso b E r v H jH hv hs i j l s t).hom).mp
  rw [← Category.assoc,orbitTripleLocalizedKernel_pair_square,Category.assoc,Iso.hom_inv_id,
    Category.comp_id,← Category.assoc,Iso.hom_inv_id,Category.id_comp]

end LocalDensityMass.RepresentationProjectiveCharts
