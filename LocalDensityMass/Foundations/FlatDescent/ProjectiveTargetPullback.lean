import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ProjectiveChartOpen

/-! Categorical target intersections for the same localization charts.
The fixed triple may repeat indices. No Proj or new glued model is defined. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}

/-- The literal triple denominator gives the intersection of its two other opens. -/
theorem tripleOpen_intersection (t : Fin 3 → Fin n) (p : Fin 3) :
    PrimeSpectrum.basicOpen (tripleDenominator (k := k) t p) =
      PrimeSpectrum.basicOpen (coordinate (k := k) (t p) (t (p+1))) ⊓
      PrimeSpectrum.basicOpen (coordinate (k := k) (t p) (t (p+2))) := by
  fin_cases p <;>
    simp [tripleDenominator,Fin.prod_univ_three,coordinate_self,PrimeSpectrum.basicOpen_mul,
      inf_comm]

/-- Same old triple restrictions form a categorical pullback. -/
theorem triple_isPullback (t : Fin 3 → Fin n) (p : Fin 3) :
    IsPullback
      (affineMap (tripleRestrictOverlap (k := k) t p (p+1))).left
      (affineMap (tripleRestrictOverlap (k := k) t p (p+2))).left
      (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+1)))).left
      (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+2)))).left := by
  let U : (Spec (CommRingCat.of (chartRing (k := k) (t p)))).Opens := PrimeSpectrum.basicOpen (coordinate (k := k) (t p) (t (p+1)))
  let V : (Spec (CommRingCat.of (chartRing (k := k) (t p)))).Opens := PrimeSpectrum.basicOpen (coordinate (k := k) (t p) (t (p+2)))
  let e := (Spec (CommRingCat.of (chartRing (k := k) (t p)))).isoOfEq (tripleOpen_intersection (k := k) t p).symm ≪≫ tripleOpenIso (k := k) t p
  have h := isPullback_opens_inf U V
  refine h.of_iso
    (fst' := (affineMap (tripleRestrictOverlap (k := k) t p (p+1))).left)
    (snd' := (affineMap (tripleRestrictOverlap (k := k) t p (p+2))).left)
    (f' := (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+1)))).left)
    (g' := (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+2)))).left) e (overlapOpenIso (k := k) (t p) (t (p+1)))
    (overlapOpenIso (k := k) (t p) (t (p+2))) (Iso.refl (Spec (CommRingCat.of (chartRing (k := k) (t p))))) ?_ ?_ ?_ ?_
  · haveI : IsOpenImmersion (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+1)))).left :=
      localizationInclusion_isOpenImmersion (k := k) _
    apply (cancel_mono (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+1)))).left).mp
    have h1 : ((Spec (CommRingCat.of (chartRing (k := k) (t p)))).homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫
          (overlapOpenIso (k := k) (t p) (t (p+1))).hom) ≫
          (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+1)))).left =
          (U ⊓ V).ι := by
        rw [Category.assoc]
        exact (congrArg (fun f => (Spec (CommRingCat.of (chartRing (k := k) (t p)))).homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ f)
          (localizationOpenIso_fac (k := k) _)).trans (Scheme.homOfLE_ι (Spec (CommRingCat.of (chartRing (k := k) (t p)))) _)
    have h2 : (U ⊓ V).ι = e.hom ≫ (localizationInclusion (k := k) (tripleDenominator (k := k) t p)).left := by
        dsimp only [e]
        rw [Iso.trans_hom,Category.assoc]
        exact (Scheme.isoOfEq_hom_ι (Spec (CommRingCat.of (chartRing (k := k) (t p)))) (tripleOpen_intersection (k := k) t p).symm).symm.trans
          (congrArg (fun f => ((Spec (CommRingCat.of (chartRing (k := k) (t p)))).isoOfEq (tripleOpen_intersection (k := k) t p).symm).hom ≫ f)
            (localizationOpenIso_fac (k := k) (tripleDenominator (k := k) t p))).symm
    have h3 : e.hom ≫ (localizationInclusion (k := k) (tripleDenominator (k := k) t p)).left = (e.hom ≫ (affineMap (tripleRestrictOverlap (k := k) t p (p+1))).left) ≫
          (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+1)))).left := by
        rw [Category.assoc]
        exact congrArg (fun f => e.hom ≫ f)
          (congrArg (fun f => f.left) (tripleRestriction_inclusion (k := k) t p (p+1))).symm
    exact h1.trans (h2.trans h3)
  · haveI : IsOpenImmersion (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+2)))).left :=
      localizationInclusion_isOpenImmersion (k := k) _
    apply (cancel_mono (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+2)))).left).mp
    have h1 : ((Spec (CommRingCat.of (chartRing (k := k) (t p)))).homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫
          (overlapOpenIso (k := k) (t p) (t (p+2))).hom) ≫
          (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+2)))).left =
          (U ⊓ V).ι := by
        rw [Category.assoc]
        exact (congrArg (fun f => (Spec (CommRingCat.of (chartRing (k := k) (t p)))).homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ f)
          (localizationOpenIso_fac (k := k) _)).trans (Scheme.homOfLE_ι (Spec (CommRingCat.of (chartRing (k := k) (t p)))) _)
    have h2 : (U ⊓ V).ι = e.hom ≫ (localizationInclusion (k := k) (tripleDenominator (k := k) t p)).left := by
        dsimp only [e]
        rw [Iso.trans_hom,Category.assoc]
        exact (Scheme.isoOfEq_hom_ι (Spec (CommRingCat.of (chartRing (k := k) (t p)))) (tripleOpen_intersection (k := k) t p).symm).symm.trans
          (congrArg (fun f => ((Spec (CommRingCat.of (chartRing (k := k) (t p)))).isoOfEq (tripleOpen_intersection (k := k) t p).symm).hom ≫ f)
            (localizationOpenIso_fac (k := k) (tripleDenominator (k := k) t p))).symm
    have h3 : e.hom ≫ (localizationInclusion (k := k) (tripleDenominator (k := k) t p)).left = (e.hom ≫ (affineMap (tripleRestrictOverlap (k := k) t p (p+2))).left) ≫
          (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+2)))).left := by
        rw [Category.assoc]
        exact congrArg (fun f => e.hom ≫ f)
          (congrArg (fun f => f.left) (tripleRestriction_inclusion (k := k) t p (p+2))).symm
    exact h1.trans (h2.trans h3)
  · exact (localizationOpenIso_fac (k := k) _).symm.trans (Category.comp_id _).symm
  · exact (localizationOpenIso_fac (k := k) _).symm.trans (Category.comp_id _).symm

/-- The categorical intersection of the same two pair inclusions. -/
def targetIntersection (t : Fin 3 → Fin n) (p : Fin 3) : Scheme :=
  pullback
    (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+1)))).left
    (localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+2)))).left

/-- Pullback iso retains the old triple localization. -/
def triplePullbackIso (t : Fin 3 → Fin n) (p : Fin 3) :
    (affine (A := k) (tripleRing (k := k) t p)).left ≅ targetIntersection (k := k) t p :=
  (triple_isPullback (k := k) t p).isoPullback

/-- Both projections are retained,starting with the first. -/
theorem triplePullbackIso_fst (t : Fin 3 → Fin n) (p : Fin 3) :
    (triplePullbackIso (k := k) t p).hom ≫ pullback.fst _ _ =
      (affineMap (tripleRestrictOverlap (k := k) t p (p+1))).left :=
  (triple_isPullback (k := k) t p).isoPullback_hom_fst

theorem triplePullbackIso_snd (t : Fin 3 → Fin n) (p : Fin 3) :
    (triplePullbackIso (k := k) t p).hom ≫ pullback.snd _ _ =
      (affineMap (tripleRestrictOverlap (k := k) t p (p+2))).left :=
  (triple_isPullback (k := k) t p).isoPullback_hom_snd

/-- The inverse iso retains both pullback projections. -/
theorem triplePullbackIso_inv_fst (t : Fin 3 → Fin n) (p : Fin 3) :
    (triplePullbackIso (k := k) t p).inv ≫
        (affineMap (tripleRestrictOverlap (k := k) t p (p+1))).left = pullback.fst _ _ :=
  (triple_isPullback (k := k) t p).isoPullback_inv_fst

theorem triplePullbackIso_inv_snd (t : Fin 3 → Fin n) (p : Fin 3) :
    (triplePullbackIso (k := k) t p).inv ≫
        (affineMap (tripleRestrictOverlap (k := k) t p (p+2))).left = pullback.snd _ _ :=
  (triple_isPullback (k := k) t p).isoPullback_inv_snd

/-- Transport same old transition to categorical intersections. -/
def targetIntersectionTransition (t : Fin 3 → Fin n) (p q : Fin 3) :
    targetIntersection (k := k) t p ⟶ targetIntersection (k := k) t q :=
  (triplePullbackIso t p).inv ≫ (tripleSchemeIso (k := k) t p q).hom.left ≫
    (triplePullbackIso t q).hom

/-- The old whole cocycle now holds on categorical pullbacks. -/
theorem targetIntersectionTransition_cocycle (t : Fin 3 → Fin n) (p q r : Fin 3) :
    targetIntersectionTransition (k := k) t p q ≫ targetIntersectionTransition t q r =
      targetIntersectionTransition t p r := by
  unfold targetIntersectionTransition
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  have h := congrArg (fun f => f.left) (tripleScheme_cocycle (k := k) t p q r)
  simpa only [Over.comp_left,Category.assoc] using congrArg
    (fun f => (triplePullbackIso (k := k) t p).inv ≫ f ≫ (triplePullbackIso t r).hom) h

/-- Exact pair restriction on categorical intersections. -/
theorem targetIntersectionTransition_restricts_pair (t : Fin 3 → Fin n) (p q : Fin 3) :
    targetIntersectionTransition (k := k) t p q ≫ (triplePullbackIso t q).inv ≫
        (affineMap (tripleRestrictOverlap (k := k) t q p)).left =
      (triplePullbackIso t p).inv ≫ (affineMap (tripleRestrictOverlap (k := k) t p q)).left ≫
        (overlapSchemeIso (k := k) (t p) (t q)).hom.left := by
  unfold targetIntersectionTransition
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  have h := congrArg (fun f => f.left) (tripleScheme_restricts_pair (k := k) t p q)
  simpa only [Over.comp_left,Category.assoc] using congrArg
    (fun f => (triplePullbackIso (k := k) t p).inv ≫ f) h.symm

/-- The identity on the categorical intersection. -/
theorem targetIntersectionTransition_self (t : Fin 3 → Fin n) (p : Fin 3) :
    targetIntersectionTransition (k := k) t p p = 𝟙 _ := by
  unfold targetIntersectionTransition
  change (triplePullbackIso (k := k) t p).inv ≫
    (affineMap (tripleTransition (k := k) t p p)).left ≫ (triplePullbackIso t p).hom = _
  rw [tripleTransition_self]
  have h : (affineMap (AlgHom.id k (tripleRing (k := k) t p))).left = 𝟙 _ := Spec.map_id _
  rw [h,Category.id_comp,Iso.inv_hom_id]

/-- Gluing facet at anchor 0 on ONE fixed tuple. -/
theorem targetIntersectionTransition_fac0 (t : Fin 3 → Fin n) :
    targetIntersectionTransition (k := k) t 0 1 ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (overlapSchemeIso (k := k) (t 0) (t 1)).hom.left := by
  have h := targetIntersectionTransition_restricts_pair (k := k) t 0 1
  have hs : (triplePullbackIso (k := k) t 1).inv ≫
      (affineMap (tripleRestrictOverlap (k := k) t 1 0)).left = pullback.snd _ _ :=
    triplePullbackIso_inv_snd t 1
  have hf : (triplePullbackIso (k := k) t 0).inv ≫
      (affineMap (tripleRestrictOverlap (k := k) t 0 1)).left = pullback.fst _ _ :=
    triplePullbackIso_inv_fst t 0
  rw [hs,← Category.assoc,hf] at h
  exact h

/-- Gluing facet at anchor 1 on ONE fixed tuple. -/
theorem targetIntersectionTransition_fac1 (t : Fin 3 → Fin n) :
    targetIntersectionTransition (k := k) t 1 2 ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (overlapSchemeIso (k := k) (t 1) (t 2)).hom.left := by
  have h := targetIntersectionTransition_restricts_pair (k := k) t 1 2
  have hs : (triplePullbackIso (k := k) t 2).inv ≫
      (affineMap (tripleRestrictOverlap (k := k) t 2 1)).left = pullback.snd _ _ :=
    triplePullbackIso_inv_snd t 2
  have hf : (triplePullbackIso (k := k) t 1).inv ≫
      (affineMap (tripleRestrictOverlap (k := k) t 1 2)).left = pullback.fst _ _ :=
    triplePullbackIso_inv_fst t 1
  rw [hs,← Category.assoc,hf] at h
  exact h

/-- Gluing facet at anchor 2 on ONE fixed tuple. -/
theorem targetIntersectionTransition_fac2 (t : Fin 3 → Fin n) :
    targetIntersectionTransition (k := k) t 2 0 ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (overlapSchemeIso (k := k) (t 2) (t 0)).hom.left := by
  have h := targetIntersectionTransition_restricts_pair (k := k) t 2 0
  have hs : (triplePullbackIso (k := k) t 0).inv ≫
      (affineMap (tripleRestrictOverlap (k := k) t 0 2)).left = pullback.snd _ _ :=
    triplePullbackIso_inv_snd t 0
  have hf : (triplePullbackIso (k := k) t 2).inv ≫
      (affineMap (tripleRestrictOverlap (k := k) t 2 0)).left = pullback.fst _ _ :=
    triplePullbackIso_inv_fst t 2
  rw [hs,← Category.assoc,hf] at h
  exact h

end LocalDensityMass.RepresentationProjectiveCharts
