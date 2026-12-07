import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceTripleBasic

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
  {O : Over (NaiveOrthogonal.Base (A := k))} (d : O ⟶ puncturedCone b) [Mono d]

/-- Recover the WHOLE old triple chart from compatible actual pair points. -/
def orbitSlicePairIntersectionChart (t : Fin 3 → Fin n) (p : Fin 3) :
    pullback (orbitSliceOverlapInclusion b d (t p) (t (p+1)))
      (orbitSliceOverlapInclusion b d (t p) (t (p+2))) ⟶ affine (A := k) (tripleRing (k := k) t p) :=
  (triple_isPullback_over t p).lift
    (pullback.fst _ _ ≫ orbitSliceOverlapToChart b d (t p) (t (p+1)))
    (pullback.snd _ _ ≫ orbitSliceOverlapToChart b d (t p) (t (p+2))) (by
      have hj : orbitSliceOverlapToChart b d (t p) (t (p+1)) ≫
          localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+1))) =
          orbitSliceOverlapInclusion b d (t p) (t (p+1)) ≫ orbitSliceToChart b d (t p) := pullback.condition.symm
      have hk : orbitSliceOverlapToChart b d (t p) (t (p+2)) ≫
          localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+2))) =
          orbitSliceOverlapInclusion b d (t p) (t (p+2)) ≫ orbitSliceToChart b d (t p) := pullback.condition.symm
      rw [Category.assoc,Category.assoc,hj,hk,← Category.assoc,← Category.assoc]
      exact congrArg (fun f => f ≫ orbitSliceToChart b d (t p))
        (pullback.condition (f := orbitSliceOverlapInclusion b d (t p) (t (p+1)))
          (g := orbitSliceOverlapInclusion b d (t p) (t (p+2)))))

theorem orbitSlicePairIntersectionChart_projections (t : Fin 3 → Fin n) (p : Fin 3) :
    orbitSlicePairIntersectionChart b d t p ≫ affineMap (tripleRestrictOverlap (k := k) t p (p+1)) =
      pullback.fst _ _ ≫ orbitSliceOverlapToChart b d (t p) (t (p+1)) ∧
    orbitSlicePairIntersectionChart b d t p ≫ affineMap (tripleRestrictOverlap (k := k) t p (p+2)) =
      pullback.snd _ _ ≫ orbitSliceOverlapToChart b d (t p) (t (p+2)) := by
  exact ⟨IsPullback.lift_fst _ _ _ _,IsPullback.lift_snd _ _ _ _⟩

/-- The literal triple is the ACTUAL intersection of the two actual Zi opens. -/
def orbitSliceTriplePairPullbackIso (t : Fin 3 → Fin n) (p : Fin 3) :
    orbitSliceTriple b d t p ≅
      pullback (orbitSliceOverlapInclusion b d (t p) (t (p+1)))
        (orbitSliceOverlapInclusion b d (t p) (t (p+2))) where
  hom := pullback.lift (orbitSliceTriplePairRestriction b d t p (p+1))
    (orbitSliceTriplePairRestriction b d t p (p+2)) (by
      rw [(orbitSliceTriplePairRestriction_projections b d t p (p+1)).1,
        (orbitSliceTriplePairRestriction_projections b d t p (p+2)).1])
  inv := pullback.lift (pullback.fst _ _ ≫ orbitSliceOverlapInclusion b d (t p) (t (p+1)))
    (orbitSlicePairIntersectionChart b d t p) (by
      rw [← tripleRestriction_inclusion (k := k) t p (p+1),← Category.assoc,
        (orbitSlicePairIntersectionChart_projections b d t p).1,Category.assoc]
      simpa only [Category.assoc,orbitSliceOverlapInclusion,orbitSliceOverlapToChart] using
        congrArg (fun f => pullback.fst (orbitSliceOverlapInclusion b d (t p) (t (p+1)))
          (orbitSliceOverlapInclusion b d (t p) (t (p+2))) ≫ f)
            (pullback.condition (f := orbitSliceToChart b d (t p))
              (g := localizationInclusion (k := k) (coordinate (k := k) (t p) (t (p+1))))))
  hom_inv_id := by
    apply (cancel_mono (orbitSliceTripleInclusion b d t p)).mp
    simp only [Category.assoc,pullback.lift_fst,Category.id_comp,
      orbitSliceTripleInclusion,orbitSliceTriplePairRestriction]
    rw [← Category.assoc,pullback.lift_fst]
    exact pullback.lift_fst _ _ _
  inv_hom_id := by
    apply (cancel_mono (pullback.fst (orbitSliceOverlapInclusion b d (t p) (t (p+1)))
      (orbitSliceOverlapInclusion b d (t p) (t (p+2))))).mp
    apply (cancel_mono (orbitSliceOverlapInclusion b d (t p) (t (p+1)))).mp
    simp only [Category.assoc,Category.id_comp,
      (orbitSliceTriplePairRestriction_projections b d t p (p+1)).1,
      orbitSliceTripleInclusion,pullback.lift_fst]

/-- BOTH hom and BOTH inverse projections retain the OLD pair restrictions. -/
theorem orbitSliceTriplePairPullbackIso_projections (t : Fin 3 → Fin n) (p : Fin 3) :
    (orbitSliceTriplePairPullbackIso b d t p).hom ≫ pullback.fst _ _ = orbitSliceTriplePairRestriction b d t p (p+1) ∧
    (orbitSliceTriplePairPullbackIso b d t p).hom ≫ pullback.snd _ _ = orbitSliceTriplePairRestriction b d t p (p+2) ∧
    (orbitSliceTriplePairPullbackIso b d t p).inv ≫ orbitSliceTriplePairRestriction b d t p (p+1) = pullback.fst _ _ ∧
    (orbitSliceTriplePairPullbackIso b d t p).inv ≫ orbitSliceTriplePairRestriction b d t p (p+2) = pullback.snd _ _ := by
  let e := orbitSliceTriplePairPullbackIso b d t p
  let f := orbitSliceOverlapInclusion b d (t p) (t (p+1))
  let g := orbitSliceOverlapInclusion b d (t p) (t (p+2))
  let j := orbitSliceTriplePairRestriction b d t p (p+1)
  let l := orbitSliceTriplePairRestriction b d t p (p+2)
  have hj : e.hom ≫ pullback.fst f g = j := pullback.lift_fst _ _ _
  have hl : e.hom ≫ pullback.snd f g = l := pullback.lift_snd _ _ _
  exact ⟨hj, hl, e.inv_comp_eq.mpr hj.symm, e.inv_comp_eq.mpr hl.symm⟩

/-- The comparison retains the ENTIRE underlying native Scheme square. -/
theorem orbitSliceTriplePair_scheme_square (t : Fin 3 → Fin n) (p : Fin 3) :
    IsPullback (orbitSliceTriplePairRestriction b d t p (p+1)).left
      (orbitSliceTriplePairRestriction b d t p (p+2)).left
      (orbitSliceOverlapInclusion b d (t p) (t (p+1))).left
      (orbitSliceOverlapInclusion b d (t p) (t (p+2))).left := by
  have hs : IsPullback (orbitSliceTriplePairRestriction b d t p (p+1))
      (orbitSliceTriplePairRestriction b d t p (p+2))
      (orbitSliceOverlapInclusion b d (t p) (t (p+1)))
      (orbitSliceOverlapInclusion b d (t p) (t (p+2))) :=
    IsPullback.of_iso_pullback
      ⟨(orbitSliceTriplePairRestriction_projections b d t p (p+1)).1.trans
        (orbitSliceTriplePairRestriction_projections b d t p (p+2)).1.symm⟩
      (orbitSliceTriplePairPullbackIso b d t p)
      (orbitSliceTriplePairPullbackIso_projections b d t p).1
      (orbitSliceTriplePairPullbackIso_projections b d t p).2.1
  exact hs.map (Over.forget _)

end LocalDensityMass.RepresentationProjectiveCharts
