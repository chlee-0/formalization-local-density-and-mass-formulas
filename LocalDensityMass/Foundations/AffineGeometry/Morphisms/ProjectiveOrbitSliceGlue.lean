import LocalDensityMass.Foundations.GroupSchemes.ProjectiveTargetGlue
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceTripleIntersection
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceTripleTransition

/-! Gluing datum for the orbit slices, retaining their old charts. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u}
  [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  {O : Over (NaiveOrthogonal.Base (A := k))} (d : O ⟶ puncturedCone b) [Mono d]

/-- The same open inclusion, now in Scheme rather than Over. -/
def orbitSliceGlueInclusion (i j : Fin n) := (orbitSliceOverlapInclusion b d i j).left

instance orbitSliceGlueInclusion_open (i j : Fin n) :
    IsOpenImmersion (orbitSliceGlueInclusion b d i j) := orbitSliceOverlapInclusion_open b d i j

/-- Diagonal inclusion is a base change of the OLD unit localization. -/
theorem orbitSliceGlueInclusion_diagonal (i : Fin n) :
    IsIso (orbitSliceGlueInclusion b d i i) := by
  letI := targetChartInclusion_diagonal (k := k) i
  have hs := (IsPullback.of_hasPullback (orbitSliceToChart b d i)
    (localizationInclusion (k := k) (coordinate (k := k) i i))).map (Over.forget _)
  exact hs.isIso_fst_of_isIso (targetChartInclusion_diagonal (k := k) i)

/-- Entire Scheme intersection, with the two overlap inclusions. -/
def orbitSliceIntersection (t : Fin 3 → Fin n) (p : Fin 3) : Scheme :=
  pullback (orbitSliceGlueInclusion b d (t p) (t (p+1)))
    (orbitSliceGlueInclusion b d (t p) (t (p+2)))

/-- Transport the proved whole cartesian square, not a pointwise comparison. -/
def orbitSliceTripleSchemePullbackIso (t : Fin 3 → Fin n) (p : Fin 3) :
    (orbitSliceTriple b d t p).left ≅ orbitSliceIntersection b d t p :=
  (orbitSliceTriplePair_scheme_square b d t p).isoPullback

/-- Both forward and both inverse projections retain the same old restrictions. -/
theorem orbitSliceTripleSchemePullbackIso_projections (t : Fin 3 → Fin n) (p : Fin 3) :
    (orbitSliceTripleSchemePullbackIso b d t p).hom ≫ pullback.fst _ _ =
      (orbitSliceTriplePairRestriction b d t p (p+1)).left ∧
    (orbitSliceTripleSchemePullbackIso b d t p).hom ≫ pullback.snd _ _ =
      (orbitSliceTriplePairRestriction b d t p (p+2)).left ∧
    (orbitSliceTripleSchemePullbackIso b d t p).inv ≫
      (orbitSliceTriplePairRestriction b d t p (p+1)).left = pullback.fst _ _ ∧
    (orbitSliceTripleSchemePullbackIso b d t p).inv ≫
      (orbitSliceTriplePairRestriction b d t p (p+2)).left = pullback.snd _ _ :=
  ⟨IsPullback.isoPullback_hom_fst _,IsPullback.isoPullback_hom_snd _,
    IsPullback.isoPullback_inv_fst _,IsPullback.isoPullback_inv_snd _⟩

variable (tau : ∀ i j : Fin n, orbitSliceOverlap b d i j ⟶ orbitSliceOverlap b d j i)
  (htau : ∀ i j, tau i j ≫ orbitSliceOverlapToChart b d j i =
    orbitSliceOverlapToChart b d i j ≫ (overlapSchemeIso (k := k) i j).hom)

/-- The whole triple transition on Scheme pullbacks. -/
def orbitSliceIntersectionTransition (t : Fin 3 → Fin n) (p q : Fin 3) :
    orbitSliceIntersection b d t p ⟶ orbitSliceIntersection b d t q :=
  (orbitSliceTripleSchemePullbackIso b d t p).inv ≫
    (orbitSliceTripleTransition b d tau htau t p q).left ≫
      (orbitSliceTripleSchemePullbackIso b d t q).hom

theorem orbitSliceIntersectionTransition_cocycle (t : Fin 3 → Fin n) (p q r : Fin 3) :
    orbitSliceIntersectionTransition b d tau htau t p q ≫
      orbitSliceIntersectionTransition b d tau htau t q r =
        orbitSliceIntersectionTransition b d tau htau t p r := by
  unfold orbitSliceIntersectionTransition
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  have h := congrArg (fun f => f.left) (orbitSliceTripleTransition_cocycle b d tau htau t p q r)
  simpa only [Over.comp_left,Category.assoc] using congrArg
    (fun f => (orbitSliceTripleSchemePullbackIso b d t p).inv ≫ f ≫
      (orbitSliceTripleSchemePullbackIso b d t r).hom) h

theorem orbitSliceIntersectionTransition_self (t : Fin 3 → Fin n) (p : Fin 3) :
    orbitSliceIntersectionTransition b d tau htau t p p = 𝟙 _ := by
  unfold orbitSliceIntersectionTransition
  rw [orbitSliceTripleTransition_self]
  simp only [Over.id_left,Category.id_comp,Iso.inv_hom_id]

/-- Whole pair restriction after transport to Scheme pullbacks. -/
theorem orbitSliceIntersectionTransition_restricts_pair (t : Fin 3 → Fin n) (p q : Fin 3) :
    orbitSliceIntersectionTransition b d tau htau t p q ≫
      (orbitSliceTripleSchemePullbackIso b d t q).inv ≫
        (orbitSliceTriplePairRestriction b d t q p).left =
      (orbitSliceTripleSchemePullbackIso b d t p).inv ≫
        (orbitSliceTriplePairRestriction b d t p q).left ≫ (tau (t p) (t q)).left := by
  unfold orbitSliceIntersectionTransition
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  have h := congrArg (fun f => f.left)
    (orbitSliceTripleTransition_restricts_pair b d tau htau t p q)
  simpa only [Over.comp_left,Category.assoc] using congrArg
    (fun f => (orbitSliceTripleSchemePullbackIso b d t p).inv ≫ f) h

/-- The three cyclic projection equations on ONE tuple, including repetitions. -/
theorem orbitSliceIntersectionTransition_fac0 (t : Fin 3 → Fin n) :
    orbitSliceIntersectionTransition b d tau htau t 0 1 ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (tau (t 0) (t 1)).left := by
  have h := orbitSliceIntersectionTransition_restricts_pair b d tau htau t 0 1
  have hs : (orbitSliceTripleSchemePullbackIso b d t 1).inv ≫
      (orbitSliceTriplePairRestriction b d t 1 0).left = pullback.snd _ _ :=
    (orbitSliceTripleSchemePullbackIso_projections b d t 1).2.2.2
  have hf : (orbitSliceTripleSchemePullbackIso b d t 0).inv ≫
      (orbitSliceTriplePairRestriction b d t 0 1).left = pullback.fst _ _ :=
    (orbitSliceTripleSchemePullbackIso_projections b d t 0).2.2.1
  rw [hs,← Category.assoc,hf] at h
  exact h

theorem orbitSliceIntersectionTransition_fac1 (t : Fin 3 → Fin n) :
    orbitSliceIntersectionTransition b d tau htau t 1 2 ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (tau (t 1) (t 2)).left := by
  have h := orbitSliceIntersectionTransition_restricts_pair b d tau htau t 1 2
  have hs : (orbitSliceTripleSchemePullbackIso b d t 2).inv ≫
      (orbitSliceTriplePairRestriction b d t 2 1).left = pullback.snd _ _ :=
    (orbitSliceTripleSchemePullbackIso_projections b d t 2).2.2.2
  have hf : (orbitSliceTripleSchemePullbackIso b d t 1).inv ≫
      (orbitSliceTriplePairRestriction b d t 1 2).left = pullback.fst _ _ :=
    (orbitSliceTripleSchemePullbackIso_projections b d t 1).2.2.1
  rw [hs,← Category.assoc,hf] at h
  exact h

theorem orbitSliceIntersectionTransition_fac2 (t : Fin 3 → Fin n) :
    orbitSliceIntersectionTransition b d tau htau t 2 0 ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (tau (t 2) (t 0)).left := by
  have h := orbitSliceIntersectionTransition_restricts_pair b d tau htau t 2 0
  have hs : (orbitSliceTripleSchemePullbackIso b d t 0).inv ≫
      (orbitSliceTriplePairRestriction b d t 0 2).left = pullback.snd _ _ :=
    (orbitSliceTripleSchemePullbackIso_projections b d t 0).2.2.2
  have hf : (orbitSliceTripleSchemePullbackIso b d t 2).inv ≫
      (orbitSliceTriplePairRestriction b d t 2 0).left = pullback.fst _ _ :=
    (orbitSliceTripleSchemePullbackIso_projections b d t 2).2.2.1
  rw [hs,← Category.assoc,hf] at h
  exact h

def orbitSliceGlueTransition (i j l : Fin n) :
    pullback (orbitSliceGlueInclusion b d i j) (orbitSliceGlueInclusion b d i l) ⟶
      pullback (orbitSliceGlueInclusion b d j l) (orbitSliceGlueInclusion b d j i) :=
  orbitSliceIntersectionTransition b d tau htau ![i,j,l] 0 1

theorem orbitSliceGlueTransition_fac (i j l : Fin n) :
    orbitSliceGlueTransition b d tau htau i j l ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (tau i j).left :=
  orbitSliceIntersectionTransition_fac0 b d tau htau ![i,j,l]

/-- Cyclically rotated descriptions are compared by monomorphic projections. -/
theorem orbitSliceGlueTransition_cocycle (i j l : Fin n) :
    orbitSliceGlueTransition b d tau htau i j l ≫
      orbitSliceGlueTransition b d tau htau j l i ≫
        orbitSliceGlueTransition b d tau htau l i j = 𝟙 _ := by
  let t : Fin 3 → Fin n := ![i,j,l]
  have h0 : orbitSliceGlueTransition b d tau htau i j l =
      orbitSliceIntersectionTransition b d tau htau t 0 1 := rfl
  have h1 : orbitSliceGlueTransition b d tau htau j l i =
      orbitSliceIntersectionTransition b d tau htau t 1 2 := by
    apply (cancel_mono (pullback.snd (orbitSliceGlueInclusion b d l i)
      (orbitSliceGlueInclusion b d l j))).mp
    exact (orbitSliceGlueTransition_fac b d tau htau j l i).trans
      (orbitSliceIntersectionTransition_fac1 b d tau htau t).symm
  have h2 : orbitSliceGlueTransition b d tau htau l i j =
      orbitSliceIntersectionTransition b d tau htau t 2 0 := by
    apply (cancel_mono (pullback.snd (orbitSliceGlueInclusion b d i j)
      (orbitSliceGlueInclusion b d i l))).mp
    exact (orbitSliceGlueTransition_fac b d tau htau l i j).trans
      (orbitSliceIntersectionTransition_fac2 b d tau htau t).symm
  rw [h0,h1,h2]
  exact (congrArg (fun f => orbitSliceIntersectionTransition b d tau htau t 0 1 ≫ f)
    (orbitSliceIntersectionTransition_cocycle b d tau htau t 1 2 0)).trans
      ((orbitSliceIntersectionTransition_cocycle b d tau htau t 0 1 0).trans
        (orbitSliceIntersectionTransition_self b d tau htau t 0))

include htau in
/-- The diagonal pair map is identity by the OLD triangle and Mono. -/
theorem orbitSliceGluePair_self (i : Fin n) : (tau i i).left = 𝟙 _ := by
  have ho : (overlapSchemeIso (k := k) i i).hom = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact overlapSchemeIso_self (k := k) i
  have he : tau i i = 𝟙 _ := by
    apply (cancel_mono (orbitSliceOverlapToChart b d i i)).mp
    rw [htau,ho,Category.comp_id,Category.id_comp]
  exact congrArg (fun f => f.left) he

/-- Gluing datum: same Zi/Zij/inclusions/tau, with derived axioms. -/
def orbitSliceGlueData : Scheme.GlueData.{u} where
  J := ULift.{u} (Fin n)
  U i := (orbitSlice b d i.down).left
  V ij := (orbitSliceOverlap b d ij.1.down ij.2.down).left
  f i j := orbitSliceGlueInclusion b d i.down j.down
  f_mono i j := inferInstanceAs (Mono (orbitSliceGlueInclusion b d i.down j.down))
  f_id i := orbitSliceGlueInclusion_diagonal b d i.down
  t i j := (tau i.down j.down).left
  t_id i := orbitSliceGluePair_self b d tau htau i.down
  t' i j l := orbitSliceGlueTransition b d tau htau i.down j.down l.down
  t_fac i j l := orbitSliceGlueTransition_fac b d tau htau i.down j.down l.down
  cocycle i j l := orbitSliceGlueTransition_cocycle b d tau htau i.down j.down l.down
  f_open i j := orbitSliceGlueInclusion_open b d i.down j.down

/-- The datum retains all four component families literally. -/
theorem orbitSliceGlueData_components (i j : Fin n) :
    (orbitSliceGlueData b d tau htau).U ⟨i⟩ = (orbitSlice b d i).left ∧
    (orbitSliceGlueData b d tau htau).V (⟨i⟩,⟨j⟩) = (orbitSliceOverlap b d i j).left ∧
    (orbitSliceGlueData b d tau htau).f ⟨i⟩ ⟨j⟩ = (orbitSliceOverlapInclusion b d i j).left ∧
    (orbitSliceGlueData b d tau htau).t ⟨i⟩ ⟨j⟩ = (tau i j).left :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Gluing of these slices. No projective-space identification is asserted. -/
def orbitSliceGlued : Scheme := (orbitSliceGlueData b d tau htau).glued

def orbitSliceGluedChart (i : Fin n) : (orbitSlice b d i).left ⟶ orbitSliceGlued b d tau htau :=
  (orbitSliceGlueData b d tau htau).ι ⟨i⟩

theorem orbitSliceGluedChart_open (i : Fin n) :
    IsOpenImmersion (orbitSliceGluedChart b d tau htau i) :=
  (orbitSliceGlueData b d tau htau).ι_isOpenImmersion ⟨i⟩

theorem orbitSliceGluedChart_jointly_surjective (x : orbitSliceGlued b d tau htau) :
    ∃ (i : Fin n) (y : (orbitSlice b d i).left), orbitSliceGluedChart b d tau htau i y = x := by
  obtain ⟨i,y,h⟩ := (orbitSliceGlueData b d tau htau).ι_jointly_surjective x
  exact ⟨i.down,y,h⟩

/-- The same whole normalization triangle holds in the glued scheme. -/
theorem orbitSliceGluedChart_overlap (i j : Fin n) :
    (tau i j).left ≫ orbitSliceGlueInclusion b d j i ≫ orbitSliceGluedChart b d tau htau j =
      orbitSliceGlueInclusion b d i j ≫ orbitSliceGluedChart b d tau htau i :=
  (orbitSliceGlueData b d tau htau).glue_condition ⟨i⟩ ⟨j⟩

/-- Zij is the whole intersection of the two glued chart maps. -/
theorem orbitSliceGluedChart_isPullback (i j : Fin n) :
    IsPullback (orbitSliceGlueInclusion b d i j)
      ((tau i j).left ≫ orbitSliceGlueInclusion b d j i)
      (orbitSliceGluedChart b d tau htau i) (orbitSliceGluedChart b d tau htau j) :=
  ⟨⟨(orbitSliceGluedChart_overlap b d tau htau i j).symm⟩,
    ⟨(orbitSliceGlueData b d tau htau).vPullbackConeIsLimit ⟨i⟩ ⟨j⟩⟩⟩

/-- All chart structure maps glue to the same Spec k. -/
def orbitSliceGluedBase : orbitSliceGlued b d tau htau ⟶ NaiveOrthogonal.Base (A := k) := by
  fapply Multicoequalizer.desc
  · exact fun i => (orbitSlice b d i.down).hom
  rintro ⟨i,j⟩
  change (orbitSliceOverlapInclusion b d i.down j.down).left ≫ (orbitSlice b d i.down).hom =
    ((tau i.down j.down).left ≫ (orbitSliceOverlapInclusion b d j.down i.down).left) ≫
      (orbitSlice b d j.down).hom
  exact (orbitSliceOverlapInclusion b d i.down j.down).w.trans
    (tau i.down j.down ≫ orbitSliceOverlapInclusion b d j.down i.down).w.symm

theorem orbitSliceGluedChart_base (i : Fin n) :
    orbitSliceGluedChart b d tau htau i ≫ orbitSliceGluedBase b d tau htau =
      (orbitSlice b d i).hom := Multicoequalizer.π_desc _ _ _ _ _

def orbitSliceGluedOver : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk (orbitSliceGluedBase b d tau htau)

end LocalDensityMass.RepresentationProjectiveCharts
