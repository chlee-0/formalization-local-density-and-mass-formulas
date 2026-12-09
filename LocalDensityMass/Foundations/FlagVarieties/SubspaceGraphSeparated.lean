import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OpenAtlasCartesian
import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphIncidence
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Closed graph diagonals from the same whole incidences in both directions. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
universe u
namespace LocalDensityMass.SubspaceGraphChart
attribute [local instance] Over.cartesianMonoidalCategory basisGluedChart_open incidenceInclusion_closed incidenceInclusion_mono
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (b c : Basis (I ⊕ J) k V)

/-- Both OLD regular projections of the basis overlap. -/
def overlapPair : overlapObject (basisMatrix b c) ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I) (J' := J) :=
  lift (overlapInclusion (basisMatrix b c)) (overlapSender (basisMatrix b c))

/-- The OLD whole overlap gives a receiving lift to whole incidence. -/
theorem overlapIncidence_exists : ∃! f : overlapObject (basisMatrix b c) ⟶ incidenceObject b c,
    f ≫ incidenceInclusion b c = overlapPair b c := by
  apply (incidence_lift_iff b c _ _).mpr
  simp only [overlapPair,lift_fst,lift_snd]
  exact ((overlap_family_lift_iff b c _ _ _).mp ⟨𝟙 _, by simp, by
    intro z hz
    exact overlap_hom_ext (basisMatrix b c) (by simpa using hz.1)⟩).le

def overlapIncidence : overlapObject (basisMatrix b c) ⟶ incidenceObject b c :=
  (overlapIncidence_exists b c).choose

theorem overlapIncidence_triangle : overlapIncidence b c ≫ incidenceInclusion b c = overlapPair b c :=
  (overlapIncidence_exists b c).choose_spec.1

/-- Reverse incidence is evaluated on both old projections in their opposite order. -/
theorem overlapReverseIncidence_exists : ∃! f : overlapObject (basisMatrix b c) ⟶ incidenceObject c b,
    f ≫ incidenceInclusion c b = overlapPair b c ≫ (β_ _ _).hom := by
  apply (incidence_lift_iff c b _ _).mpr
  simp only [Category.assoc,braiding_hom_fst,braiding_hom_snd,overlapPair,lift_fst,lift_snd]
  exact ((overlap_family_lift_iff b c _ _ _).mp ⟨𝟙 _, by simp, by
    intro z hz
    exact overlap_hom_ext (basisMatrix b c) (by simpa using hz.1)⟩).ge

def overlapReverseIncidence : overlapObject (basisMatrix b c) ⟶ incidenceObject c b :=
  (overlapReverseIncidence_exists b c).choose

theorem overlapReverseIncidence_triangle : overlapReverseIncidence b c ≫ incidenceInclusion c b =
    overlapPair b c ≫ (β_ _ _).hom := (overlapReverseIncidence_exists b c).choose_spec.1

/-- Braiding places the reverse whole incidence over the same ordered chart product. -/
def reverseIncidenceInclusion : incidenceObject c b ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I) (J' := J) :=
  incidenceInclusion c b ≫ (β_ _ _).hom

theorem overlapIncidence_square : overlapIncidence b c ≫ incidenceInclusion b c =
    overlapReverseIncidence b c ≫ reverseIncidenceInclusion b c := by
  rw [reverseIncidenceInclusion,← Category.assoc,overlapReverseIncidence_triangle,overlapIncidence_triangle]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [Category.assoc,braiding_hom_fst,braiding_hom_snd]

/-- Every whole Scheme test of the two opposite incidences has a unique OLD overlap lift. -/
theorem overlapIncidence_lift (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ incidenceObject b c) (q : X ⟶ incidenceObject c b)
    (h : p ≫ incidenceInclusion b c = q ≫ reverseIncidenceInclusion b c) :
    ∃! z : X ⟶ overlapObject (basisMatrix b c),
      z ≫ overlapIncidence b c = p ∧ z ≫ overlapReverseIncidence b c = q := by
  let a := p ≫ incidenceInclusion b c
  let d := q ≫ incidenceInclusion c b
  have hf : scalarGraph b (NaiveOrthogonal.globalRing X) (coordinates (a ≫ fst _ _)) ≤
      scalarGraph c (NaiveOrthogonal.globalRing X) (coordinates (a ≫ snd _ _)) :=
    (incidence_lift_iff b c X a).mp ⟨p,rfl,fun t ht => (cancel_mono (incidenceInclusion b c)).mp ht⟩
  have hr := (incidence_lift_iff c b X d).mp
    ⟨q,rfl,fun t ht => (cancel_mono (incidenceInclusion c b)).mp ht⟩
  have ha : a ≫ fst _ _ = d ≫ snd _ _ := by
    simpa only [a,d,reverseIncidenceInclusion,Category.assoc,braiding_hom_fst] using congrArg (fun f => f ≫ fst _ _) h
  have hd : a ≫ snd _ _ = d ≫ fst _ _ := by
    simpa only [a,d,reverseIncidenceInclusion,Category.assoc,braiding_hom_snd] using congrArg (fun f => f ≫ snd _ _) h
  rw [← ha,← hd] at hr
  obtain ⟨z,⟨hz₁,hz₂⟩,hu⟩ := (overlap_family_lift_iff b c X _ _).mpr (le_antisymm hf hr)
  have hz : z ≫ overlapPair b c = a := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,overlapPair,lift_fst,lift_snd,hz₁,hz₂]
  have hp : z ≫ overlapIncidence b c = p := by
    apply (cancel_mono (incidenceInclusion b c)).mp
    rw [Category.assoc,overlapIncidence_triangle,hz]
  have hq : z ≫ overlapReverseIncidence b c = q := by
    apply (cancel_mono (incidenceInclusion c b)).mp
    rw [Category.assoc,overlapReverseIncidence_triangle,← Category.assoc,hz]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,braiding_hom_fst]; exact hd
    · simp only [Category.assoc,braiding_hom_snd]; exact ha
  refine ⟨z,⟨hp,hq⟩,?_⟩
  intro t ht
  apply overlap_hom_ext (basisMatrix b c)
  have he : t ≫ overlapPair b c = a := by rw [← overlapIncidence_triangle,← Category.assoc,ht.1]
  have ht0 : t ≫ overlapInclusion (basisMatrix b c) = a ≫ fst _ _ := by
    simpa only [overlapPair,Category.assoc,lift_fst] using congrArg (fun f => f ≫ fst _ _) he
  exact ht0.trans hz₁.symm

/-- The OLD overlap is the whole intersection of both closed incidences. -/
theorem overlapIncidence_isPullback : IsPullback (overlapIncidence b c) (overlapReverseIncidence b c)
    (incidenceInclusion b c) (reverseIncidenceInclusion b c) := by
  let h := overlapIncidence_square b c
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ h)
  refine PullbackCone.IsLimit.mk h
    (fun s => (overlapIncidence_lift b c s.pt s.fst s.snd s.condition).choose)
    (fun s => (overlapIncidence_lift b c s.pt s.fst s.snd s.condition).choose_spec.1.1)
    (fun s => (overlapIncidence_lift b c s.pt s.fst s.snd s.condition).choose_spec.1.2) ?_
  intro s t ht hu
  exact (overlapIncidence_lift b c s.pt s.fst s.snd s.condition).choose_spec.2 t ⟨ht,hu⟩

/-- Closedness of the OLD overlap into the same chart product. -/
theorem overlapPair_closed : IsClosedImmersion (overlapPair b c).left := by
  haveI : IsIso (β_ (object k I J) (object k I J)).hom.left := by
    change IsIso (((Over.forget _).mapIso (β_ (object k I J) (object k I J))).hom)
    infer_instance
  have hc : IsClosedImmersion (reverseIncidenceInclusion b c).left :=
    IsClosedImmersion.comp _ _
  haveI : IsClosedImmersion (overlapIncidence b c).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      ((overlapIncidence_isPullback b c).map (Over.forget _)).flip hc
  rw [← overlapIncidence_triangle]
  exact IsClosedImmersion.comp _ _

/-- The chart-pair diagonal is closed, with both projections. -/
theorem basisChartPair_closed :
    IsClosedImmersion (pullback.mapDesc (basisGluedChart b) (basisGluedChart c)
      (basisGluedBase (k := k) (I := I) (J := J) (V := V))) := by
  have sq : IsPullback (overlapInclusion (basisMatrix b c)).left
      (overlapSender (basisMatrix b c)).left (basisGluedChart b) (basisGluedChart c) :=
    (basisGluedChartOver_isPullback b c).map (Over.forget _)
  let e := sq.isoPullback
  let t := pullback.congrHom (basisGluedChart_base b) (basisGluedChart_base c)
  have he : e.hom ≫ pullback.mapDesc (basisGluedChart b) (basisGluedChart c)
      (basisGluedBase (k := k) (I := I) (J := J) (V := V)) ≫ t.hom = (overlapPair b c).left := by
    apply pullback.hom_ext
    · simp only [Category.assoc,t,pullback.congrHom_hom,pullback.map,pullback.lift_fst,
        Category.comp_id,pullback.mapDesc,overlapPair,Over.lift_left]
      exact sq.isoPullback_hom_fst
    · simp only [Category.assoc,t,pullback.congrHom_hom,pullback.map,pullback.lift_snd,
        Category.comp_id,pullback.mapDesc,overlapPair,Over.lift_left]
      exact sq.isoPullback_hom_snd
  apply (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.hom _).mp
  apply (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ t.hom).mp
  rw [Category.assoc,he]
  exact overlapPair_closed b c

/-- Same glued graph scheme is separated over same field, via its closed diagonal. -/
theorem basisGluedBase_separated :
    IsSeparated (basisGluedBase (k := k) (I := I) (J := J) (V := V)) := by
  let U := OpenAtlasCartesian.chartCover (fun _ : Basis (I ⊕ J) k V => (object k I J).left)
    basisGluedChart basisGluedChart_jointly_surjective
  haveI : ∀ i : U.I₀, IsAffine (U.X i) := fun _ =>
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (J × I) k))))
  let Q : AffineTargetMorphismProperty := fun X _ f => IsAffine X ∧ Function.Surjective f.appTop
  haveI : HasAffineProperty @IsClosedImmersion Q := IsClosedImmersion.hasAffineProperty
  haveI : Q.IsLocal := HasAffineProperty.isLocal_affineProperty @IsClosedImmersion
  have hd : Q.diagonal (basisGluedBase (k := k) (I := I) (J := J) (V := V)) := by
    apply AffineTargetMorphismProperty.diagonal_of_openCover_source (Q := Q) _ U
    intro i j
    exact (HasAffineProperty.iff_of_isAffine (P := @IsClosedImmersion)).mp
      (basisChartPair_closed (show Basis (I ⊕ J) k V from i) (show Basis (I ⊕ J) k V from j))
  exact ⟨(HasAffineProperty.diagonal_iff @IsClosedImmersion (Q := Q)).mp hd⟩

/-- The relative graph diagonal is a closed immersion. -/
theorem basisGluedBase_diagonal_closed :
    IsClosedImmersion (pullback.diagonal (basisGluedBase (k := k) (I := I) (J := J) (V := V))) := by
  letI := basisGluedBase_separated (k := k) (I := I) (J := J) (V := V)
  infer_instance

end LocalDensityMass.SubspaceGraphChart
