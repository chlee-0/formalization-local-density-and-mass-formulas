import LocalDensityMass.Foundations.FlatDescent.AffineMorphismDescent
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConstructibleOrbitOpen

/-! Descent of morphisms along faithfully flat maps of affine schemes.
The proof uses the equalizer on affine global sections and Zariski gluing.
The gluing identities follow Yong-Gyu Choi's argument in Mathlib's
`AlgebraicGeometry/EffectiveEpi.lean` (Apache-2.0). -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace TopologicalSpace.Opens
universe u
namespace LocalDensityMass.AffineCoverMorphismDescent
variable {k : Type u} [CommRing k]
  {X Y Z : Over (NaiveOrthogonal.Base (A := k))}
  (p : X ⟶ Y) [IsAffineHom p.left] [Flat p.left] [Surjective p.left]
  (f : X ⟶ Z)
  (hrel : ∀ (W : Over (NaiveOrthogonal.Base (A := k))) (a b : W ⟶ X),
    a ≫ p = b ≫ p → a ≫ f = b ≫ f)

include hrel in
/-- The Scheme pullback retains the whole compatibility. -/
theorem pair_compatible : pullback.fst p.left p.left ≫ f.left =
    pullback.snd p.left p.left ≫ f.left := by
  let P : Over (NaiveOrthogonal.Base (A := k)) := Over.mk (pullback.fst p.left p.left ≫ X.hom)
  let a : P ⟶ X := Over.homMk (pullback.fst p.left p.left) rfl
  let b : P ⟶ X := Over.homMk (pullback.snd p.left p.left) (by
    change pullback.snd p.left p.left ≫ X.hom = pullback.fst p.left p.left ≫ X.hom
    rw [← p.w,← Category.assoc,← Category.assoc,pullback.condition])
  exact congrArg (fun t => t.left) (hrel P a b (Over.OverMorphism.ext pullback.condition))

include hrel in
/-- A whole equalizer condition implies equality on ALL underlying fibres. -/
theorem point_fibre (a b : X.left) (h : p.left a = p.left b) : f.left a = f.left b := by
  obtain ⟨z,hz,hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := p.left) (g := p.left) a b h
  have he := congrArg (fun t : pullback p.left p.left ⟶ Z.left => t z) (pair_compatible p f hrel)
  simpa only [Scheme.Hom.comp_apply,hz,hz'] using he

def baseFunction (y : Y.left) : Z.left := f.left (p.left.surjective y).choose

include hrel in
theorem baseFunction_comp (x : X.left) : baseFunction p f (p.left x) = f.left x :=
  point_fibre p f hrel _ _ (p.left.surjective (p.left x)).choose_spec

include hrel in
/-- Continuous underlying map is derived via flat quotient topology. -/
def baseMap : C(Y.left,Z.left) where
  toFun := baseFunction p f
  continuous_toFun := (Flat.isQuotientMap_of_surjective p.left).continuous_iff.mpr (by
    have he : baseFunction p f ∘ p.left = f.left := funext (baseFunction_comp p f hrel)
    rw [he]
    exact f.left.continuous)

/-- An affine target chart refines each affine base chart as needed. -/
theorem local_factor (U : Y.left.affineOpens) (V : Z.left.affineOpens)
    (hUV : (U.1 : Set Y.left) ⊆ baseMap p f hrel ⁻¹' (V.1 : Set Z.left)) :
    ∃ a : U.1.toScheme ⟶ Z.left,
      pullback.fst p.left U.1.ι ≫ f.left = pullback.snd p.left U.1.ι ≫ a := by
  let XU : Over (NaiveOrthogonal.Base (A := k)) := Over.mk (pullback.fst p.left U.1.ι ≫ X.hom)
  let YU : Over (NaiveOrthogonal.Base (A := k)) := Over.mk (U.1.ι ≫ Y.hom)
  let ZV : Over (NaiveOrthogonal.Base (A := k)) := Over.mk (V.1.ι ≫ Z.hom)
  let e : XU ⟶ X := Over.homMk (pullback.fst p.left U.1.ι) rfl
  let u : YU ⟶ Y := Over.homMk U.1.ι rfl
  let v : ZV ⟶ Z := Over.homMk V.1.ι rfl
  let q : XU ⟶ YU := Over.homMk (pullback.snd p.left U.1.ι) (by
    change pullback.snd p.left U.1.ι ≫ (U.1.ι ≫ Y.hom) = pullback.fst p.left U.1.ι ≫ X.hom
    rw [← Category.assoc,← pullback.condition,Category.assoc,p.w])
  have hq : q ≫ u = e ≫ p := Over.OverMorphism.ext pullback.condition.symm
  have hrange : Set.range (e ≫ f).left ⊆ (V.1 : Set Z.left) := by
    rintro z ⟨x,rfl⟩
    have he : p.left (pullback.fst p.left U.1.ι x) =
        U.1.ι (pullback.snd p.left U.1.ι x) :=
      congrArg (fun t : pullback p.left U.1.ι ⟶ Y.left => t x) pullback.condition
    have hv := hUV (pullback.snd p.left U.1.ι x).property
    change baseFunction p f (U.1.ι (pullback.snd p.left U.1.ι x)) ∈ (V.1 : Set Z.left) at hv
    rw [← he,baseFunction_comp p f hrel] at hv
    exact hv
  let f' : XU ⟶ ZV := OpenFactor.lift (e ≫ f) V.1 hrange
  have hf' : f' ≫ v = e ≫ f := OpenFactor.lift_inclusion _ _ _
  letI : IsAffine YU.left := U.2
  letI : IsAffine ZV.left := V.2
  letI : IsAffineHom q.left := inferInstanceAs (IsAffineHom (pullback.snd p.left U.1.ι))
  letI : IsAffine XU.left := isAffine_of_isAffineHom q.left
  letI : Flat q.left := inferInstanceAs (Flat (pullback.snd p.left U.1.ι))
  letI : Surjective q.left := inferInstanceAs (Surjective (pullback.snd p.left U.1.ι))
  have hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine q.left).mp ⟨inferInstance,inferInstance⟩
  have hrel' (W : Over (NaiveOrthogonal.Base (A := k))) (a b : W ⟶ XU)
      (hab : a ≫ q = b ≫ q) : a ≫ f' = b ≫ f' := by
    apply (cancel_mono v).mp
    simp only [Category.assoc,hf']
    apply hrel W (a ≫ e) (b ≫ e)
    simpa only [Category.assoc,hq] using congrArg (fun t => t ≫ u) hab
  obtain ⟨a,ha,_⟩ := AffineMorphismDescent.exists_unique_factor_of_faithfullyFlat q f' hff hrel'
  refine ⟨a.left ≫ V.1.ι,?_⟩
  exact (congrArg (fun t => t.left) hf').symm.trans
    (congrArg (fun t => t.left) (by rw [← ha,Category.assoc] : f' ≫ v = q ≫ (a ≫ v)))

/-- Flatness, rather than mere scheme-point surjectivity, supplies cancellation. -/
theorem hom_ext {T : Over (NaiveOrthogonal.Base (A := k))} (a b : Y ⟶ T)
    (h : p ≫ a = p ≫ b) : a = b := by
  letI : Epi p.left := Flat.epi_of_flat_of_surjective p.left
  exact Over.OverMorphism.ext ((cancel_epi p.left).mp (congrArg (fun t => t.left) h))

include hrel in
/-- Affine chart factors glue to a whole factor into every target scheme over k. -/
theorem exists_factor : ∃ a : Y ⟶ Z, p ≫ a = f := by
  let b := baseMap p f hrel
  let I := { UV : Y.left.affineOpens × Z.left.affineOpens //
    (UV.1.1 : Set Y.left) ⊆ b ⁻¹' (UV.2.1 : Set Z.left) }
  have covers (y : Y.left) : ∃ i : I, y ∈ i.1.1.1 := by
    obtain ⟨V,hV,hy,_⟩ := isBasis_iff_nbhd.mp Z.left.isBasis_affineOpens (mem_top (b y))
    let B : Y.left.Opens := ⟨b ⁻¹' (V : Set Z.left),V.isOpen.preimage b.continuous⟩
    obtain ⟨U,hU,hyU,hUV⟩ := isBasis_iff_nbhd.mp Y.left.isBasis_affineOpens
      (show y ∈ B from hy)
    exact ⟨⟨(⟨U,hU⟩,⟨V,hV⟩),hUV⟩,hyU⟩
  let C : Y.left.OpenCover := Scheme.Cover.mkOfCovers I
    (fun i => i.1.1.1.toScheme) (fun i => i.1.1.1.ι)
    (fun y => by obtain ⟨i,hi⟩ := covers y; exact ⟨i,⟨y,hi⟩,rfl⟩)
    (fun _ => inferInstance)
  have hlocal (i : I) : ∃ a : C.X i ⟶ Z.left,
      pullback.fst p.left (C.f i) ≫ f.left = pullback.snd p.left (C.f i) ≫ a :=
    local_factor p f hrel i.1.1 i.1.2 i.2
  choose a ha using hlocal
  have compat (i j : I) : pullback.fst (C.f i) (C.f j) ≫ a i =
      pullback.snd (C.f i) (C.f j) ≫ a j := by
    letI : Epi (pullback.snd p.left (pullback.fst (C.f i) (C.f j) ≫ C.f i)) :=
      Flat.epi_of_flat_of_surjective _
    rw [← cancel_epi (pullback.snd p.left (pullback.fst (C.f i) (C.f j) ≫ C.f i)),
      ← cancel_epi (pullback.congrHom rfl pullback.condition.symm).hom]
    conv_rhs =>
      simp only [pullback.congrHom_hom,limit.lift_π_assoc,PullbackCone.mk_pt,cospan_right,
        PullbackCone.mk_π_app,Category.comp_id]
    rw [← pullbackLeftPullbackSndIso_inv_snd_snd,Category.assoc,
      ← pullbackLeftPullbackSndIso_inv_snd_snd,Category.assoc,← pullback.condition_assoc,
      ← ha i,← pullback.condition_assoc,← ha j]
    simp
  let aY : Y.left ⟶ Z.left := C.glueMorphisms a compat
  have hfa : p.left ≫ aY = f.left := by
    apply Scheme.Cover.hom_ext (C.pullback₁ p.left)
    intro i
    change pullback.fst p.left (C.f i) ≫ (p.left ≫ aY) =
      pullback.fst p.left (C.f i) ≫ f.left
    rw [← Category.assoc,pullback.condition,Category.assoc]
    dsimp only [aY]
    rw [Scheme.Cover.ι_glueMorphisms C a compat i]
    exact (ha i).symm
  let aO : Y ⟶ Z := Over.homMk aY (by
    letI : Epi p.left := Flat.epi_of_flat_of_surjective p.left
    apply (cancel_epi p.left).mp
    rw [← Category.assoc,hfa]
    exact f.w.trans p.w.symm)
  exact ⟨aO,Over.OverMorphism.ext hfa⟩

include hrel in
theorem exists_unique_factor : ∃! a : Y ⟶ Z, p ≫ a = f := by
  obtain ⟨a,ha⟩ := exists_factor p f hrel
  exact ⟨a,ha,fun b hb => hom_ext p b a (hb.trans ha.symm)⟩

/-- Categorical epi; source/target affineness is not assumed. -/
theorem epi : Epi p := by
  constructor
  intro T a b h
  exact hom_ext p a b h

/-- Regular epimorphism from the affine-flat-surjective geometry. -/
theorem isRegularEpi : IsRegularEpi p := by
  letI := epi p
  apply IsRegularEpi.of_epi_of_exists
  intro T g hg
  have hrelg (W : Over (NaiveOrthogonal.Base (A := k))) (a b : W ⟶ X)
      (hab : a ≫ p = b ≫ p) : a ≫ g = b ≫ g := by
    have he := congrArg (fun q => pullback.lift a b hab ≫ q) hg
    simpa only [← Category.assoc,pullback.lift_fst,pullback.lift_snd] using he
  obtain ⟨a,ha,_⟩ := exists_unique_factor p g hrelg
  exact ⟨a,ha⟩

theorem effectiveEpi : EffectiveEpi p := by
  letI := isRegularEpi p
  infer_instance

end LocalDensityMass.AffineCoverMorphismDescent
