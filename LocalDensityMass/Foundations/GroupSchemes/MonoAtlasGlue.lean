import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphIncidence
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OpenAtlasCartesian
import LocalDensityMass.Foundations.GroupSchemes.OrbitAtlasRelation

/-! Gluing of a family of whole Monos with open pair projections. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace LocalDensityMass.MonoAtlasGlue
variable {S : Scheme.{u}} {I : Type u} (U : I → Scheme.{u}) (j : ∀ i, U i ⟶ S)
  [∀ i, Mono (j i)]

/-- Canonical cyclic rotation of a same-source triple intersection. -/
def rotate (a b c : I) :
    pullback (pullback.fst (j a) (j b)) (pullback.fst (j a) (j c)) ⟶
      pullback (pullback.fst (j b) (j c)) (pullback.fst (j b) (j a)) := by
  refine pullback.lift ?_ (pullback.fst _ _ ≫ (pullbackSymmetry _ _).hom) ?_
  · refine pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _)
      (pullback.snd _ _ ≫ pullback.snd _ _) ?_
    rw [Category.assoc,← pullback.condition,← Category.assoc,pullback.condition,Category.assoc,pullback.condition,Category.assoc]
  · simp

theorem rotate_snd (a b c : I) : rotate U j a b c ≫ pullback.snd _ _ =
    pullback.fst _ _ ≫ (pullbackSymmetry (j a) (j b)).hom := pullback.lift_snd _ _ _

theorem rotate_fst_fst (a b c : I) :
    rotate U j a b c ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.snd _ _ := by simp [rotate]

theorem rotate_fst_snd (a b c : I) :
    rotate U j a b c ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd _ _ := by simp [rotate]

theorem rotate_snd_snd (a b c : I) :
    rotate U j a b c ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ pullback.fst _ _ := by simp [rotate]

theorem rotate_cocycle (a b c : I) :
    rotate U j a b c ≫ rotate U j b c a ≫ rotate U j c a b = 𝟙 _ := by
  haveI : Mono (pullback.fst (j a) (j b)) := inferInstance
  haveI : Mono (pullback.fst (pullback.fst (j a) (j b)) (pullback.fst (j a) (j c))) := inferInstance
  apply (cancel_mono (pullback.fst (pullback.fst (j a) (j b)) (pullback.fst (j a) (j c)) ≫ pullback.fst (j a) (j b))).mp
  simp only [Category.assoc,rotate_fst_fst,rotate_fst_snd,rotate_snd_snd,Category.id_comp]

/-- Scheme.GlueData; whole pair domains are the pullbacks. -/
def glueData (ho : ∀ a b, IsOpenImmersion (pullback.fst (j a) (j b))) : Scheme.GlueData.{u} where
  J := I
  U := U
  V ab := pullback (j ab.1) (j ab.2)
  f a b := pullback.fst _ _
  f_mono a b := inferInstance
  f_id a := inferInstance
  t a b := (pullbackSymmetry _ _).hom
  t_id a := by simp
  t' a b c := rotate U j a b c
  t_fac a b c := rotate_snd U j a b c
  cocycle a b c := rotate_cocycle U j a b c
  f_open := ho

variable (ho : ∀ a b, IsOpenImmersion (pullback.fst (j a) (j b)))
abbrev glued : Scheme := (glueData U j ho).glued
abbrev chart (a : I) : U a ⟶ glued U j ho := (glueData U j ho).ι a

def toAmbient : glued U j ho ⟶ S := by
  fapply Multicoequalizer.desc
  · exact j
  rintro ⟨a,b⟩
  change pullback.fst (j a) (j b) ≫ j a = ((pullbackSymmetry _ _).hom ≫ pullback.fst _ _) ≫ j b
  simpa using pullback.condition

theorem chart_toAmbient (a : I) : chart U j ho a ≫ toAmbient U j ho = j a :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The glued map is a whole Mono: intersections identify every pair of local lifts. -/
theorem toAmbient_mono : Mono (toAmbient U j ho) := by
  constructor
  intro T f g h
  let C : (glued U j ho).OpenCover := (glueData U j ho).openCover
  apply Scheme.Cover.hom_ext (C.pullback₁ f)
  intro i
  change I at i
  let Y : Scheme.{u} := (C.pullback₁ f).X i
  let e : Y ⟶ T := (C.pullback₁ f).f i
  let x : Y ⟶ U i := C.pullbackHom f i
  have hx : x ≫ chart U j ho i = e ≫ f := pullback.condition.symm
  apply Scheme.Cover.hom_ext (C.pullback₁ (e ≫ g))
  intro l
  change I at l
  let R : Scheme.{u} := (C.pullback₁ (e ≫ g)).X l
  let v : R ⟶ Y := (C.pullback₁ (e ≫ g)).f l
  let y : R ⟶ U l := C.pullbackHom (e ≫ g) l
  have hy : y ≫ chart U j ho l = v ≫ e ≫ g := pullback.condition.symm
  have hxj := congrArg (fun t => t ≫ toAmbient U j ho) hx
  rw [Category.assoc,chart_toAmbient] at hxj
  have hyj := congrArg (fun t => t ≫ toAmbient U j ho) hy
  rw [Category.assoc,chart_toAmbient] at hyj
  have he : (v ≫ x) ≫ j i = y ≫ j l := by
    rw [Category.assoc,hxj,hyj]
    simpa only [Category.assoc] using congrArg (fun z => v ≫ e ≫ z) h
  let z := pullback.lift (v ≫ x) y he
  have hz : (v ≫ x) ≫ chart U j ho i = y ≫ chart U j ho l := by
    have hc := (glueData U j ho).glue_condition i l
    change (pullbackSymmetry (j i) (j l)).hom ≫ pullback.fst _ _ ≫ chart U j ho l =
      pullback.fst _ _ ≫ chart U j ho i at hc
    rw [pullbackSymmetry_hom_comp_fst_assoc] at hc
    have hh := congrArg (fun t => z ≫ t) hc
    simpa only [z,← Category.assoc,pullback.lift_fst,pullback.lift_snd] using hh.symm
  change v ≫ (e ≫ f) = v ≫ (e ≫ g)
  calc
    _ = (v ≫ x) ≫ chart U j ho i := by rw [Category.assoc,hx]
    _ = y ≫ chart U j ho l := hz
    _ = _ := hy

end LocalDensityMass.MonoAtlasGlue

namespace LocalDensityMass.ClosedAtlasGlue
variable {S : Scheme.{u}} {I : Type u} (P Z : I → Scheme.{u})
  (a : ∀ i, P i ⟶ S) (inc : ∀ i, Z i ⟶ P i)
  [∀ i, IsOpenImmersion (a i)] [∀ i, Mono (inc i)]
  (compat : ∀ (T : Scheme.{u}) (i l : I) (p : T ⟶ P i) (q : T ⟶ P l),
    p ≫ a i = q ≫ a l →
      ((∃ z : T ⟶ Z i, z ≫ inc i = p) ↔ (∃ z : T ⟶ Z l, z ≫ inc l = q)))

/-- Whole local closed objects mapped to same ambient scheme. -/
def arrow (i : I) := inc i ≫ a i

instance arrow_mono (i : I) : Mono (arrow P Z a inc i) := by dsimp [arrow]; infer_instance

/-- Whole comparison from closed-pair intersection to the ambient chart preimage. -/
def pairToChart (i l : I) : pullback (arrow P Z a inc i) (arrow P Z a inc l) ⟶
    pullback (arrow P Z a inc i) (a l) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ inc l) (by
    simpa only [arrow,Category.assoc] using (pullback.condition (f := arrow P Z a inc i) (g := arrow P Z a inc l)))

theorem pairToChart_fst (i l : I) : pairToChart P Z a inc i l ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

include compat in
/-- Whole regular lift on the chart preimage, from the all-test relation. -/
theorem pair_local_lift (i l : I) :
    ∃ z : pullback (arrow P Z a inc i) (a l) ⟶ Z l, z ≫ inc l = pullback.snd _ _ := by
  have he : (pullback.fst (arrow P Z a inc i) (a l) ≫ inc i) ≫ a i =
      pullback.snd (arrow P Z a inc i) (a l) ≫ a l := by
    simpa only [arrow,Category.assoc] using (pullback.condition (f := arrow P Z a inc i) (g := a l))
  exact (compat _ i l _ _ he).mp ⟨pullback.fst _ _,rfl⟩

def pairFromChart (i l : I) : pullback (arrow P Z a inc i) (a l) ⟶
    pullback (arrow P Z a inc i) (arrow P Z a inc l) :=
  pullback.lift (pullback.fst _ _) (pair_local_lift P Z a inc compat i l).choose (by
    calc
      _ = pullback.snd (arrow P Z a inc i) (a l) ≫ a l := pullback.condition
      _ = ((pair_local_lift P Z a inc compat i l).choose ≫ inc l) ≫ a l :=
        congrArg (fun f => f ≫ a l) (pair_local_lift P Z a inc compat i l).choose_spec.symm
      _ = _ := Category.assoc _ _ _)

theorem pairFromChart_fst (i l : I) :
    pairFromChart P Z a inc compat i l ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

/-- Inverse arrows over same whole local closed chart. -/
def pairIso (i l : I) : pullback (arrow P Z a inc i) (arrow P Z a inc l) ≅
    pullback (arrow P Z a inc i) (a l) :=
  SubspaceGraphChart.incidenceIsoOfProjections (pairToChart P Z a inc i l)
    (pairFromChart P Z a inc compat i l) (pullback.fst _ _) (pullback.fst _ _)
    (pairToChart_fst P Z a inc i l) (pairFromChart_fst P Z a inc compat i l)

include compat in
/-- Both whole intersection projections are open, from exact lift compatibility. -/
theorem pair_open (i l : I) : IsOpenImmersion (pullback.fst (arrow P Z a inc i) (arrow P Z a inc l)) := by
  have he := pairToChart_fst P Z a inc i l
  change (pairIso P Z a inc compat i l).hom ≫ _ = _ at he
  rw [← he]
  infer_instance

/-- Gluing datum of the entire local closed objects, not an input certificate. -/
def glueData : Scheme.GlueData.{u} := MonoAtlasGlue.glueData Z (arrow P Z a inc)
  (pair_open P Z a inc compat)

abbrev glued : Scheme := (glueData P Z a inc compat).glued
abbrev chart (i : I) : Z i ⟶ glued P Z a inc compat := (glueData P Z a inc compat).ι i

def toAmbient : glued P Z a inc compat ⟶ S :=
  MonoAtlasGlue.toAmbient Z (arrow P Z a inc) (pair_open P Z a inc compat)

theorem chart_toAmbient (i : I) : chart P Z a inc compat i ≫ toAmbient P Z a inc compat = inc i ≫ a i :=
  MonoAtlasGlue.chart_toAmbient _ _ _ i

/-- The glued inclusion is a whole Mono into same ambient scheme. -/
theorem toAmbient_mono : Mono (toAmbient P Z a inc compat) :=
  MonoAtlasGlue.toAmbient_mono _ _ _

/-- The old local closed object is the exact whole preimage of its ambient chart. -/
theorem chart_lift (i : I) (T : Scheme.{u})
    (f : T ⟶ glued P Z a inc compat) (p : T ⟶ P i)
    (h : f ≫ toAmbient P Z a inc compat = p ≫ a i) :
    ∃! q : T ⟶ Z i, q ≫ chart P Z a inc compat i = f ∧ q ≫ inc i = p := by
  let C : (glued P Z a inc compat).OpenCover := (glueData P Z a inc compat).openCover
  letI := toAmbient_mono P Z a inc compat
  obtain ⟨q,hq,_⟩ := OrbitAtlasRelation.factor_of_cover (inc i) p (C.pullback₁ f) (fun l => by
    change I at l
    let Y := (C.pullback₁ f).X l
    let e : Y ⟶ T := (C.pullback₁ f).f l
    let x : Y ⟶ Z l := C.pullbackHom f l
    have hx : x ≫ chart P Z a inc compat l = e ≫ f := pullback.condition.symm
    have he : (x ≫ inc l) ≫ a l = (e ≫ p) ≫ a i := by
      rw [Category.assoc,← chart_toAmbient P Z a inc compat l,← Category.assoc x,hx]
      simpa only [Category.assoc] using congrArg (fun z => e ≫ z) h
    exact (compat Y l i (x ≫ inc l) (e ≫ p) he).mp ⟨x,rfl⟩)
  have hf : q ≫ chart P Z a inc compat i = f := by
    apply (cancel_mono (toAmbient P Z a inc compat)).mp
    rw [Category.assoc,chart_toAmbient,← Category.assoc,hq,h]
  refine ⟨q,⟨hf,hq⟩,?_⟩
  intro r hr
  exact (cancel_mono (inc i)).mp (hr.2.trans hq.symm)

/-- Whole Scheme cartesian square for every closed chart and its ambient open. -/
theorem chart_square (i : I) :
    IsPullback (chart P Z a inc compat i) (inc i) (toAmbient P Z a inc compat) (a i) := by
  let h := chart_toAmbient P Z a inc compat i
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ h)
  refine PullbackCone.IsLimit.mk h
    (fun s => (chart_lift P Z a inc compat i s.pt s.fst s.snd s.condition).choose)
    (fun s => (chart_lift P Z a inc compat i s.pt s.fst s.snd s.condition).choose_spec.1.1)
    (fun s => (chart_lift P Z a inc compat i s.pt s.fst s.snd s.condition).choose_spec.1.2) ?_
  intro s m hm hn
  exact (chart_lift P Z a inc compat i s.pt s.fst s.snd s.condition).choose_spec.2 m ⟨hm,hn⟩

/-- Every whole test factors uniquely iff all chart pullbacks have whole local lifts. -/
theorem lift_local_iff (cover : ∀ x : S, ∃ i, ∃ y : P i, a i y = x)
    (T : Scheme.{u}) (f : T ⟶ S) :
    (∃! z : T ⟶ glued P Z a inc compat, z ≫ toAmbient P Z a inc compat = f) ↔
      (∀ (Y : Scheme.{u}) (t : Y ⟶ T) (i : I) (p : Y ⟶ P i),
        p ≫ a i = t ≫ f → ∃ z : Y ⟶ Z i, z ≫ inc i = p) := by
  letI := toAmbient_mono P Z a inc compat
  constructor
  · rintro ⟨z,hz,_⟩ Y t i p hp
    have h : (t ≫ z) ≫ toAmbient P Z a inc compat = p ≫ a i := by
      rw [Category.assoc,hz,← hp]
    obtain ⟨q,hq,_⟩ := chart_lift P Z a inc compat i Y (t ≫ z) p h
    exact ⟨q,hq.2⟩
  · intro hl
    let C : S.OpenCover := OpenAtlasCartesian.chartCover P a cover
    apply OrbitAtlasRelation.factor_of_cover (toAmbient P Z a inc compat) f (C.pullback₁ f)
    intro i
    change I at i
    obtain ⟨z,hz⟩ := hl ((C.pullback₁ f).X i) ((C.pullback₁ f).f i) i
      (C.pullbackHom f i) pullback.condition.symm
    refine ⟨z ≫ chart P Z a inc compat i,?_⟩
    rw [Category.assoc,chart_toAmbient,← Category.assoc,hz]
    exact pullback.condition.symm

/-- Closedness descends on the ambient open cover through whole cartesian squares. -/
theorem toAmbient_closed (cover : ∀ x : S, ∃ i, ∃ y : P i, a i y = x)
    (hc : ∀ i, IsClosedImmersion (inc i)) : IsClosedImmersion (toAmbient P Z a inc compat) := by
  letI (i : I) : IsOpenImmersion (chart P Z a inc compat i) := Scheme.GlueData.ι_isOpenImmersion (glueData P Z a inc compat) i
  exact OpenAtlasCartesian.property_of_squares _ P (chart P Z a inc compat) a inc
    (toAmbient P Z a inc compat)
    @IsClosedImmersion cover (chart_square P Z a inc compat) hc

end LocalDensityMass.ClosedAtlasGlue

namespace LocalDensityMass.OpenProductAtlas
open MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
variable {B : Scheme.{u}} {A X : Over B} (f : A ⟶ X) (Y : Over B)

/-- The product with a morphism is its whole base-change square. -/
theorem right_square : IsPullback (f ▷ Y).left (fst A Y).left (fst X Y).left f.left := by
  let w : (f ▷ Y).left ≫ (fst X Y).left = (fst A Y).left ≫ f.left := Over.whiskerRight_left_fst f
  have ws : (f ▷ Y).left ≫ (snd X Y).left = (snd A Y).left := Over.whiskerRight_left_snd f
  let lift0 (s : PullbackCone (fst X Y).left f.left) : s.pt ⟶ (A ⊗ Y).left :=
    pullback.lift s.snd (s.fst ≫ (snd X Y).left) (by
      calc
        _ = (s.snd ≫ f.left) ≫ X.hom := by rw [Category.assoc,f.w]
        _ = (s.fst ≫ (fst X Y).left) ≫ X.hom := congrArg (fun t => t ≫ X.hom) s.condition.symm
        _ = _ := by rw [Category.assoc,Category.assoc]; exact congrArg (fun t => s.fst ≫ t) pullback.condition)
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ w)
  refine PullbackCone.IsLimit.mk w lift0 ?_ ?_ ?_
  · intro s
    apply pullback.hom_ext
    · change lift0 s ≫ ((f ▷ Y).left ≫ (fst X Y).left) = _
      rw [w,← Category.assoc]
      have hl : lift0 s ≫ (fst A Y).left = s.snd := pullback.lift_fst _ _ _
      rw [hl]
      exact s.condition.symm
    · change lift0 s ≫ ((f ▷ Y).left ≫ (snd X Y).left) = _
      rw [ws]
      exact pullback.lift_snd _ _ _
  · intro s
    exact pullback.lift_fst _ _ _
  · intro s m hm hn
    apply pullback.hom_ext
    · change m ≫ (fst A Y).left = _
      rw [pullback.lift_fst]
      exact hn
    · change m ≫ (snd A Y).left = _
      rw [pullback.lift_snd]
      have he := congrArg (fun t => t ≫ (snd X Y).left) hm
      simpa only [Category.assoc,ws] using he

/-- The symmetric whole product base-change square. -/
theorem left_square {A Y : Over B} (g : A ⟶ Y) (X : Over B) :
    IsPullback (X ◁ g).left (snd X A).left (snd X Y).left g.left := by
  exact (right_square g X).of_iso
    ((Over.forget B).mapIso (β_ A X)) ((Over.forget B).mapIso (β_ Y X)) (Iso.refl _) (Iso.refl _)
    (by apply pullback.hom_ext <;> simp [Over.whiskerLeft_left,Over.whiskerRight_left]) (by simp) (by simp) (by simp)

/-- Open charts in both factors cover the entire product. -/
theorem product_cover {K L : Type u} {X Y : Over B}
    (P : K → Over B) (Q : L → Over B) (a : ∀ i, P i ⟶ X) (b : ∀ l, Q l ⟶ Y)
    [∀ i, IsOpenImmersion (a i).left] [∀ l, IsOpenImmersion (b l).left]
    (ha : ∀ x : X.left, ∃ i, ∃ p : (P i).left, (a i).left p = x)
    (hb : ∀ y : Y.left, ∃ l, ∃ q : (Q l).left, (b l).left q = y)
    (z : (X ⊗ Y).left) : ∃ i l, ∃ t : (P i ⊗ Q l).left, (a i ⊗ₘ b l).left t = z := by
  obtain ⟨l,q,hq⟩ := hb ((snd X Y).left z)
  let sq := left_square (b l) X
  letI : IsOpenImmersion (X ◁ b l).left := MorphismProperty.of_isPullback sq.flip inferInstance
  have hz : z ∈ Set.range (X ◁ b l).left := by
    change z ∈ (X ◁ b l).left.opensRange
    rw [← OpenAtlasCartesian.preimage_range sq]
    exact ⟨q,hq⟩
  obtain ⟨y,hy⟩ := hz
  obtain ⟨i,p,hp⟩ := ha ((fst X (Q l)).left y)
  let sq' := right_square (a i) (Q l)
  letI : IsOpenImmersion (a i ▷ Q l).left := MorphismProperty.of_isPullback sq'.flip inferInstance
  have hz' : y ∈ Set.range (a i ▷ Q l).left := by
    change y ∈ (a i ▷ Q l).left.opensRange
    rw [← OpenAtlasCartesian.preimage_range sq']
    exact ⟨p,hp⟩
  obtain ⟨t,ht⟩ := hz'
  refine ⟨i,l,t,?_⟩
  rw [tensorHom_def,Over.comp_left,Scheme.Hom.comp_apply,ht,hy]

end LocalDensityMass.OpenProductAtlas
