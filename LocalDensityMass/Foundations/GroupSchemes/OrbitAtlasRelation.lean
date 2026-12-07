import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPair
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveOrbitGlobalMap

/-! Whole source-local factorization and Borel relations on the orbit atlas. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
universe u v
namespace LocalDensityMass.OrbitAtlasRelation

/-- Whole morphisms factor uniquely through a Mono if they do so on an open cover. -/
theorem factor_of_cover {T H E : Scheme.{u}} (j : H ⟶ E) [Mono j]
    (g : T ⟶ E) (C : T.OpenCover.{v})
    (hl : ∀ i, ∃ h : C.X i ⟶ H, h ≫ j = C.f i ≫ g) :
    ∃! h : T ⟶ H, h ≫ j = g := by
  choose h hh using hl
  have hc : ∀ i k, pullback.fst (C.f i) (C.f k) ≫ h i = pullback.snd _ _ ≫ h k := by
    intro i k
    apply (cancel_mono j).mp
    simp only [Category.assoc,hh]
    exact congrArg (fun a => a ≫ g) pullback.condition
  let f := C.glueMorphisms h hc
  have hf : f ≫ j = g := by
    apply C.hom_ext
    intro i
    rw [← Category.assoc,C.ι_glueMorphisms]
    exact hh i
  exact ⟨f,hf,fun h' hh' => (cancel_mono j).mp (hh'.trans hf.symm)⟩

variable {B : Scheme.{u}}

/-- The cover piece retains the structural map. -/
def coverObject (T : Over B) (C : T.left.OpenCover.{v}) (i : C.I₀) : Over B :=
  Over.mk (C.f i ≫ T.hom)

def coverInclusion (T : Over B) (C : T.left.OpenCover.{v}) (i : C.I₀) :
    coverObject T C i ⟶ T := Over.homMk (C.f i) rfl

/-- Source-local whole subgroup lifts glue over the same base. -/
theorem factorOver_of_cover {T H E : Over B} (j : H ⟶ E) [Mono j]
    (g : T ⟶ E) (C : T.left.OpenCover.{v})
    (hl : ∀ i, ∃ h : coverObject T C i ⟶ H, h ≫ j = coverInclusion T C i ≫ g) :
    ∃! h : T ⟶ H, h ≫ j = g := by
  obtain ⟨h,hh,_⟩ := factor_of_cover j.left g.left C (fun i => by
    obtain ⟨h,hh⟩ := hl i
    exact ⟨h.left,congrArg (fun t => t.left) hh⟩)
  have hb : h ≫ H.hom = T.hom := by
    rw [← j.w,← Category.assoc,hh,g.w]
  let f : T ⟶ H := Over.homMk h hb
  have hf : f ≫ j = g := Over.OverMorphism.ext hh
  exact ⟨f,hf,fun f' hf' => (cancel_mono j).mp (hf'.trans hf.symm)⟩

/-- Whole Scheme cartesian squares lift maps over the unchanged base. -/
def chartLift {W Z E X T : Over B} (w : W ⟶ E) (q : W ⟶ Z)
    (F : E ⟶ X) (j : Z ⟶ X) (sq : IsPullback w.left q.left F.left j.left)
    (x : T ⟶ E) (z : T ⟶ Z) (he : x ≫ F = z ≫ j) : T ⟶ W :=
  Over.homMk (sq.lift x.left z.left (congrArg (fun f => f.left) he)) (by
    rw [← w.w,← Category.assoc,sq.lift_fst,x.w])

theorem chartLift_projections {W Z E X T : Over B} (w : W ⟶ E) (q : W ⟶ Z)
    (F : E ⟶ X) (j : Z ⟶ X) (sq : IsPullback w.left q.left F.left j.left)
    (x : T ⟶ E) (z : T ⟶ Z) (he : x ≫ F = z ≫ j) :
    chartLift w q F j sq x z he ≫ w = x ∧ chartLift w q F j sq x z he ≫ q = z :=
  ⟨Over.OverMorphism.ext (sq.lift_fst _ _ _),Over.OverMorphism.ext (sq.lift_snd _ _ _)⟩


/-- Whole Over morphisms are determined by the underlying Scheme cover. -/
theorem cover_hom_ext {T Y : Over B} (C : T.left.OpenCover.{v}) (f g : T ⟶ Y)
    (h : ∀ i, coverInclusion T C i ≫ f = coverInclusion T C i ≫ g) : f = g :=
  Over.OverMorphism.ext (C.hom_ext f.left g.left (fun i => congrArg (fun a => a.left) (h i)))

/-- Pull back the same source atlas along a whole test morphism. -/
def coverPullbackMap {E T : Over B} (C : E.left.OpenCover.{v}) (x : T ⟶ E) (i : C.I₀) :
    coverObject T (C.pullback₁ x.left) i ⟶ coverObject E C i :=
  Over.homMk (C.pullbackHom x.left i) (by
    change pullback.snd x.left (C.f i) ≫ (C.f i ≫ E.hom) =
      pullback.fst x.left (C.f i) ≫ T.hom
    rw [← Category.assoc,← pullback.condition,Category.assoc,x.w])

theorem coverPullbackMap_fac {E T : Over B} (C : E.left.OpenCover.{v})
    (x : T ⟶ E) (i : C.I₀) :
    coverPullbackMap C x i ≫ coverInclusion E C i =
      coverInclusion T (C.pullback₁ x.left) i ≫ x :=
  Over.OverMorphism.ext pullback.condition.symm

attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {E H X : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
  (C : E.left.OpenCover.{v}) (j : H ⟶ E)
  (Z : C.I₀ → Over (NaiveOrthogonal.Base (A := k)))
  (z : ∀ i, Z i ⟶ X) (q : ∀ i, coverObject E C i ⟶ Z i)
  (F : E ⟶ X) (hF : ∀ i, coverInclusion E C i ≫ F = q i ≫ z i)
  (a : ∀ i, coverObject E C i ⊗ H ⟶ coverObject E C i)
  (ha : ∀ i, a i ≫ coverInclusion E C i =
    (fst _ _ ≫ coverInclusion E C i) * (snd _ _ ≫ j))
  (hq : ∀ i, a i ≫ q i = fst _ _ ≫ q i)

include hF ha hq in
/-- Whole chart invariance implies whole global invariance on every scheme test. -/
theorem invariant_tests (T : Over (NaiveOrthogonal.Base (A := k))) (x : T ⟶ E) (h : T ⟶ H) :
    (x * (h ≫ j)) ≫ F = x ≫ F := by
  apply cover_hom_ext (C.pullback₁ x.left)
  change ∀ i : C.I₀, coverInclusion T (C.pullback₁ x.left) i ≫ ((x * (h ≫ j)) ≫ F) =
    coverInclusion T (C.pullback₁ x.left) i ≫ (x ≫ F)
  intro i
  let e := coverInclusion T (C.pullback₁ x.left) i
  let p := coverPullbackMap C x i
  let r := lift p (e ≫ h) ≫ a i
  have hp : p ≫ coverInclusion E C i = e ≫ x := coverPullbackMap_fac C x i
  have hr : r ≫ coverInclusion E C i = e ≫ (x * (h ≫ j)) := by
    dsimp only [r]
    rw [Category.assoc,ha i,MonObj.comp_mul]
    simp only [← Category.assoc,lift_fst,lift_snd]
    rw [MonObj.comp_mul,hp,Category.assoc]
  have hrq : r ≫ q i = p ≫ q i := by
    dsimp only [r]
    rw [Category.assoc,hq i,← Category.assoc,lift_fst]
  calc
    e ≫ ((x * (h ≫ j)) ≫ F) = r ≫ coverInclusion E C i ≫ F := by simpa only [Category.assoc] using congrArg (fun f => f ≫ F) hr.symm
    _ = r ≫ q i ≫ z i := by rw [hF i]
    _ = p ≫ q i ≫ z i := by rw [← Category.assoc,hrq,Category.assoc]
    _ = e ≫ (x ≫ F) := by rw [← hF i,← Category.assoc,coverPullbackMap_fac,Category.assoc]

/-- The local pair supplies the unique Borel difference. -/
theorem local_fibres_of_iso [Mono j] {W Y : Over (NaiveOrthogonal.Base (A := k))}
    (w : W ⟶ E) (q : W ⟶ Y) (I : W ⊗ H ≅ pullback q q)
    (hd : I.inv ≫ (snd _ _ ≫ j) =
      (pullback.fst q q ≫ w)⁻¹ * (pullback.snd q q ≫ w))
    (T : Over (NaiveOrthogonal.Base (A := k))) (p r : T ⟶ W) (he : p ≫ q = r ≫ q) :
    ∃! h : T ⟶ H, h ≫ j = (p ≫ w)⁻¹ * (r ≫ w) := by
  let l := pullback.lift p r he
  refine ⟨l ≫ I.inv ≫ snd _ _, ?_, ?_⟩
  · have hh := congrArg (fun f => l ≫ f) hd
    simpa only [l,Category.assoc,MonObj.comp_mul,GrpObj.comp_inv,
      pullback.lift_fst_assoc,pullback.lift_snd_assoc] using hh
  · intro h hh
    apply (cancel_mono j).mp
    rw [hh]
    have hh' := congrArg (fun f => l ≫ f) hd
    simpa only [l,Category.assoc,MonObj.comp_mul,GrpObj.comp_inv,
      pullback.lift_fst_assoc,pullback.lift_snd_assoc] using hh'.symm

include hF in
/-- Equal global values give a unique whole subgroup difference by source gluing. -/
theorem fibres [Mono j]
    (sq : ∀ i, IsPullback (coverInclusion E C i).left (q i).left F.left (z i).left)
    (hl : ∀ i (T : Over (NaiveOrthogonal.Base (A := k))) (p r : T ⟶ coverObject E C i),
      p ≫ q i = r ≫ q i →
        ∃! h : T ⟶ H, h ≫ j = (p ≫ coverInclusion E C i)⁻¹ * (r ≫ coverInclusion E C i))
    (T : Over (NaiveOrthogonal.Base (A := k))) (x y : T ⟶ E) (he : x ≫ F = y ≫ F) :
    ∃! h : T ⟶ H, h ≫ j = x⁻¹ * y := by
  apply factorOver_of_cover j (x⁻¹ * y) (C.pullback₁ x.left)
  change ∀ i : C.I₀, ∃ h : coverObject T (C.pullback₁ x.left) i ⟶ H,
    h ≫ j = coverInclusion T (C.pullback₁ x.left) i ≫ (x⁻¹ * y)
  intro i
  let e := coverInclusion T (C.pullback₁ x.left) i
  let p := coverPullbackMap C x i
  have hp : p ≫ coverInclusion E C i = e ≫ x := coverPullbackMap_fac C x i
  have hy : (e ≫ y) ≫ F = (p ≫ q i) ≫ z i := by
    calc
      (e ≫ y) ≫ F = (e ≫ x) ≫ F := by rw [Category.assoc,Category.assoc,he]
      _ = (p ≫ coverInclusion E C i) ≫ F := by rw [hp]
      _ = (p ≫ q i) ≫ z i := by rw [Category.assoc,hF i,Category.assoc]
  let r := chartLift (coverInclusion E C i) (q i) F (z i) (sq i) (e ≫ y) (p ≫ q i) hy
  have hr := chartLift_projections (coverInclusion E C i) (q i) F (z i) (sq i) (e ≫ y) (p ≫ q i) hy
  obtain ⟨h,hh,_⟩ := hl i _ p r hr.2.symm
  refine ⟨h,?_⟩
  rw [hh,hr.1,hp,MonObj.comp_mul,GrpObj.comp_inv]

end LocalDensityMass.OrbitAtlasRelation
