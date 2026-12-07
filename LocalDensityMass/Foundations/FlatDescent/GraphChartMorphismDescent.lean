import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphAtlasTriple
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OpenAtlasCartesian

/-! Whole regular morphisms over a fixed base descend along open covers.
The compatibility hypothesis is on whole Scheme tests, not on rational points. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u v
namespace LocalDensityMass.GraphChartMorphismDescent
variable {B : Scheme.{u}} {I : Type v} {P Q : Over B}
  (U : I → Over B) (j : ∀ i, U i ⟶ P) (f : ∀ i, U i ⟶ Q)
  [∀ i, IsOpenImmersion (j i).left]
  (cover : ∀ x : P.left, ∃ i, ∃ y : (U i).left, (j i).left y = x)
  (compat : ∀ (X : Over B) (i t : I) (a : X ⟶ U i) (b : X ⟶ U t),
    a ≫ j i = b ≫ j t → a ≫ f i = b ≫ f t)

include compat

/-- Whole-test compatibility gives regular compatibility on intersections. -/
theorem scheme_compat (i t : I) :
    pullback.fst (j i).left (j t).left ≫ (f i).left =
      pullback.snd (j i).left (j t).left ≫ (f t).left := by
  let X : Over B := Over.mk (pullback.fst (j i).left (j t).left ≫ (U i).hom)
  let a : X ⟶ U i := Over.homMk (pullback.fst (j i).left (j t).left) rfl
  let b : X ⟶ U t := Over.homMk (pullback.snd (j i).left (j t).left) (by
    rw [← (j t).w,← Category.assoc,← pullback.condition,Category.assoc,(j i).w]
    rfl)
  exact congrArg (fun z => z.left) (compat X i t a b (Over.OverMorphism.ext pullback.condition))

/-- The open cover glues to one morphism over the same base. -/
def glue : P ⟶ Q := by
  let C := OpenAtlasCartesian.chartCover (fun i => (U i).left) (fun i => (j i).left) cover
  let g := C.glueMorphisms (fun i => (f i).left) (scheme_compat U j f compat)
  exact Over.homMk g (by
    apply C.hom_ext
    change ∀ i : I, (j i).left ≫ (g ≫ Q.hom) = (j i).left ≫ P.hom
    intro i
    have hi : (j i).left ≫ g = (f i).left :=
      C.ι_glueMorphisms (fun i => (f i).left) (scheme_compat U j f compat) i
    rw [← Category.assoc,hi]
    exact (f i).w.trans (j i).w.symm)

/-- Exact restriction to every old open, retaining the arrows. -/
theorem inclusion_glue (i : I) : j i ≫ glue U j f cover compat = f i := by
  apply Over.OverMorphism.ext
  let C := OpenAtlasCartesian.chartCover (fun i => (U i).left) (fun i => (j i).left) cover
  exact C.ι_glueMorphisms (fun i => (f i).left) (scheme_compat U j f compat) i

/-- Uniqueness among whole regular maps, not a pointwise uniqueness claim. -/
theorem glue_unique (g : P ⟶ Q) (hg : ∀ i, j i ≫ g = f i) :
    g = glue U j f cover compat := by
  apply Over.OverMorphism.ext
  apply (OpenAtlasCartesian.chartCover (fun i => (U i).left) (fun i => (j i).left) cover).hom_ext
  intro i
  exact congrArg (fun z => z.left) ((hg i).trans (inclusion_glue U j f cover compat i).symm)

/-- Every Scheme restriction law for the glued morphism. -/
theorem glue_tests (X : Over B) (i : I) (z : X ⟶ U i) :
    (z ≫ j i) ≫ glue U j f cover compat = z ≫ f i := by
  rw [Category.assoc,inclusion_glue]

omit compat

/-- Pullback of the same open cover along an arbitrary Scheme test. -/
def testCover (X : Over B) (x : X ⟶ P) : X.left.OpenCover :=
  (OpenAtlasCartesian.chartCover (fun i => (U i).left) (fun i => (j i).left) cover).pullback₁ x.left

/-- Each test-cover piece retains the base. -/
def testPiece (X : Over B) (x : X ⟶ P) (i : I) : Over B :=
  Over.mk ((testCover U j cover X x).f i ≫ X.hom)

def testInclusion (X : Over B) (x : X ⟶ P) (i : I) : testPiece U j cover X x i ⟶ X :=
  Over.homMk ((testCover U j cover X x).f i) rfl

/-- The whole pullback piece maps to its regular open. -/
def testToOpen (X : Over B) (x : X ⟶ P) (i : I) : testPiece U j cover X x i ⟶ U i :=
  Over.homMk (pullback.snd x.left (j i).left) (by
    change pullback.snd x.left (j i).left ≫ (U i).hom =
      pullback.fst x.left (j i).left ≫ X.hom
    rw [← (j i).w,← Category.assoc,← pullback.condition,Category.assoc,x.w])

theorem testToOpen_fac (X : Over B) (x : X ⟶ P) (i : I) :
    testToOpen U j cover X x i ≫ j i = testInclusion U j cover X x i ≫ x :=
  Over.OverMorphism.ext pullback.condition.symm

include compat

/-- Every Scheme test: on its pullback cover the whole morphism is the old local map. -/
theorem glue_testCover (X : Over B) (x : X ⟶ P) (i : I) :
    testInclusion U j cover X x i ≫ x ≫ glue U j f cover compat =
      testToOpen U j cover X x i ≫ f i := by
  rw [← Category.assoc,← testToOpen_fac,Category.assoc,inclusion_glue]

end LocalDensityMass.GraphChartMorphismDescent
