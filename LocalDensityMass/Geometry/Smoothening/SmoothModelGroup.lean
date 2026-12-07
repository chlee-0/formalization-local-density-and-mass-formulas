import LocalDensityMass.Geometry.Smoothening.SmoothModelInterface
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! Group structure derived from the eq2a universal property.
Every model result remains conditional on SmoothLiftInterface. No model exists
by virtue of the constructions in this file. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Limits
namespace LocalDensityMass.NaiveOrthogonal
universe u
variable {A : Type u} [CommRing A] {n : ℕ}
attribute [local instance] Over.cartesianMonoidalCategory

/-- The smooth finite-type test objects of source eq2a. -/
def smoothTest : ObjectProperty (Over (Base (A := A))) :=
  fun X => Smooth X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

instance smoothTest_isMonoidal : (smoothTest (A := A)).IsMonoidal where
  prop_unit := by
    change Smooth (𝟙 _) ∧ LocallyOfFiniteType (𝟙 _) ∧ QuasiCompact (𝟙 _)
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  prop_tensor X Y hX hY := by
    rcases hX with ⟨hsX, hfX, hqX⟩
    rcases hY with ⟨hsY, hfY, hqY⟩
    letI := hsX; letI := hfX; letI := hqX
    letI := hsY; letI := hfY; letI := hqY
    change Smooth (pullback.fst X.hom Y.hom ≫ X.hom) ∧
      LocallyOfFiniteType (pullback.fst X.hom Y.hom ≫ X.hom) ∧
      QuasiCompact (pullback.fst X.hom Y.hom ≫ X.hom)
    exact ⟨inferInstance, inferInstance, inferInstance⟩

abbrev SmoothTest := (smoothTest (A := A)).FullSubcategory

/-- Pullback products and the base are the genuine products of the smooth tests. -/
instance smoothTest_cartesian : CartesianMonoidalCategory (SmoothTest (A := A)) where
  toSemiCartesianMonoidalCategory :=
    { toMonoidalCategory := inferInstanceAs (MonoidalCategory (SmoothTest (A := A)))
      isTerminalTensorUnit := .ofUniqueHom (fun X => ObjectProperty.homMk (toUnit X.obj))
        (fun _ _ => by apply ObjectProperty.hom_ext; apply toUnit_unique)
      fst X Y := ObjectProperty.homMk (fst X.obj Y.obj)
      snd X Y := ObjectProperty.homMk (snd X.obj Y.obj)
      fst_def X Y := by apply ObjectProperty.hom_ext; exact fst_def X.obj Y.obj
      snd_def X Y := by apply ObjectProperty.hom_ext; exact snd_def X.obj Y.obj }
  tensorProductIsBinaryProduct X Y :=
    BinaryFan.IsLimit.mk _ (fun f g => ObjectProperty.homMk (CategoryTheory.CartesianMonoidalCategory.lift f.hom g.hom))
      (by intro T f g; apply ObjectProperty.hom_ext; exact lift_fst f.hom g.hom)
      (by intro T f g; apply ObjectProperty.hom_ext; exact lift_snd f.hom g.hom)
      (by aesop_cat)

variable {H : Matrix (Fin n) (Fin n) A}
variable (G : SmoothLiftInterface H)

def SmoothLiftInterface.testObject : SmoothTest (A := A) :=
  ⟨Over.mk G.structureMap, G.smooth, G.locallyOfFiniteType, G.quasiCompact⟩

def SmoothLiftInterface.comparisonOver :
    Over.mk G.structureMap ⟶ Over.mk (projection H) :=
  Over.homMk G.comparison G.comparison_over

/-- Eq2a supplies unique lifts of morphisms in the smooth test category. -/
theorem SmoothLiftInterface.existsUnique_liftOver (X : SmoothTest (A := A))
    (f : X.obj ⟶ Over.mk (projection H)) :
    ∃! g : X ⟶ G.testObject, g.hom ≫ G.comparisonOver = f := by
  obtain ⟨g, hg, huniq⟩ := G.lift_unique X.obj.left X.obj.hom
    X.property.1 X.property.2.1 X.property.2.2 f.left f.w
  refine ⟨ObjectProperty.homMk (Over.homMk g hg.2), ?_, ?_⟩
  · apply Over.OverMorphism.ext
    exact hg.1
  · intro h hh
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply huniq h.hom.left
    exact ⟨congrArg (fun k => k.left) hh, h.hom.w⟩

def SmoothLiftInterface.liftOver (X : SmoothTest (A := A))
    (f : X.obj ⟶ Over.mk (projection H)) : X ⟶ G.testObject :=
  Classical.choose (G.existsUnique_liftOver X f)

@[simp] theorem SmoothLiftInterface.liftOver_comp (X : SmoothTest (A := A))
    (f : X.obj ⟶ Over.mk (projection H)) :
    (G.liftOver X f).hom ≫ G.comparisonOver = f :=
  (Classical.choose_spec (G.existsUnique_liftOver X f)).1

theorem SmoothLiftInterface.comparison_injective (X : SmoothTest (A := A)) :
    Function.Injective (fun g : X ⟶ G.testObject => g.hom ≫ G.comparisonOver) := by
  intro g h hh
  obtain ⟨k, _, hk⟩ := G.existsUnique_liftOver X (g.hom ≫ G.comparisonOver)
  exact (hk g rfl).trans (hk h hh.symm).symm

/-- The source eq2a bijection, restricted only to its stated smooth tests. -/
def SmoothLiftInterface.overHomEquiv (X : SmoothTest (A := A)) :
    (X ⟶ G.testObject) ≃ (X.obj ⟶ Over.mk (projection H)) where
  toFun g := g.hom ≫ G.comparisonOver
  invFun := G.liftOver X
  left_inv g := G.comparison_injective X (G.liftOver_comp X (g.hom ≫ G.comparisonOver))
  right_inv f := G.liftOver_comp X f

def smoothPointPresheaf (H : Matrix (Fin n) (Fin n) A) := (smoothTest (A := A)).ι.op ⋙ pointPresheaf H

/-- Conditional representation: eq2a derives all bijections and naturality. -/
def SmoothLiftInterface.represented :
    (smoothPointPresheaf H ⋙ forget GrpCat).RepresentableBy G.testObject where
  homEquiv {X} := (G.overHomEquiv X).trans (schemeRepresented H).homEquiv
  homEquiv_comp f g := by
    exact (congrArg (fun z => (schemeRepresented H).homEquiv z)
      (Category.assoc f.hom g.hom G.comparisonOver)).trans
        ((schemeRepresented H).homEquiv_comp f.hom (g.hom ≫ G.comparisonOver))

/-- The model's genuine group structure in the smooth-test category, conditional on eq2a. -/
def SmoothLiftInterface.testGroupObject : GrpObj G.testObject :=
  GrpObj.ofRepresentableBy _ (smoothPointPresheaf H) G.represented

/-- Its genuine group scheme structure over A, with no additional group-law premise. -/
def SmoothLiftInterface.groupObject : GrpObj (Over.mk G.structureMap) := by
  letI := G.testGroupObject
  exact Functor.grpObjObj (F := (smoothTest (A := A)).ι) (G := G.testObject)

open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-- On every smooth finite-type test, eq2a is the matrix group equivalence. -/
def SmoothLiftInterface.testPointsMulEquiv (X : SmoothTest (A := A)) :
    letI := G.testGroupObject
    (X ⟶ G.testObject) ≃* Point H (globalRing X.obj) := by
  letI := G.testGroupObject
  exact
    { toEquiv := G.represented.homEquiv
      map_mul' :=
        ((yonedaGrpObjIsoOfRepresentableBy _ (smoothPointPresheaf H)
          G.represented).hom.app (op X)).hom.map_mul }

/-- The ambient model points inherit the same literal group law through inclusion. -/
def SmoothLiftInterface.pointsMulEquiv (X : SmoothTest (A := A)) :
    letI := G.groupObject
    (X.obj ⟶ Over.mk G.structureMap) ≃* Point H (globalRing X.obj) := by
  letI := G.testGroupObject
  letI := G.groupObject
  exact (Functor.FullyFaithful.homMulEquiv
    (F := (smoothTest (A := A)).ι)
    (ObjectProperty.fullyFaithfulι (smoothTest (A := A)))
    (X := X) (M := G.testObject)).symm.trans (G.testPointsMulEquiv X)

@[simp] theorem SmoothLiftInterface.pointsMulEquiv_eq (X : SmoothTest (A := A))
    (f : X.obj ⟶ Over.mk G.structureMap) :
    G.pointsMulEquiv X f = (schemeRepresented H).homEquiv (f ≫ G.comparisonOver) := rfl

/-- Comparison is a group equivalence on precisely the source eq2a test schemes. -/
def SmoothLiftInterface.comparisonPointsMulEquiv (X : SmoothTest (A := A)) :
    letI := G.groupObject
    letI := LocalDensityMass.NaiveOrthogonal.groupObject H
    (X.obj ⟶ Over.mk G.structureMap) ≃* (X.obj ⟶ Over.mk (projection H)) := by
  letI := G.groupObject
  letI := LocalDensityMass.NaiveOrthogonal.groupObject H
  exact (G.pointsMulEquiv X).trans (schemePointsMulEquiv H X.obj).symm

@[simp] theorem SmoothLiftInterface.comparisonPointsMulEquiv_eq
    (X : SmoothTest (A := A)) (f : X.obj ⟶ Over.mk G.structureMap) :
    G.comparisonPointsMulEquiv X f = f ≫ G.comparisonOver := by
  change (schemeRepresented H).homEquiv.symm
    ((schemeRepresented H).homEquiv (f ≫ G.comparisonOver)) = _
  exact Equiv.symm_apply_apply _ _

/-- No group-compatibility assumption is added: it follows from eq2a. -/
theorem SmoothLiftInterface.comparison_isMonHom :
    letI := G.groupObject
    letI := LocalDensityMass.NaiveOrthogonal.groupObject H
    IsMonHom G.comparisonOver := by
  letI := G.groupObject
  letI := LocalDensityMass.NaiveOrthogonal.groupObject H
  constructor
  · have h := (G.comparisonPointsMulEquiv (𝟙_ (SmoothTest (A := A)))).map_one
    simp only [G.comparisonPointsMulEquiv_eq, Hom.one_def] at h
    change (toUnit (𝟙_ (Over (Base (A := A)))) ≫ η) ≫ G.comparisonOver =
      toUnit (𝟙_ (Over (Base (A := A)))) ≫ η at h
    simpa only [toUnit_unit, Category.id_comp] using h
  · let p : (G.testObject ⊗ G.testObject).obj ⟶ Over.mk G.structureMap :=
      fst (Over.mk G.structureMap) (Over.mk G.structureMap)
    let q : (G.testObject ⊗ G.testObject).obj ⟶ Over.mk G.structureMap :=
      snd (Over.mk G.structureMap) (Over.mk G.structureMap)
    have h := (G.comparisonPointsMulEquiv (G.testObject ⊗ G.testObject)).map_mul p q
    simp only [G.comparisonPointsMulEquiv_eq] at h
    change (fst (Over.mk G.structureMap) (Over.mk G.structureMap) *
        snd (Over.mk G.structureMap) (Over.mk G.structureMap)) ≫ G.comparisonOver =
      (fst (Over.mk G.structureMap) (Over.mk G.structureMap) ≫ G.comparisonOver) *
        (snd (Over.mk G.structureMap) (Over.mk G.structureMap) ≫ G.comparisonOver) at h
    simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp,
      lift_fst_comp_snd_comp] using h

/-- The same derived comparison preserves the inverse morphisms. -/
theorem SmoothLiftInterface.comparison_inv :
    letI := G.groupObject
    letI := LocalDensityMass.NaiveOrthogonal.groupObject H
    GrpObj.inv ≫ G.comparisonOver = G.comparisonOver ≫ GrpObj.inv := by
  letI := G.groupObject
  letI := LocalDensityMass.NaiveOrthogonal.groupObject H
  letI := G.comparison_isMonHom
  exact GrpObj.inv_hom G.comparisonOver

end LocalDensityMass.NaiveOrthogonal
