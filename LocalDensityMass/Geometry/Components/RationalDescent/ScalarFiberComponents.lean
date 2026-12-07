import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroupFunctoriality

/-! Scalar automorphisms of geometric pullbacks and their component
permutations. The scalar map fixes the base, with no component or
field-change certificate. Semilinear component group laws are separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace LocalDensityMass
universe u

/-- Schematic maps descend to the topological component quotient. -/
def schemeComponentMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ConnectedComponents X → ConnectedComponents Y :=
  Quotient.lift (fun x => ConnectedComponents.mk (f x)) (by
    intro x y h
    exact ComponentPointGroup.componentClass_map f (ConnectedComponents.coe_eq_coe.mpr h))

theorem schemeComponentMap_mk {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    schemeComponentMap f (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) := rfl

/-- Genuine scheme isomorphisms give true component permutations. -/
def schemeComponentEquiv {X Y : Scheme.{u}} (e : X ≅ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := schemeComponentMap e.hom
  invFun := schemeComponentMap e.inv
  left_inv c := by
    refine Quotient.inductionOn c ?_
    intro x
    change ConnectedComponents.mk (e.inv (e.hom x)) = ConnectedComponents.mk x
    exact congrArg ConnectedComponents.mk (congrArg (fun f : X ⟶ X => f x) e.hom_inv_id)
  right_inv c := by
    refine Quotient.inductionOn c ?_
    intro x
    change ConnectedComponents.mk (e.hom (e.inv x)) = ConnectedComponents.mk x
    exact congrArg ConnectedComponents.mk (congrArg (fun f : Y ⟶ Y => f x) e.inv_hom_id)

/-- Comparison diagrams descend to their component diagrams. -/
theorem schemeComponentEquiv_natural {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : X ≅ X) (e' : Y ≅ Y) (h : e.hom ≫ f = f ≫ e'.hom)
    (c : ConnectedComponents X) :
    schemeComponentMap f (schemeComponentEquiv e c) =
      schemeComponentEquiv e' (schemeComponentMap f c) := by
  refine Quotient.inductionOn c ?_
  intro x
  change ConnectedComponents.mk (f (e.hom x)) = ConnectedComponents.mk (e'.hom (f x))
  exact congrArg ConnectedComponents.mk (congrArg (fun g : X ⟶ Y => g x) h)

namespace ScalarFiber
variable {B T : Scheme.{u}} (d : T ⟶ B) (X : Over B)

/-- Scalar change on same fibre, preserving entire first projection. -/
def map (e : T ≅ T) (he : e.hom ≫ d = d) : pullback X.hom d ⟶ pullback X.hom d :=
  pullback.map X.hom d X.hom d (𝟙 _) e.hom (𝟙 _)
    (by simp) (by simpa using he.symm)

theorem map_fst (e : T ≅ T) (he : e.hom ≫ d = d) :
    map d X e he ≫ pullback.fst X.hom d = pullback.fst X.hom d := by
  simp [map]

theorem map_snd (e : T ≅ T) (he : e.hom ≫ d = d) :
    map d X e he ≫ pullback.snd X.hom d = pullback.snd X.hom d ≫ e.hom := by
  simp [map]

/-- The scalar-change map is invertible, by the pullback diagram. -/
def iso (e : T ≅ T) (he : e.hom ≫ d = d) : pullback X.hom d ≅ pullback X.hom d := by
  let f := map d X e he
  letI : IsIso f := by
    dsimp [f, map]
    infer_instance
  exact asIso f

theorem iso_hom (e : T ≅ T) (he : e.hom ≫ d = d) :
    (iso d X e he).hom = map d X e he := rfl

/-- The geometric component permutation is constructed from same fibre iso. -/
def components (e : T ≅ T) (he : e.hom ≫ d = d) :
    ConnectedComponents (pullback X.hom d : Scheme) ≃ ConnectedComponents (pullback X.hom d : Scheme) :=
  schemeComponentEquiv (iso d X e he)

theorem components_mk (e : T ≅ T) (he : e.hom ≫ d = d) (x : (pullback X.hom d : Scheme)) :
    components d X e he (ConnectedComponents.mk x) = ConnectedComponents.mk (map d X e he x) := rfl

/-- Schematic maps between base-tests commute with scalar change. -/
theorem map_natural {Y : Over B} (f : X ⟶ Y) (e : T ≅ T) (he : e.hom ≫ d = d) :
    map d X e he ≫ ((Over.pullback d).map f).left =
      ((Over.pullback d).map f).left ≫ map d Y e he := by
  apply pullback.hom_ext <;> simp [map, Over.pullback_map_left, Category.assoc]

end ScalarFiber
end LocalDensityMass
