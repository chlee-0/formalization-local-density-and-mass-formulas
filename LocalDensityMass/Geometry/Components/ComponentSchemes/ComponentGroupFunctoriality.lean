import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentPointGroup

/-! Same-field functoriality of the geometric component group.
The schematic map itself preserves component equality. No component-map or
field-extension certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.ComponentPointGroup
universe u
variable {K : Type u} [Field K]
attribute [local instance] Over.cartesianMonoidalCategory
variable {G H J : Over (Spec (CommRingCat.of K))} [GrpObj G] [GrpObj H] [GrpObj J]

/-- Postcomposition on geometric field points. -/
def pointsMap (f : G ⟶ H) [IsMonHom f] : Points G →* Points H where
  toFun p := p ≫ f
  map_one' := by simp [Hom.one_def]
  map_mul' p q := MonObj.mul_comp p q f

/-- A genuine schematic group morphism descends through the proved congruence. -/
def map (f : G ⟶ H) [IsMonHom f] : Group G →* Group H :=
  (congruence G).lift ((projection H).comp (pointsMap f)) (by
    intro p q h
    apply (projection_eq_iff H _ _).mpr
    exact componentClass_map f.left h)

/-- Every field-point class is sent by postcomposition. -/
theorem map_projection (f : G ⟶ H) [IsMonHom f] (p : Points G) :
    map f (projection G p) = projection H (p ≫ f) := rfl

/-- The quotient map preserves the topological component class. -/
theorem classes_map_projection (f : G ⟶ H) [IsMonHom f] (p : Points G) :
    classes H (map f (projection G p)) =
      ConnectedComponents.mk (f.left (p.left (IsLocalRing.closedPoint K))) := rfl

/-- Identity maps give the identity on the same quotient. -/
theorem map_id : map (𝟙 G) = MonoidHom.id (Group G) := by
  apply MonoidHom.ext
  intro c
  refine Quotient.inductionOn c ?_
  intro p
  change map (𝟙 G) (projection G p) = projection G p
  simp only [map_projection, Category.comp_id]

/-- Schematic composition gives component-group composition. -/
theorem map_comp (f : G ⟶ H) (g : H ⟶ J) [IsMonHom f] [IsMonHom g] :
    map (f ≫ g) = (map g).comp (map f) := by
  apply MonoidHom.ext
  intro c
  refine Quotient.inductionOn c ?_
  intro p
  change map (f ≫ g) (projection G p) = map g (map f (projection G p))
  simp only [map_projection, Category.assoc]

/-- Genuine group-scheme isomorphisms induce true component-group equivalences. -/
def isoEquiv (e : G ≅ H) [IsMonHom e.hom] [IsMonHom e.inv] : Group G ≃* Group H where
  toFun := map e.hom
  invFun := map e.inv
  left_inv c := by
    refine Quotient.inductionOn c ?_
    intro p
    change map e.inv (map e.hom (projection G p)) = projection G p
    simp only [map_projection, Category.assoc, e.hom_inv_id, Category.comp_id]
  right_inv c := by
    refine Quotient.inductionOn c ?_
    intro p
    change map e.hom (map e.inv (projection H p)) = projection H p
    simp only [map_projection, Category.assoc, e.inv_hom_id, Category.comp_id]
  map_mul' := (map e.hom).map_mul

theorem isoEquiv_projection (e : G ≅ H) [IsMonHom e.hom] [IsMonHom e.inv]
    (p : Points G) : isoEquiv e (projection G p) = projection H (p ≫ e.hom) := rfl

end LocalDensityMass.ComponentPointGroup
