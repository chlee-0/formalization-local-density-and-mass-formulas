import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction

/-! Categorical products of group objects and their entire test-point
families. This uses product universal properties, not a target-group hypothesis. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MonObj MonoidalCategory
universe u v
namespace LocalDensityMass.ProductGroup
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {I : Type} (H : I → C) [∀ i, GrpObj (H i)] [HasProduct H]

/-- The point-family group presheaf of the same product factors. -/
def pointPresheaf : Cᵒᵖ ⥤ GrpCat.{v} where
  obj X := GrpCat.of ((i : I) → X.unop ⟶ H i)
  map f := GrpCat.ofHom
    { toFun := fun p i => f.unop ≫ p i
      map_one' := by funext i; exact MonObj.comp_one _
      map_mul' := by intro p q; funext i; exact MonObj.comp_mul _ _ _ }
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    funext i
    exact Category.id_comp _
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    funext i
    exact Category.assoc g.unop f.unop (p i)

/-- Product projection and lift represent every test family. -/
def represented :
    (pointPresheaf H ⋙ forget GrpCat).RepresentableBy (∏ᶜ H) where
  homEquiv {X} := by
    change (X ⟶ ∏ᶜ H) ≃ ((i : I) → X ⟶ H i)
    exact
      { toFun := fun p i => p ≫ Pi.π H i
        invFun := Pi.lift
        left_inv := fun p => Pi.hom_ext _ _ (fun i => by simp)
        right_inv := fun p => by funext i; simp }
  homEquiv_comp f g := by
    funext i
    exact Category.assoc _ _ _

/-- Product group, constructed from the factor groups. -/
def groupObject : GrpObj (∏ᶜ H) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf H) (represented H)

/-- ALL categorical test points recover the true product of factor groups. -/
def pointsMulEquiv (X : C) :
    letI := groupObject H
    (X ⟶ ∏ᶜ H) ≃* ((i : I) → X ⟶ H i) := by
  letI := groupObject H
  exact
    { toEquiv := (represented H).homEquiv
      map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf H)
        (represented H)).hom.app (op X)).hom.map_mul }

/-- Every literal projection coefficient is retained by the point equivalence. -/
theorem pointsMulEquiv_apply (X : C) (p : X ⟶ ∏ᶜ H) (i : I) :
    letI := groupObject H
    pointsMulEquiv H X p i = p ≫ Pi.π H i := rfl

/-- Ordinary all-test unit/product laws reflect to categorical group diagrams. -/
theorem isMonHom_of_points {G K : C} [GrpObj G] [GrpObj K] (f : G ⟶ K)
    (hone : ∀ X : C, (1 : X ⟶ G) ≫ f = 1)
    (hmul : ∀ (X : C) (p q : X ⟶ G), (p * q) ≫ f = (p ≫ f) * (q ≫ f)) :
    IsMonHom f where
  one_hom := by
    have h := hone (𝟙_ C)
    simpa [Hom.one_def] using h
  mul_hom := by
    have h := hmul (G ⊗ G) (CartesianMonoidalCategory.fst G G) (CartesianMonoidalCategory.snd G G)
    rw [Hom.mul_def, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp, Hom.mul_def] at h
    have hl : CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst G G ≫ f) (CartesianMonoidalCategory.snd G G ≫ f) =
        (f ⊗ₘ f) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl] at h
    exact h

/-- Both unit and product diagrams of every product projection. -/
theorem projection_isMonHom (i : I) :
    letI := groupObject H
    IsMonHom (Pi.π H i) := by
  letI := groupObject H
  apply isMonHom_of_points
  · intro X
    exact congrArg (fun p => p i) ((pointsMulEquiv H X).map_one)
  · intro X p q
    exact congrArg (fun a => a i) ((pointsMulEquiv H X).map_mul p q)

end LocalDensityMass.ProductGroup
