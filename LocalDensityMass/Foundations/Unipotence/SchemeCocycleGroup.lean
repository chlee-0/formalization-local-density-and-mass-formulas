import LocalDensityMass.Foundations.Unipotence.SchemeCocycleGroupPoints
import LocalDensityMass.Geometry.Smoothening.ProductGroupSchemesBasic

/-! Represented group on the same H x Ga, with both projections.
This is the cocycle law, not a product group-law splitting. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.SchemeCocycleGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance schemeGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] [IsCommMonObj H]
  (c : H ⊗ H ⟶ AdditiveGroupScheme.object k) (hc : SchemeAdditiveCocycle.Normalized c)

def pointMap {X Y : Over (NaiveOrthogonal.Base (A := k))} (a : Y ⟶ X) :
    letI : CommGroup (Point c X) := Point.group c hc
    letI : CommGroup (Point c Y) := Point.group c hc
    Point c X →* Point c Y := by
  letI : CommGroup (Point c X) := Point.group c hc
  letI : CommGroup (Point c Y) := Point.group c hc
  exact { toFun p := ⟨a ≫ p.first,a ≫ p.second⟩
          map_one' := by
            apply Point.ext
            · change a ≫ (1 : X ⟶ H) = 1
              exact MonObj.comp_one _
            · change a ≫ (1 : X ⟶ AdditiveGroupScheme.object k) = 1
              exact MonObj.comp_one _
          map_mul' p q := by
            apply Point.ext
            · exact MonObj.comp_mul _ _ _
            · change a ≫ (p.second*q.second*SchemeAdditiveCocycle.value c p.first q.first) = _
              rw [MonObj.comp_mul,MonObj.comp_mul,SchemeAdditiveCocycle.value_comp]
              rfl }

def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := by
    letI : CommGroup (Point c X.unop) := Point.group c hc
    exact GrpCat.of (Point c X.unop)
  map {X Y} a := by
    letI : CommGroup (Point c X.unop) := Point.group c hc
    letI : CommGroup (Point c Y.unop) := Point.group c hc
    exact GrpCat.ofHom (pointMap c hc a.unop)
  map_id X := by
    letI : CommGroup (Point c X.unop) := Point.group c hc
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    apply Point.ext <;> exact Category.id_comp _
  map_comp {X Y Z} a b := by
    letI : CommGroup (Point c X.unop) := Point.group c hc
    letI : CommGroup (Point c Y.unop) := Point.group c hc
    letI : CommGroup (Point c Z.unop) := Point.group c hc
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    apply Point.ext <;> exact Category.assoc _ _ _

def represented : (pointPresheaf c hc ⋙ forget GrpCat).RepresentableBy
    (H ⊗ AdditiveGroupScheme.object k) where
  homEquiv {X} :=
    { toFun p := ⟨p ≫ fst _ _,p ≫ snd _ _⟩
      invFun p := lift p.first p.second
      left_inv p := by apply CartesianMonoidalCategory.hom_ext <;> simp only [lift_fst,lift_snd]
      right_inv p := by apply Point.ext <;> simp only [lift_fst,lift_snd] }
  homEquiv_comp a p := by apply Point.ext <;> exact Category.assoc _ _ _

def groupObject : GrpObj (H ⊗ AdditiveGroupScheme.object k) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf c hc) (represented c hc)

def pointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
    letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
    letI : CommGroup (Point c X) := Point.group c hc
    (X ⟶ H ⊗ AdditiveGroupScheme.object k) ≃* Point c X := by
  letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
  letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
  letI : CommGroup (Point c X) := Point.group c hc
  exact { toEquiv := (represented c hc).homEquiv
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf c hc)
            (represented c hc)).hom.app (op X)).hom.map_mul }

theorem one_coordinates (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
    letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
    (1 : X ⟶ H ⊗ AdditiveGroupScheme.object k) ≫ fst _ _ = 1 ∧
      (1 : X ⟶ H ⊗ AdditiveGroupScheme.object k) ≫ snd _ _ = 1 := by
  letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
  letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
  letI : CommGroup (Point c X) := Point.group c hc
  have h := (pointsMulEquiv c hc X).map_one
  exact ⟨congrArg Point.first h,congrArg Point.second h⟩

theorem mul_coordinates (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ H ⊗ AdditiveGroupScheme.object k) :
    letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
    letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
    (p*q) ≫ fst _ _ = (p ≫ fst _ _)*(q ≫ fst _ _) ∧
      (p*q) ≫ snd _ _ = (p ≫ snd _ _)*(q ≫ snd _ _)*
        SchemeAdditiveCocycle.value c (p ≫ fst _ _) (q ≫ fst _ _) := by
  letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
  letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
  letI : CommGroup (Point c X) := Point.group c hc
  have h := (pointsMulEquiv c hc X).map_mul p q
  exact ⟨congrArg Point.first h,congrArg Point.second h⟩

theorem isCommMonObj :
    letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
    letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
    IsCommMonObj (H ⊗ AdditiveGroupScheme.object k) := by
  letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
  letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  letI : CommGroup (Point c X) := Point.group c hc
  refine ⟨⟨?_⟩⟩
  intro p q
  apply (pointsMulEquiv c hc X).injective
  rw [map_mul,map_mul]
  exact mul_comm _ _

/-- Both unit and multiplication diagrams use the cocycle group. -/
theorem projection_isMonHom :
    letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
    letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
    IsMonHom (fst H (AdditiveGroupScheme.object k)) := by
  letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
  letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
  apply ProductGroup.isMonHom_of_points
  · intro X; exact (one_coordinates c hc X).1
  · intro X p q; exact (mul_coordinates c hc X p q).1
end LocalDensityMass.SchemeCocycleGroup
