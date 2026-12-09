import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The unit pullback represents the all-scheme group kernel.
The whole morphism is retained. No point-surjectivity premise is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GroupSchemeKernel
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  (f : G ⟶ H) [IsMonHom f]

def object : Over (NaiveOrthogonal.Base (A := k)) := pullback f η[H]
def inclusion : object f ⟶ G := pullback.fst f η[H]
def baseProjection : object f ⟶ 𝟙_ _ := pullback.snd f η[H]

def pointHom (X : Over (NaiveOrthogonal.Base (A := k))) : (X ⟶ G) →* (X ⟶ H) where
  toFun p := p ≫ f
  map_one' := MonObj.one_comp _
  map_mul' p q := MonObj.mul_comp p q _

omit [GrpObj G] [IsMonHom f] in
/-- The entire canonical inclusion has identity composite. -/
theorem inclusion_identity : inclusion f ≫ f = 1 := by
  change pullback.fst f η[H] ≫ f = 1
  rw [pullback.condition, Hom.one_def]
  congr 1
  exact Subsingleton.elim _ _

/-- Every identity-valued test point has a unique true pullback lift. -/
def pointsEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ object f) ≃ (pointHom f X).ker where
  toFun p := ⟨p ≫ inclusion f, by
    change (p ≫ inclusion f) ≫ f = 1
    rw [Category.assoc, inclusion_identity, MonObj.comp_one]⟩
  invFun p := pullback.lift p.val (toUnit X) (by
    rw [show p.val ≫ f = 1 from p.property, Hom.one_def])
  left_inv p := by
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, inclusion] <;> rfl
    · exact Subsingleton.elim _ _
  right_inv p := Subtype.ext (pullback.lift_fst _ _ _)

/-- True group-valued kernel presheaf on every scheme, not only affine tests. -/
def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (pointHom f X.unop).ker
  map h := GrpCat.ofHom {
    toFun p := ⟨h.unop ≫ p.val, by
      change (h.unop ≫ p.val) ≫ f = 1
      rw [Category.assoc, show p.val ≫ f = 1 from p.property, MonObj.comp_one]⟩
    map_one' := Subtype.ext (MonObj.comp_one _)
    map_mul' p q := Subtype.ext (MonObj.comp_mul _ _ _) }
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    exact Subtype.ext (Category.id_comp _)
  map_comp h j := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    exact Subtype.ext (Category.assoc _ _ _)

def represented : (pointPresheaf f ⋙ forget GrpCat).RepresentableBy (object f) where
  homEquiv {X} := pointsEquiv f X
  homEquiv_comp _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Group structure of the scheme unit fibre. -/
def groupObject : GrpObj (object f) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf f) (represented f)

/-- All-test group law agrees with the subgroup kernel law. -/
def pointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := groupObject f
    (X ⟶ object f) ≃* (pointHom f X).ker := by
  letI := groupObject f
  exact { toEquiv := pointsEquiv f X
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf f)
            (represented f)).hom.app (op X)).hom.map_mul }

/-- True whole inclusion point map is postcomposition. -/
def inclusionPointHom (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := groupObject f
    (X ⟶ object f) →* (X ⟶ G) := by
  letI := groupObject f
  exact (pointHom f X).ker.subtype.comp (pointsMulEquiv f X).toMonoidHom

@[simp] theorem inclusionPointHom_apply (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ object f) : inclusionPointHom f X p = p ≫ inclusion f := rfl

/-- Both inclusion group diagrams follow from the represented kernel. -/
theorem inclusion_isMonHom :
    letI := groupObject f
    IsMonHom (inclusion f) := by
  letI := groupObject f
  constructor
  · rw [MonObj.one_eq_one, MonObj.one_eq_one]
    exact (inclusionPointHom f (𝟙_ _)).map_one
  · rw [MonObj.mul_eq_mul]
    have h := (inclusionPointHom f (object f ⊗ object f)).map_mul (fst _ _) (snd _ _)
    change (fst (object f) (object f) * snd (object f) (object f)) ≫ inclusion f = _ at h
    change (fst (object f) (object f) * snd (object f) (object f)) ≫ inclusion f =
      (inclusion f ⊗ₘ inclusion f) ≫ μ
    rw [h]
    change (fst (object f) (object f) ≫ inclusion f) *
      (snd (object f) (object f) ≫ inclusion f) = _
    rw [MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]

/-- Normality of the exact point kernel on every scheme test. -/
theorem pointKernel_normal (X : Over (NaiveOrthogonal.Base (A := k))) :
    (pointHom f X).ker.Normal := inferInstance

omit [GrpObj G] [IsMonHom f] in
/-- Both underlying scheme projections form the true unit pullback. -/
theorem scheme_isPullback : IsPullback (inclusion f).left (baseProjection f).left f.left η[H].left :=
  (IsPullback.of_hasPullback f η[H]).map (Over.forget _)

omit [GrpObj G] [IsMonHom f] in
/-- Morphism Flat transfers to the whole kernel projection. -/
theorem projection_flat (h : Flat f.left) : Flat (object f).hom := by
  have ht : Flat (baseProjection f).left :=
    MorphismProperty.of_isPullback (P := @Flat) (scheme_isPullback f) h
  letI := ht
  have he : (baseProjection f).left ≫ (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))).hom =
      (object f).hom := by simpa using (baseProjection f).w
  haveI : Flat (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))).hom := by
    change Flat (𝟙 (NaiveOrthogonal.Base (A := k)))
    infer_instance
  rw [← he]
  infer_instance

omit [GrpObj G] [IsMonHom f] in
/-- The unit of the target is a closed immersion over the field. -/
theorem unit_closed : IsClosedImmersion η[H].left := by
  letI : Subsingleton (NaiveOrthogonal.Base (A := k)) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  exact isClosedImmersion_of_comp_eq_id (Y := NaiveOrthogonal.Base (A := k))
    H.hom η[H].left η[H].w

omit [GrpObj G] [IsMonHom f] in
/-- Same kernel is a closed subgroup of the source. -/
theorem inclusion_closed : IsClosedImmersion (inclusion f).left := by
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (scheme_isPullback f).flip
    (unit_closed (H := H))

omit [GrpObj G] [IsMonHom f] in
/-- Affine finite-type whole kernel, without smooth/reduced kernel claims. -/
theorem geometry [IsAffine G.left] [LocallyOfFiniteType G.hom] :
    IsAffine (object f).left ∧ LocallyOfFiniteType (object f).hom := by
  letI := inclusion_closed f
  haveI : IsAffine (object f).left := isAffine_of_isAffineHom (inclusion f).left
  haveI : LocallyOfFiniteType ((inclusion f).left ≫ G.hom) := inferInstance
  have he : (inclusion f).left ≫ G.hom = (object f).hom := (inclusion f).w
  exact ⟨inferInstance, he ▸ inferInstance⟩
end LocalDensityMass.GroupSchemeKernel
