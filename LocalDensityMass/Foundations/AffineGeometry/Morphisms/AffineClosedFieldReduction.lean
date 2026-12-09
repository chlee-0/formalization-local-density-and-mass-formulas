import LocalDensityMass.Foundations.FiniteGroups.IntegralCyclicScheme
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupReductionBasic
import LocalDensityMass.Foundations.GroupCentres.GeometricCenterFactor
import LocalDensityMass.Geometry.Smoothening.AffineReducedFieldSmooth
import LocalDensityMass.Foundations.FiniteGroups.FiniteReducedProducts

/-! Same affine nilradical reduction over a closed field, with group and closed inclusion. No finite-base-field instance is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineClosedFieldReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Rational pair evaluations detect the full tensor nilradical. -/
theorem tensor_reduced (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k R] [Algebra.FiniteType k S] [_root_.IsReduced R] [_root_.IsReduced S] :
    _root_.IsReduced (R ⊗[k] S) := by
  constructor
  intro z hz
  apply GeometricCenterFactor.tensor_eq_zero_of_pairs
  intro p q
  exact (hz.map (Algebra.TensorProduct.productMap p q)).eq_zero

variable (G : Over (NaiveOrthogonal.Base (A := k))) [IsAffine G.left] [GrpObj G]
  [LocallyOfFiniteType G.hom]
abbrev object := AffineGroupReduction.object G
abbrev inclusion : object G ⟶ G := AffineGroupReduction.inclusion G
local instance ownReduced : IsReduced (object G).left := AffineGroupReduction.reduced G
local instance ownAffine : IsAffine (object G).left := (AffineGroupReduction.geometry G).1
local instance ownFinite : LocallyOfFiniteType (object G).hom := (AffineGroupReduction.geometry G).2.1
local instance ownClosed : IsClosedImmersion (inclusion G).left := AffineGroupReduction.inclusion_closed G
local instance ownMono : Mono (inclusion G) := AffineGroupReduction.inclusion_mono G

/-- Arbitrary reduced Gamma tests factor through same reduction. -/
def factor {X : Over (NaiveOrthogonal.Base (A := k))}
    [_root_.IsReduced (NaiveOrthogonal.globalRing X)] (p : X ⟶ G) : X ⟶ object G :=
  (NaiveOrthogonal.affineOverHomEquiv (AffineGroupReduction.Ring G) X).symm
    (ReducedCoordinates.factor (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X
      (p ≫ (ComponentAffine.globalIso G).hom)))

theorem factor_inclusion {X : Over (NaiveOrthogonal.Base (A := k))}
    [_root_.IsReduced (NaiveOrthogonal.globalRing X)] (p : X ⟶ G) : factor G p ≫ inclusion G = p := by
  apply (cancel_mono (ComponentAffine.globalIso G).hom).mp
  simp only [inclusion,AffineGroupReduction.inclusion,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X).injective
  rw [ComponentAffine.coordinates_spec_comp]
  change (NaiveOrthogonal.affineOverHomEquiv (AffineGroupReduction.Ring G) X (factor G p)).comp _ = _
  rw [factor,Equiv.apply_symm_apply,ReducedCoordinates.factor_comp]

/-- The universal reduced product, before any group structure on reduction. -/
theorem product_reduced : IsReduced (object G ⊗ object G).left := by
  let Q := AffineGroupReduction.Ring G
  letI : _root_.IsReduced Q := ReducedAffineGroup.ringReduced _
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) := ComponentAffine.globalFiniteType G
  letI : Algebra.FiniteType k Q := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  letI : _root_.IsReduced (Q ⊗[k] Q) := tensor_reduced Q Q
  let e := FiniteReducedProduct.tensorSpecIso k Q Q
  letI : IsReduced (AffineEtaleReduction.affine (A := k) (Q ⊗[k] Q)).left := inferInstanceAs (IsReduced (Spec _))
  exact isReduced_of_isOpenImmersion e.inv.left

local instance ownProductReduced : IsReduced (object G ⊗ object G).left := product_reduced G

/-- Whole multiplication lift, without a reducedness premise on tests. -/
def multiplicationLift : object G ⊗ object G ⟶ object G := factor G ((inclusion G ⊗ₘ inclusion G) ≫ μ[G])
theorem multiplicationLift_triangle : multiplicationLift G ≫ inclusion G = (inclusion G ⊗ₘ inclusion G) ≫ μ[G] := factor_inclusion G _
def inverseLift : object G ⟶ object G := factor G (inclusion G ≫ GrpObj.inv)
theorem inverseLift_triangle : inverseLift G ≫ inclusion G = inclusion G ≫ GrpObj.inv := factor_inclusion G _
local instance baseReduced : IsReduced (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))).left :=
  inferInstanceAs (IsReduced (Spec (CommRingCat.of k)))
def unitLift : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ object G := factor G η[G]
theorem unitLift_triangle : unitLift G ≫ inclusion G = η[G] := factor_inclusion G _

/-- Factorization range is a subgroup on every scheme, not only reduced tests. -/
def points (X : Over (NaiveOrthogonal.Base (A := k))) : Subgroup (X ⟶ G) where
  carrier := {p | ∃ q : X ⟶ object G, q ≫ inclusion G = p}
  one_mem' := ⟨toUnit X ≫ unitLift G,by rw [Category.assoc,unitLift_triangle]; rfl⟩
  mul_mem' := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨CartesianMonoidalCategory.lift a b ≫ multiplicationLift G,?_⟩
    rw [Category.assoc,multiplicationLift_triangle]
    change CartesianMonoidalCategory.lift a b ≫ ((inclusion G ⊗ₘ inclusion G) ≫ μ[G]) = _
    have ht : CartesianMonoidalCategory.lift a b ≫ (inclusion G ⊗ₘ inclusion G) =
        CartesianMonoidalCategory.lift (a ≫ inclusion G) (b ≫ inclusion G) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc,ht]
    rfl
  inv_mem' := by
    rintro x ⟨a,rfl⟩
    refine ⟨a ≫ inverseLift G,?_⟩
    rw [Category.assoc,inverseLift_triangle,← Category.assoc]
    rfl

def pointsEquiv (X : Over (NaiveOrthogonal.Base (A := k))) : (X ⟶ object G) ≃ points G X where
  toFun p := ⟨p ≫ inclusion G,⟨p,rfl⟩⟩
  invFun p := Classical.choose p.property
  left_inv p := (cancel_mono (inclusion G)).mp (Classical.choose_spec (show ∃ q, q ≫ inclusion G = p ≫ inclusion G from ⟨p,rfl⟩))
  right_inv p := Subtype.ext (Classical.choose_spec p.property)

def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (points G X.unop)
  map h := GrpCat.ofHom {
    toFun p := ⟨h.unop ≫ p.val,by obtain ⟨q,hq⟩ := p.property; exact ⟨h.unop ≫ q,by rw [Category.assoc,hq]⟩⟩
    map_one' := Subtype.ext (MonObj.comp_one _)
    map_mul' p q := Subtype.ext (MonObj.comp_mul _ _ _) }
  map_id X := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro p; exact Subtype.ext (Category.id_comp _)
  map_comp f g := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro p; exact Subtype.ext (Category.assoc _ _ _)

def represented : (pointPresheaf G ⋙ forget GrpCat).RepresentableBy (object G) where
  homEquiv {X} := pointsEquiv G X
  homEquiv_comp _ _ := Subtype.ext (Category.assoc _ _ _)

def groupObject : GrpObj (object G) := GrpObj.ofRepresentableBy _ (pointPresheaf G) (represented G)
local instance ownGroup : GrpObj (object G) := groupObject G

def pointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) : (X ⟶ object G) ≃* points G X where
  toEquiv := pointsEquiv G X
  map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf G) (represented G)).hom.app (op X)).hom.map_mul

def pointHom (X : Over (NaiveOrthogonal.Base (A := k))) : (X ⟶ object G) →* (X ⟶ G) :=
  (points G X).subtype.comp (pointsMulEquiv G X).toMonoidHom

/-- Both whole group diagrams of same reduction inclusion. -/
theorem inclusion_isMonHom : IsMonHom (inclusion G) := by
  apply IntegralCyclicScheme.isMonHom_of_multiplication
  have h := (pointHom G (object G ⊗ object G)).map_mul (fst _ _) (snd _ _)
  change (fst (object G) (object G) * snd (object G) (object G)) ≫ inclusion G =
    (fst (object G) (object G) ≫ inclusion G) * (snd (object G) (object G) ≫ inclusion G) at h
  simp only [Hom.mul_def,lift_fst_snd,Category.id_comp] at h
  exact h

/-- Geometry belongs to the REDUCED group. The whole G may be nonreduced. -/
theorem geometry : IsAffine (object G).left ∧ LocallyOfFiniteType (object G).hom ∧
    IsReduced (object G).left ∧ Smooth (object G).hom :=
  ⟨inferInstance,inferInstance,inferInstance,AffineReducedField.smooth (object G)⟩

end LocalDensityMass.AffineClosedFieldReduction
