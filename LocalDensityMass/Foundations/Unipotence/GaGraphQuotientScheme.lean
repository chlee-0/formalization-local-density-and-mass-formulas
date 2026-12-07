import LocalDensityMass.Foundations.Unipotence.GaGraphPushout
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The explicit scheme map for a pushed-out kernel character. The triangular
isomorphism,whole unit fibre and cover geometry do not assert a bottom group
law or a group splitting. The affine terminal constructs its regular t. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GaGraphQuotientScheme
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance quotientGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H] [GrpObj N]
  (f : E ⟶ H) (t : E ⟶ AdditiveGroupScheme.object k)

def shift : E ⊗ AdditiveGroupScheme.object k ⟶ E ⊗ AdditiveGroupScheme.object k :=
  lift (fst _ _) ((fst _ _ ≫ t)*snd _ _)
def unshift : E ⊗ AdditiveGroupScheme.object k ⟶ E ⊗ AdditiveGroupScheme.object k :=
  lift (fst _ _) ((fst _ _ ≫ t)⁻¹*snd _ _)

theorem shift_fst : shift t ≫ fst E (AdditiveGroupScheme.object k) = fst _ _ := lift_fst _ _
theorem shift_snd : shift t ≫ snd E (AdditiveGroupScheme.object k) = (fst _ _ ≫ t)*snd _ _ := lift_snd _ _
theorem unshift_fst : unshift t ≫ fst E (AdditiveGroupScheme.object k) = fst _ _ := lift_fst _ _
theorem unshift_snd : unshift t ≫ snd E (AdditiveGroupScheme.object k) = (fst _ _ ≫ t)⁻¹*snd _ _ := lift_snd _ _

def triangularIso : E ⊗ AdditiveGroupScheme.object k ≅ E ⊗ AdditiveGroupScheme.object k where
  hom := shift t
  inv := unshift t
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,unshift_fst,shift_fst,Category.id_comp]
    · rw [Category.assoc,unshift_snd,MonObj.comp_mul,GrpObj.comp_inv,
        ← Category.assoc,shift_fst,shift_snd,Category.id_comp]
      exact inv_mul_cancel_left _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,shift_fst,unshift_fst,Category.id_comp]
    · rw [Category.assoc,shift_snd,MonObj.comp_mul,← Category.assoc,
        unshift_fst,unshift_snd,Category.id_comp]
      exact mul_inv_cancel_left _ _

def map : E ⊗ AdditiveGroupScheme.object k ⟶ H ⊗ AdditiveGroupScheme.object k :=
  lift (fst _ _ ≫ f) ((fst _ _ ≫ t)*snd _ _)

theorem map_fst : map f t ≫ fst _ _ = fst _ _ ≫ f := lift_fst _ _
theorem map_snd : map f t ≫ snd _ _ = (fst _ _ ≫ t)*snd _ _ := lift_snd _ _

theorem map_factorization : map f t = (triangularIso t).hom ≫ (f ⊗ₘ 𝟙 (AdditiveGroupScheme.object k)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [map_fst,Category.assoc,tensorHom_fst,← Category.assoc]
    change fst E (AdditiveGroupScheme.object k) ≫ f = (shift t ≫ fst E (AdditiveGroupScheme.object k)) ≫ f
    rw [shift_fst]
  · rw [map_snd,Category.assoc,tensorHom_snd,Category.comp_id]
    exact (shift_snd t).symm

/-- Product affineness over the affine base,including zero rings. -/
theorem product_affine [IsAffine E.left] : IsAffine (E ⊗ AdditiveGroupScheme.object k).left := by
  change IsAffine (pullback E.hom (AdditiveGroupScheme.object k).hom)
  letI : IsAffine (AdditiveGroupScheme.object k).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (AdditiveGroupScheme.Ring k))))
  letI : IsAffine (NaiveOrthogonal.Base (A := k)) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
  letI : IsAffineHom (AdditiveGroupScheme.object k).hom := isAffineHom_of_isAffine _
  letI : IsAffineHom (pullback.fst E.hom (AdditiveGroupScheme.object k).hom) := inferInstance
  exact isAffine_of_isAffineHom (pullback.fst E.hom (AdditiveGroupScheme.object k).hom)

/-- The top cover, not a supplied bottom cover,gives both scheme properties. -/
theorem flat_surjective (hf : Flat f.left) (hs : Surjective f.left) :
    Flat (map f t).left ∧ Surjective (map f t).left := by
  letI : MorphismProperty.RespectsIso (@Flat) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition
      (fun _ _ g (_ : IsIso g) => inferInstance)
  letI : IsIso (triangularIso t).hom.left := inferInstance
  letI : Flat (f ⊗ₘ 𝟙 (AdditiveGroupScheme.object k)).left :=
    FiniteSchemeProductInclusion.tensor_property (@Flat) f (𝟙 _) hf inferInstance
  letI : Surjective (f ⊗ₘ 𝟙 (AdditiveGroupScheme.object k)).left :=
    FiniteSchemeProductInclusion.tensor_property (@Surjective) f (𝟙 _) hs inferInstance
  rw [map_factorization]
  change Flat ((triangularIso t).hom.left ≫ (f ⊗ₘ 𝟙 (AdditiveGroupScheme.object k)).left) ∧
    Surjective ((triangularIso t).hom.left ≫ (f ⊗ₘ 𝟙 (AdditiveGroupScheme.object k)).left)
  exact ⟨inferInstance,inferInstance⟩

variable [IsMonHom f]
  (ht : η[E] ≫ t = η[AdditiveGroupScheme.object k])

include ht in
theorem coordinate_one (X : Over (NaiveOrthogonal.Base (A := k))) : (1 : X ⟶ E) ≫ t = 1 := by
  rw [Hom.one_def,Category.assoc,ht,Hom.one_def]

include ht in
/-- Both Ga inclusions commute as scheme maps. -/
theorem right_triangle : ProductQuotientWittFactor.right (G := E) ≫ map f t =
    ProductQuotientWittFactor.right (G := H) := by
  have hp : ProductQuotientWittFactor.right (k := k) (G := E) ≫ fst _ _ = 1 := lift_fst _ _
  have hs : ProductQuotientWittFactor.right (k := k) (G := E) ≫ snd _ _ = 𝟙 _ := lift_snd _ _
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,map_fst,← Category.assoc,hp,MonObj.one_comp]
    exact (lift_fst 1 (𝟙 _)).symm
  · rw [Category.assoc,map_snd,MonObj.comp_mul,← Category.assoc,hp,hs,coordinate_one t ht,one_mul]
    exact (lift_snd 1 (𝟙 _)).symm

variable (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) f η[H])
  (φ : N ⟶ AdditiveGroupScheme.object k) [IsMonHom φ] (hn : n ≫ t = φ)

include hk hn in
theorem graph_annihilation : GaGraphPushout.graph n φ ≫ map f t = 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,map_fst,← Category.assoc,GaGraphPushout.graph_fst,MonObj.one_comp]
    rw [hk.w,Hom.one_def]
  · rw [Category.assoc,map_snd,MonObj.comp_mul,← Category.assoc,
      GaGraphPushout.graph_fst,hn,GaGraphPushout.graph_snd,mul_inv_cancel,MonObj.one_comp]

include hk hn in
/-- The negative graph is the whole scheme unit fibre of the constructed map. -/
theorem graph_isPullback : IsPullback (GaGraphPushout.graph n φ) (toUnit N) (map f t)
    η[H ⊗ AdditiveGroupScheme.object k] := by
  have hw : GaGraphPushout.graph n φ ≫ map f t = toUnit N ≫ η[H ⊗ AdditiveGroupScheme.object k] := by
    rw [graph_annihilation f t n hk φ hn,Hom.one_def]
  have condition (c : PullbackCone (map f t) η[H ⊗ AdditiveGroupScheme.object k]) :
      c.fst ≫ map f t = 1 := by
    rw [c.condition,Hom.one_def]
    congr 1
    exact Subsingleton.elim _ _
  let l (c : PullbackCone (map f t) η[H ⊗ AdditiveGroupScheme.object k]) : c.pt ⟶ N :=
    hk.lift (c.fst ≫ fst _ _) (toUnit c.pt) (by
      have he := congrArg (fun z => z ≫ fst H (AdditiveGroupScheme.object k)) (condition c)
      have he' : c.fst ≫ fst E (AdditiveGroupScheme.object k) ≫ f = 1 := by
        simpa only [Category.assoc,map_fst,MonObj.one_comp] using he
      rw [Category.assoc,he',Hom.one_def])
  have hl (c) : l c ≫ n = c.fst ≫ fst _ _ := hk.lift_fst _ _ _
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw)
    (PullbackCone.IsLimit.mk hw l ?_ (fun _ => Subsingleton.elim _ _) ?_)
  · intro c
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,GaGraphPushout.graph_fst,hl]
    · rw [Category.assoc,GaGraphPushout.graph_snd,GrpObj.comp_inv]
      have he := congrArg (fun z => z ≫ snd H (AdditiveGroupScheme.object k)) (condition c)
      have hc : (c.fst ≫ fst E (AdditiveGroupScheme.object k) ≫ t) *
          (c.fst ≫ snd E (AdditiveGroupScheme.object k)) = 1 := by
        simpa only [Category.assoc,map_snd,MonObj.comp_mul,MonObj.one_comp] using he
      have hv : l c ≫ φ = c.fst ≫ fst E (AdditiveGroupScheme.object k) ≫ t := by
        rw [← hn,← Category.assoc,hl,Category.assoc]
      rw [hv]
      calc
        _ = (c.fst ≫ fst E (AdditiveGroupScheme.object k) ≫ t)⁻¹ *
          ((c.fst ≫ fst E (AdditiveGroupScheme.object k) ≫ t)*(c.fst ≫ snd E (AdditiveGroupScheme.object k))) := by rw [hc,mul_one]
        _ = _ := inv_mul_cancel_left _ _
  · intro c m hm hu
    apply hk.hom_ext
    · rw [hl]
      have he := congrArg (fun z => z ≫ fst E (AdditiveGroupScheme.object k)) hm
      simpa only [Category.assoc,GaGraphPushout.graph_fst] using he
    · exact Subsingleton.elim _ _
end LocalDensityMass.GaGraphQuotientScheme
