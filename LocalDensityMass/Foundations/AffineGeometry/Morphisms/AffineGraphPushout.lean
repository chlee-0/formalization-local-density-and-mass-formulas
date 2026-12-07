import LocalDensityMass.Foundations.FlatDescent.AffineGroupQuotientDescent
import LocalDensityMass.Foundations.Unipotence.GaGraphPushout
import LocalDensityMass.Foundations.Unipotence.GaGraphQuotientScheme

/-! The graph quotient has the universal property in affine commutative
scheme groups. This is not a pushout claim for arbitrary scheme morphisms. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineGraphPushout
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance pushoutGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {G Y Z : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj Y] [GrpObj Z]
  (u : G ⟶ Z) (v : AdditiveGroupScheme.object k ⟶ Z)

def combine : G ⊗ AdditiveGroupScheme.object k ⟶ Z := (fst _ _ ≫ u)*(snd _ _ ≫ v)

theorem combine_left [IsMonHom v] : ProductQuotientWittFactor.left ≫ combine u v = u := by
  simp only [combine,MonObj.comp_mul,← Category.assoc,ProductQuotientWittFactor.left,lift_fst,lift_snd,
    Category.id_comp,MonObj.one_comp,mul_one]

theorem combine_right [IsMonHom u] : ProductQuotientWittFactor.right ≫ combine u v = v := by
  simp only [combine,MonObj.comp_mul,← Category.assoc,ProductQuotientWittFactor.right,lift_fst,lift_snd,
    Category.id_comp,MonObj.one_comp,one_mul]

theorem combine_isMonHom [IsMonHom u] [IsMonHom v] [IsCommMonObj Z] : IsMonHom (combine u v) := by
  apply ProductGroup.isMonHom_of_points
  · intro X
    simp only [combine,MonObj.comp_mul,← Category.assoc,MonObj.one_comp,one_mul]
  · intro X p r
    simp only [combine,MonObj.comp_mul,← Category.assoc,MonObj.mul_comp]
    exact mul_mul_mul_comm _ _ _ _

variable {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
  (n : N ⟶ G) (φ : N ⟶ AdditiveGroupScheme.object k)

theorem combine_kills_graph [IsMonHom v] (h : n ≫ u = φ ≫ v) :
    GaGraphPushout.graph n φ ≫ combine u v = 1 := by
  rw [combine,MonObj.comp_mul,← Category.assoc,← Category.assoc,
    GaGraphPushout.graph_fst,GaGraphPushout.graph_snd,GrpObj.inv_comp,h,mul_inv_cancel]

/-- Both factor restrictions determine the whole product group map. -/
theorem product_hom_ext (a b : G ⊗ AdditiveGroupScheme.object k ⟶ Z) [IsMonHom a] [IsMonHom b]
    (hl : ProductQuotientWittFactor.left ≫ a = ProductQuotientWittFactor.left ≫ b)
    (hr : ProductQuotientWittFactor.right ≫ a = ProductQuotientWittFactor.right ≫ b) : a = b := by
  have hd : (fst G (AdditiveGroupScheme.object k) ≫ ProductQuotientWittFactor.left) *
      (snd G (AdditiveGroupScheme.object k) ≫ ProductQuotientWittFactor.right) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ProductQuotientWittFactor.left,ProductQuotientWittFactor.right,
        MonObj.mul_comp,MonObj.comp_one]
    · simp [ProductQuotientWittFactor.left,ProductQuotientWittFactor.right,
        MonObj.mul_comp,MonObj.comp_one]
  have ha := congrArg (fun z => z ≫ a) hd
  have hb := congrArg (fun z => z ≫ b) hd
  simp only [MonObj.mul_comp,Category.assoc,Category.id_comp] at ha hb
  rw [hl,hr] at ha
  exact ha.symm.trans hb

/-- Exact universal property against every affine commutative group.
The factor is a group morphism and has both triangles and uniqueness. -/
def Universal (q : G ⊗ AdditiveGroupScheme.object k ⟶ Y) : Prop :=
  n ≫ ProductQuotientWittFactor.left ≫ q = φ ≫ ProductQuotientWittFactor.right ≫ q ∧
    ∀ (Z : Over (NaiveOrthogonal.Base (A := k))) [GrpObj Z] [IsCommMonObj Z] [IsAffine Z.left]
      (u : G ⟶ Z) [IsMonHom u] (v : AdditiveGroupScheme.object k ⟶ Z) [IsMonHom v],
      n ≫ u = φ ≫ v → ∃! a : Y ⟶ Z,
        IsMonHom a ∧ ProductQuotientWittFactor.left ≫ q ≫ a = u ∧
          ProductQuotientWittFactor.right ≫ q ≫ a = v

variable [IsMonHom n] [IsMonHom φ] [IsAffine G.left] [IsAffine Y.left]
  (q : G ⊗ AdditiveGroupScheme.object k ⟶ Y) [IsMonHom q]
  (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)
  (hk : IsPullback (GaGraphPushout.graph n φ) (toUnit _) q η[Y])
include hff hk in
/-- factor/triangles/uniqueness from FF and the whole negative graph kernel. -/
theorem universal : Universal n φ q := by
  letI : IsMonHom (GaGraphPushout.graph n φ) := GaGraphPushout.graph_isMonHom n φ
  letI : IsAffine (G ⊗ AdditiveGroupScheme.object k).left := GaGraphQuotientScheme.product_affine
  have hkill : GaGraphPushout.graph n φ ≫ q = 1 := by simpa only [Hom.one_def] using hk.w
  refine ⟨(GaGraphPushout.annihilate_iff n φ q).mp hkill,?_⟩
  intro Z hZ hC hA u hu v hv hc
  letI := hZ
  letI := hC
  letI := hA
  letI := hu
  letI := hv
  letI : IsMonHom (combine u v) := combine_isMonHom u v
  obtain ⟨a,⟨ha,he⟩,hunique⟩ := AffineGroupQuotientDescent.exists_unique_group_factor q hff
    (combine u v) (GaGraphPushout.graph n φ) hk (combine_kills_graph u v n φ hc)
  letI := ha
  refine ⟨a,⟨ha,?_,?_⟩,?_⟩
  · rw [he,combine_left]
  · rw [he,combine_right]
  · intro b hb
    letI := hb.1
    apply hunique b
    refine ⟨hb.1,product_hom_ext (q ≫ b) (combine u v) ?_ ?_⟩
    · simpa only [Category.assoc,combine_left] using hb.2.1
    · simpa only [Category.assoc,combine_right] using hb.2.2
end LocalDensityMass.AffineGraphPushout
