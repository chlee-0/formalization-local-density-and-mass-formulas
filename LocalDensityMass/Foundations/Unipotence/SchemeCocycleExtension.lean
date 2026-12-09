import LocalDensityMass.Foundations.Unipotence.GaGraphQuotientScheme
import LocalDensityMass.Foundations.Unipotence.SchemeCocycleGroup

/-! The whole lower Ga kernel and faithful flatness for the cocycle
extension. No reducedness of H,of the top kernel, or of tests is required. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.SchemeCocycleGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance extensionGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] [IsCommMonObj H]
  (c : H ⊗ H ⟶ AdditiveGroupScheme.object k) (hc : SchemeAdditiveCocycle.Normalized c)

def inclusion : AdditiveGroupScheme.object k ⟶ H ⊗ AdditiveGroupScheme.object k :=
  lift 1 (𝟙 _)

theorem inclusion_isMonHom :
    letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
    letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
    IsMonHom (inclusion (H := H)) := by
  letI : GrpObj (H ⊗ AdditiveGroupScheme.object k) := groupObject c hc
  letI : MonObj (H ⊗ AdditiveGroupScheme.object k) := (groupObject c hc).toMonObj
  apply ProductGroup.isMonHom_of_points
  · intro X
    apply CartesianMonoidalCategory.hom_ext
    · rw [(one_coordinates c hc X).1]
      simp only [inclusion,Category.assoc,lift_fst,MonObj.comp_one]
    · rw [(one_coordinates c hc X).2]
      simp only [inclusion,Category.assoc,lift_snd,Category.comp_id]
  · intro X p q
    have h := mul_coordinates c hc X (p ≫ inclusion (H := H)) (q ≫ inclusion (H := H))
    apply CartesianMonoidalCategory.hom_ext
    · rw [h.1]
      simp only [inclusion,Category.assoc,lift_fst,MonObj.comp_one,one_mul]
    · rw [h.2]
      simp only [inclusion,Category.assoc,lift_snd,lift_fst,Category.comp_id,MonObj.comp_one]
      rw [hc.one_left,mul_one]

/-- Whole scheme kernel, with every cone and its unique lift. -/
theorem inclusion_isPullback :
    IsPullback (inclusion (H := H)) (toUnit _) (fst H (AdditiveGroupScheme.object k)) η[H] := by
  have hw : inclusion (H := H) ≫ fst H (AdditiveGroupScheme.object k) =
      toUnit (AdditiveGroupScheme.object k) ≫ η[H] := by rw [inclusion,lift_fst,Hom.one_def]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw)
    (PullbackCone.IsLimit.mk hw (fun t => t.fst ≫ snd _ _) ?_ (fun _ => Subsingleton.elim _ _) ?_)
  · intro t
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,inclusion,lift_fst,MonObj.comp_one]
      rw [t.condition,Hom.one_def]
      congr 1
      exact Subsingleton.elim _ _
    · simp only [Category.assoc,inclusion,lift_snd,Category.comp_id]
  · intro t m hm hu
    have h := congrArg (fun z => z ≫ snd H (AdditiveGroupScheme.object k)) hm
    simpa only [Category.assoc,inclusion,lift_snd,Category.comp_id] using h

/-- Projection is flat and surjective over ANY base ring. -/
theorem projection_flat_surjective :
    Flat (fst H (AdditiveGroupScheme.object k)).left ∧
      Surjective (fst H (AdditiveGroupScheme.object k)).left := by
  letI : Smooth (AdditiveGroupScheme.object k).hom := AdditiveGroupScheme.projection_smooth k
  letI : Flat (AdditiveGroupScheme.object k).hom := inferInstance
  have hu : η[AdditiveGroupScheme.object k].left ≫ (AdditiveGroupScheme.object k).hom =
      𝟙 (NaiveOrthogonal.Base (A := k)) := (η[AdditiveGroupScheme.object k]).w
  haveI : Surjective (η[AdditiveGroupScheme.object k].left ≫ (AdditiveGroupScheme.object k).hom) := by
    rw [hu]
    constructor
    intro x
    exact ⟨x,rfl⟩
  letI : Surjective (AdditiveGroupScheme.object k).hom :=
    Surjective.of_comp η[AdditiveGroupScheme.object k].left (AdditiveGroupScheme.object k).hom
  change Flat (pullback.fst H.hom (AdditiveGroupScheme.object k).hom) ∧
    Surjective (pullback.fst H.hom (AdditiveGroupScheme.object k).hom)
  exact ⟨inferInstance,inferInstance⟩

theorem projection_gamma_faithfullyFlat [IsAffine H.left] :
    (NaiveOrthogonal.globalPullback (fst H (AdditiveGroupScheme.object k))).toRingHom.FaithfullyFlat := by
  letI : IsAffine (H ⊗ AdditiveGroupScheme.object k).left := GaGraphQuotientScheme.product_affine
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp
    (projection_flat_surjective (H := H))
end LocalDensityMass.SchemeCocycleGroup
