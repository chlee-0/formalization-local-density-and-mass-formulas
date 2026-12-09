import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupProductGeometry
import LocalDensityMass.Foundations.Smoothness.EtaleReductionMaps
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupReductionBasic

/-! Etale extension across reduction preserves the whole categorical
group law. Multiplication is reflected on the universal product test. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory CategoryTheory.Limits
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.EtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left] [LocallyOfFiniteType E.hom] [GrpObj E]
local instance reducedGroup : GrpObj (AffineGroupReduction.object E) := AffineGroupReduction.groupObject E
local instance inclusionHom : IsMonHom (AffineGroupReduction.inclusion E) := AffineGroupReduction.inclusion_isMonHom E

local instance productAffine : IsAffine (E ⊗ E).left := (product_geometry E).1
local instance productFinite : LocallyOfFiniteType (E ⊗ E).hom := (product_geometry E).2

/-- The reduction of the product factors through both reduced
projections. No kernel-of-tensor or product reducedness certificate. -/
theorem product_reduction_factor :
    ∃ q : AffineGroupReduction.object (E ⊗ E) ⟶
        AffineGroupReduction.object E ⊗ AffineGroupReduction.object E,
      q ≫ (AffineGroupReduction.inclusion E ⊗ₘ AffineGroupReduction.inclusion E) =
        AffineGroupReduction.inclusion (E ⊗ E) := by
  letI : IsAffine (E ⊗ E).left := (product_geometry E).1
  let P := AffineGroupReduction.object (E ⊗ E)
  let j := AffineGroupReduction.inclusion (E ⊗ E)
  letI : IsReduced P.left := AffineGroupReduction.reduced (E ⊗ E)
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing P) := inferInstance
  let a := AffineGroupReduction.pointsMulEquiv E P
  let p := a.symm (j ≫ fst E E)
  let r := a.symm (j ≫ snd E E)
  have hp : p ≫ AffineGroupReduction.inclusion E = j ≫ fst E E := a.apply_symm_apply _
  have hr : r ≫ AffineGroupReduction.inclusion E = j ≫ snd E E := a.apply_symm_apply _
  refine ⟨lift p r,?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,tensorHom_fst,← Category.assoc,lift_fst,hp]
  · rw [Category.assoc,tensorHom_snd,← Category.assoc,lift_snd,hr]

variable (T : Over (NaiveOrthogonal.Base (A := k))) [IsAffine T.left] [GrpObj T]
  [Algebra.Etale k (NaiveOrthogonal.globalRing T)]

/-- A group map on reduction has a group extension: both
universal product and unit equations are derived, never supplied. -/
theorem extension_isMonHom (χ : AffineGroupReduction.object E ⟶ T) [IsMonHom χ]
    (f : E ⟶ T) (hf : AffineGroupReduction.inclusion E ≫ f = χ) : IsMonHom f where
  one_hom := by
    rw [← IsMonHom.one_hom (AffineGroupReduction.inclusion E),Category.assoc,hf,IsMonHom.one_hom χ]
  mul_hom := by
    letI : IsAffine (E ⊗ E).left := (product_geometry E).1
    letI : LocallyOfFiniteType (E ⊗ E).hom := (product_geometry E).2
    apply scheme_hom_ext (E ⊗ E) T
    obtain ⟨q,hq⟩ := product_reduction_factor E
    let i := AffineGroupReduction.inclusion E
    let j := AffineGroupReduction.inclusion (E ⊗ E)
    change q ≫ (i ⊗ₘ i) = j at hq
    have hif : i ≫ f = χ := hf
    calc
      j ≫ (μ[E] ≫ f) = q ≫ (i ⊗ₘ i) ≫ μ[E] ≫ f := by
        simp only [← Category.assoc]
        rw [hq]
      _ = q ≫ μ[AffineGroupReduction.object E] ≫ χ := by
        simpa only [Category.assoc,hif] using
          congrArg (fun z => q ≫ z ≫ f) (IsMonHom.mul_hom i).symm
      _ = q ≫ (χ ⊗ₘ χ) ≫ μ[T] := by rw [IsMonHom.mul_hom χ]
      _ = j ≫ ((f ⊗ₘ f) ≫ μ[T]) := by
        rw [← hf,← tensorHom_comp_tensorHom]
        simp only [← Category.assoc]
        rw [hq]

/-- Every etale-target group morphism on reduction has a unique
group extension to the same full source. -/
theorem groupMap_existsUnique (χ : AffineGroupReduction.object E ⟶ T) [IsMonHom χ] :
    ∃! f : E ⟶ T, AffineGroupReduction.inclusion E ≫ f = χ ∧ IsMonHom f := by
  obtain ⟨f,hf⟩ := (scheme_maps_bijective E T).surjective χ
  refine ⟨f,⟨hf,extension_isMonHom E T χ f hf⟩,?_⟩
  intro g hg
  exact scheme_hom_ext E T g f (hg.1.trans hf.symm)

/-- Restriction on group morphisms, with their defining laws. -/
def groupMapRestriction : {f : E ⟶ T // IsMonHom f} →
    {χ : AffineGroupReduction.object E ⟶ T // IsMonHom χ} := fun f => by
  letI := f.property
  exact ⟨AffineGroupReduction.inclusion E ≫ f.val,inferInstance⟩

/-- The universal finite-etale quotient formulation is preserved on entire
scheme group Hom sets, with restriction as its forward map. -/
def groupMapsEquiv : {f : E ⟶ T // IsMonHom f} ≃
    {χ : AffineGroupReduction.object E ⟶ T // IsMonHom χ} :=
  Equiv.ofBijective (groupMapRestriction E T) (by
    constructor
    · intro f g h
      exact Subtype.ext (scheme_hom_ext E T f.val g.val (congrArg Subtype.val h))
    · intro χ
      letI := χ.property
      obtain ⟨f,hf,_⟩ := groupMap_existsUnique E T χ.val
      exact ⟨⟨f,hf.2⟩,Subtype.ext hf.1⟩)

theorem groupMapsEquiv_apply (f : {f : E ⟶ T // IsMonHom f}) :
    (groupMapsEquiv E T f).val = AffineGroupReduction.inclusion E ≫ f.val := rfl

/-- Canonical extension retains the whole restriction equation. -/
theorem groupMapsEquiv_symm_comp (χ : {χ : AffineGroupReduction.object E ⟶ T // IsMonHom χ}) :
    AffineGroupReduction.inclusion E ≫ ((groupMapsEquiv E T).symm χ).val = χ.val :=
  congrArg Subtype.val ((groupMapsEquiv E T).apply_symm_apply χ)

end LocalDensityMass.EtaleReduction
