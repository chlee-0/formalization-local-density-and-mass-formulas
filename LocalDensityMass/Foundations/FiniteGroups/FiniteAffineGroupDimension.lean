import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupProductDimension
import LocalDensityMass.Geometry.Smoothening.ProductGroupSchemesBasic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.RingTheory.KrullDimension.Field

/-! Finite categorical products, via Mathlib fan splitting.
The all-test product group is derived from the same factor groups. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.FiniteAffineGroupDimension
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
open CartesianMonoidalCategory

/-- Empty support is the base, with both categorical maps. -/
def emptyIso (H : Fin 0 → Over (NaiveOrthogonal.Base (A := k))) :
    (∏ᶜ H) ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) :=
  limit.isoLimitCone ⟨Fan.mk _ (fun i => Fin.elim0 i),
    Fan.IsLimit.mk _ (fun s => toUnit s.pt) (fun _ i => Fin.elim0 i)
      (fun s m _ => by
        change m = toUnit s.pt
        exact toUnit_unique m (toUnit s.pt))⟩

/-- Fan splitting retains the product, not a model. -/
def binaryIso {n : ℕ} (H : Fin (n+1) → Over (NaiveOrthogonal.Base (A := k))) :
    (∏ᶜ H) ≅ H 0 ⊗ ∏ᶜ (fun i : Fin n => H i.succ) := by
  let c₁ : Fan (fun i : Fin n => H i.succ) := limit.cone _
  let c₂ : BinaryFan (H 0) c₁.pt := BinaryFan.mk (fst _ _) (snd _ _)
  exact limit.isoLimitCone ⟨extendFan c₁ c₂,
    extendFanIsLimit H (limit.isLimit _) (tensorProductIsBinaryProduct _ _)⟩

/-- Geometry transported by isomorphism and structure triangle. -/
theorem iso_geometry {P Q : Over (NaiveOrthogonal.Base (A := k))} (e : P ≅ Q)
    [IsAffine Q.left] [LocallyOfFiniteType Q.hom] :
    IsAffine P.left ∧ LocallyOfFiniteType P.hom := by
  let i := (Over.forget (NaiveOrthogonal.Base (A := k))).mapIso e
  letI : IsAffine ((Over.forget (NaiveOrthogonal.Base (A := k))).obj Q) :=
    inferInstanceAs (IsAffine Q.left)
  have ha : IsAffine P.left := IsAffine.of_isIso i.hom
  refine ⟨ha,?_⟩
  have hw : e.hom.left ≫ Q.hom = P.hom := Over.w e.hom
  rw [← hw]
  exact inferInstanceAs (LocallyOfFiniteType (i.hom ≫ Q.hom))

/-- Finite support geometry and dimension, including rank-zero index types. -/
theorem fin_properties_dimension (n : ℕ) (H : Fin n → Over (NaiveOrthogonal.Base (A := k)))
    (hG : ∀ i, GrpObj (H i)) (hA : ∀ i, IsAffine (H i).left)
    (hF : ∀ i, LocallyOfFiniteType (H i).hom) :
    IsAffine (∏ᶜ H).left ∧ LocallyOfFiniteType (∏ᶜ H).hom ∧
      topologicalKrullDim (∏ᶜ H).left = ∑ i, topologicalKrullDim (H i).left := by
  induction n with
  | zero =>
    let e := emptyIso H
    let i := (Over.forget (NaiveOrthogonal.Base (A := k))).mapIso e
    letI : IsAffine (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))).left :=
      inferInstanceAs (IsAffine (NaiveOrthogonal.Base (A := k)))
    letI : LocallyOfFiniteType (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (NaiveOrthogonal.Base (A := k))))
    obtain ⟨ha,hf⟩ := iso_geometry e
    refine ⟨ha,hf,?_⟩
    have hd := i.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq i.hom
    have hb : topologicalKrullDim (NaiveOrthogonal.Base (A := k)) = 0 :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k).trans (ringKrullDim_eq_zero_of_field k)
    simpa using hd.trans hb
  | succ n ih =>
    let Ht := fun i : Fin n => H i.succ
    obtain ⟨hat,hft,hdt⟩ := ih Ht (fun i => hG i.succ) (fun i => hA i.succ) (fun i => hF i.succ)
    letI : ∀ i, GrpObj (Ht i) := fun i => hG i.succ
    letI := ProductGroup.groupObject Ht
    letI := hG 0
    letI := hA 0
    letI := hF 0
    letI := hat
    letI := hft
    let e := binaryIso H
    let i := (Over.forget (NaiveOrthogonal.Base (A := k))).mapIso e
    obtain ⟨hap,hfp⟩ := AffineGroupProductDimension.tensor_geometry (H 0) (∏ᶜ Ht)
    letI := hap
    letI := hfp
    obtain ⟨ha,hf⟩ := iso_geometry e
    refine ⟨ha,hf,?_⟩
    have hd := i.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq i.hom
    exact hd.trans ((AffineGroupProductDimension.dimension_add (H 0) (∏ᶜ Ht)).trans
      (by rw [hdt,Fin.sum_univ_succ]))

/-- Dimension of same finite categorical product. No group/dim certificate. -/
theorem dimension {I : Type} [Fintype I] (H : I → Over (NaiveOrthogonal.Base (A := k)))
    (hG : ∀ i, GrpObj (H i)) (hA : ∀ i, IsAffine (H i).left)
    (hF : ∀ i, LocallyOfFiniteType (H i).hom) :
    topologicalKrullDim (∏ᶜ H).left = ∑ i, topologicalKrullDim (H i).left := by
  let e := (Fintype.equivFin I).symm
  let Hf := H ∘ e
  let q := (Pi.reindex e H).symm
  let i := (Over.forget (NaiveOrthogonal.Base (A := k))).mapIso q
  have hd : topologicalKrullDim (∏ᶜ H).left = topologicalKrullDim (∏ᶜ Hf).left :=
    i.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq i.hom
  exact hd.trans ((fin_properties_dimension _ Hf (fun j => hG (e j))
    (fun j => hA (e j)) (fun j => hF (e j))).2.2.trans
      (e.sum_comp fun j => topologicalKrullDim (H j).left))
end LocalDensityMass.FiniteAffineGroupDimension
