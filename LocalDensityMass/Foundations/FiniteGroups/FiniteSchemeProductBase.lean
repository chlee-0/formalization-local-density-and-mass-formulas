import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeProductInclusion

/-! Base properties of finite scheme products, including empty support. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
universe u
namespace LocalDensityMass.FiniteSchemeProductBase
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {I : Type} [Fintype I]

/-- The finite product of copies of the base-is that base. -/
def unitsIso :
    (∏ᶜ (fun _ : I => 𝟙_ (Over (NaiveOrthogonal.Base (A := k))))) ≅
      𝟙_ (Over (NaiveOrthogonal.Base (A := k))) where
  hom := toUnit _
  inv := CategoryTheory.Limits.Pi.lift (fun _ => 𝟙 _)
  hom_inv_id := by
    apply CategoryTheory.Limits.Pi.hom_ext
    intro i
    rw [Category.assoc,CategoryTheory.Limits.Pi.lift_comp_π,Category.comp_id,Category.id_comp]
    exact Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- Finite products retain the structural morphism property, with no group data. -/
theorem property (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.RespectsIso] [P.IsStableUnderBaseChange]
    (H : I → Over (NaiveOrthogonal.Base (A := k))) (h : ∀ i, P (H i).hom) :
    P (∏ᶜ H).hom := by
  let Y := fun _ : I => 𝟙_ (Over (NaiveOrthogonal.Base (A := k)))
  let f : ∀ i, H i ⟶ Y i := fun i => toUnit (H i)
  have hf : ∀ i, P (f i).left := by
    intro i
    change P (H i).hom
    exact h i
  have hm := FiniteSchemeProductInclusion.property P f hf
  let e := unitsIso (k := k) (I := I)
  letI : IsIso e.hom.left := by
    change IsIso (((Over.forget _).mapIso e).hom)
    infer_instance
  have hy : e.hom.left = (∏ᶜ Y).hom := by
    have hw := Over.w e.hom
    change e.hom.left ≫ 𝟙 _ = (∏ᶜ Y).hom at hw
    simpa only [Category.comp_id] using hw
  have ht : P (∏ᶜ Y).hom := by
    rw [← hy]
    exact P.of_isIso _
  rw [← Over.w (CategoryTheory.Limits.Pi.map f)]
  exact P.comp_mem _ _ hm ht

end LocalDensityMass.FiniteSchemeProductBase
