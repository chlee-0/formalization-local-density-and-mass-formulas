import LocalDensityMass.Foundations.FiniteGroups.FiniteAffineGroupDimension
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Finite product maps preserve closed surjective inclusions.
No group structure, reducedness, affineness or dimension input is received. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
namespace LocalDensityMass.FiniteSchemeProductInclusion
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{u}}
open CartesianMonoidalCategory FiniteAffineGroupDimension

/-- Fan splitting retains the first projection. -/
theorem binaryIso_hom_fst {k : Type u} [Field k] {n : ℕ}
    (X : Fin (n+1) → Over (NaiveOrthogonal.Base (A := k))) :
    (binaryIso X).hom ≫ fst _ _ = CategoryTheory.Limits.Pi.π X 0 := by
  let c₁ : Fan (fun i : Fin n => X i.succ) := limit.cone _
  let c₂ : BinaryFan (X 0) c₁.pt := BinaryFan.mk (fst _ _) (snd _ _)
  have h := limit.isoLimitCone_hom_π
    (⟨extendFan c₁ c₂,extendFanIsLimit X (limit.isLimit _) (tensorProductIsBinaryProduct _ _)⟩)
    (Discrete.mk 0)
  change (binaryIso X).hom ≫ _ = _ at h
  simp only [extendFan_π_app,Fin.cases_zero,c₁,c₂,BinaryFan.mk_fst] at h
  convert h using 1 <;> rfl

/-- Splitting retains every tail projection. -/
theorem binaryIso_hom_snd_projection {k : Type u} [Field k] {n : ℕ}
    (X : Fin (n+1) → Over (NaiveOrthogonal.Base (A := k))) (j : Fin n) :
    (binaryIso X).hom ≫ snd _ _ ≫ CategoryTheory.Limits.Pi.π (fun i : Fin n => X i.succ) j = CategoryTheory.Limits.Pi.π X j.succ := by
  let c₁ : Fan (fun i : Fin n => X i.succ) := limit.cone _
  let c₂ : BinaryFan (X 0) c₁.pt := BinaryFan.mk (fst _ _) (snd _ _)
  have h := limit.isoLimitCone_hom_π
    (⟨extendFan c₁ c₂,extendFanIsLimit X (limit.isLimit _) (tensorProductIsBinaryProduct _ _)⟩)
    (Discrete.mk j.succ)
  change (binaryIso X).hom ≫ _ = _ at h
  simp only [extendFan_π_app,Fin.cases_succ,c₁,c₂,BinaryFan.mk_snd,limit.cone_π] at h
  convert h using 1 <;> rfl

/-- Both product maps commute with splitting. -/
theorem binaryIso_natural {k : Type u} [Field k] {n : ℕ}
    {X Y : Fin (n+1) → Over (NaiveOrthogonal.Base (A := k))} (f : ∀ j, X j ⟶ Y j) :
    (binaryIso X).hom ≫ (f 0 ⊗ₘ CategoryTheory.Limits.Pi.map (fun j : Fin n => f j.succ)) =
      CategoryTheory.Limits.Pi.map f ≫ (binaryIso Y).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,tensorHom_fst,← Category.assoc,binaryIso_hom_fst,
      Category.assoc,binaryIso_hom_fst,CategoryTheory.Limits.Pi.map_π]
  · apply CategoryTheory.Limits.Pi.hom_ext
    intro j
    simp only [Category.assoc]
    rw [tensorHom_snd_assoc]
    rw [← Category.assoc,binaryIso_hom_snd_projection]
    rw [CategoryTheory.Limits.Pi.map_π]
    have hx : ((binaryIso X).hom ≫ snd _ _) ≫
        CategoryTheory.Limits.Pi.π (fun i : Fin n => X i.succ) j =
        CategoryTheory.Limits.Pi.π X j.succ := by
      rw [Category.assoc]
      exact binaryIso_hom_snd_projection X j
    rw [← Category.assoc,hx,CategoryTheory.Limits.Pi.map_π]

/-- Binary pullback maps preserve the given morphism property. -/
theorem tensor_property (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.RespectsIso] [P.IsStableUnderBaseChange]
    {X X' Y Y' : Over S} (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : P f.left) (hg : P g.left) : P (f ⊗ₘ g).left := by
  rw [Over.tensorHom_left]
  exact P.pullbackMap hf hg (Over.w f).symm (Over.w g).symm

/-- Finite products preserve the property, including empty support. -/
theorem fin_property {k : Type u} [Field k] (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.RespectsIso] [P.IsStableUnderBaseChange]
    (n : ℕ) {X Y : Fin n → Over (NaiveOrthogonal.Base (A := k))}
    (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, P (f j).left) : P (CategoryTheory.Limits.Pi.map f).left := by
  induction n with
  | zero =>
    have he : CategoryTheory.Limits.Pi.map f = (emptyIso X).hom ≫ (emptyIso Y).inv := by
      apply CategoryTheory.Limits.Pi.hom_ext
      intro j
      exact Fin.elim0 j
    rw [he]
    change P ((emptyIso X).hom.left ≫ (emptyIso Y).inv.left)
    exact P.comp_mem _ _ (P.of_isIso _) (P.of_isIso _)
  | succ n ih =>
    let ft := fun j : Fin n => f j.succ
    have ht := ih ft (fun j => hf j.succ)
    have hm := tensor_property P (f 0) (CategoryTheory.Limits.Pi.map ft) (hf 0) ht
    have he : CategoryTheory.Limits.Pi.map f = (binaryIso X).hom ≫ (f 0 ⊗ₘ CategoryTheory.Limits.Pi.map ft) ≫ (binaryIso Y).inv := by
      apply (cancel_mono (binaryIso Y).hom).mp
      simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using (binaryIso_natural f).symm
    rw [he]
    change P ((binaryIso X).hom.left ≫ (f 0 ⊗ₘ CategoryTheory.Limits.Pi.map ft).left ≫ (binaryIso Y).inv.left)
    exact P.comp_mem _ _ (P.of_isIso _) (P.comp_mem _ _ hm (P.of_isIso _))

/-- Exact finite reindexing retains the same CategoryTheory.Limits.Pi.map. -/
theorem property {k : Type u} [Field k] (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.RespectsIso] [P.IsStableUnderBaseChange]
    {I : Type} [Fintype I] {X Y : I → Over (NaiveOrthogonal.Base (A := k))}
    (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, P (f j).left) : P (CategoryTheory.Limits.Pi.map f).left := by
  let e := (Fintype.equivFin I).symm
  let qX := (CategoryTheory.Limits.Pi.reindex e X).symm
  let qY := (CategoryTheory.Limits.Pi.reindex e Y).symm
  let ft : ∀ j : Fin (Fintype.card I), (X ∘ e) j ⟶ (Y ∘ e) j := fun j => f (e j)
  have h := fin_property P _ ft (fun j => hf (e j))
  have hn : qX.hom ≫ CategoryTheory.Limits.Pi.map (f := X ∘ e) (g := Y ∘ e) ft = CategoryTheory.Limits.Pi.map f ≫ qY.hom := by
    apply CategoryTheory.Limits.Pi.hom_ext
    intro j
    have hx : qX.hom ≫ CategoryTheory.Limits.Pi.π (X ∘ e) j =
        CategoryTheory.Limits.Pi.π X (e j) := CategoryTheory.Limits.Pi.reindex_inv_π e X j
    have hy : qY.hom ≫ CategoryTheory.Limits.Pi.π (Y ∘ e) j =
        CategoryTheory.Limits.Pi.π Y (e j) := CategoryTheory.Limits.Pi.reindex_inv_π e Y j
    change (qX.hom ≫ CategoryTheory.Limits.Pi.map (f := X ∘ e) (g := Y ∘ e) ft) ≫
        CategoryTheory.Limits.Pi.π (Y ∘ e) j =
      (CategoryTheory.Limits.Pi.map f ≫ qY.hom) ≫ CategoryTheory.Limits.Pi.π (Y ∘ e) j
    have hm : CategoryTheory.Limits.Pi.map (f := X ∘ e) (g := Y ∘ e) ft ≫
        CategoryTheory.Limits.Pi.π (Y ∘ e) j =
        CategoryTheory.Limits.Pi.π (X ∘ e) j ≫ f (e j) :=
      CategoryTheory.Limits.Pi.map_π (f := X ∘ e) (g := Y ∘ e) ft j
    have hm0 : CategoryTheory.Limits.Pi.map (f := X) (g := Y) f ≫
        CategoryTheory.Limits.Pi.π Y (e j) =
        CategoryTheory.Limits.Pi.π X (e j) ≫ f (e j) :=
      CategoryTheory.Limits.Pi.map_π (f := X) (g := Y) f (e j)
    rw [Category.assoc,hm,← Category.assoc,hx,Category.assoc,hy,hm0]
  have he : CategoryTheory.Limits.Pi.map f = qX.hom ≫ CategoryTheory.Limits.Pi.map (f := X ∘ e) (g := Y ∘ e) ft ≫ qY.inv := by
    apply (cancel_mono qY.hom).mp
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using hn.symm
  rw [he]
  change P (qX.hom.left ≫ (CategoryTheory.Limits.Pi.map (f := X ∘ e) (g := Y ∘ e) ft).left ≫ qY.inv.left)
  exact P.comp_mem _ _ (P.of_isIso _) (P.comp_mem _ _ h (P.of_isIso _))

/-- Closed and surjective finite product inclusion, with no group data. -/
theorem closed_surjective {k : Type u} [Field k] {I : Type} [Fintype I]
    {X Y : I → Over (NaiveOrthogonal.Base (A := k))} (f : ∀ j, X j ⟶ Y j)
    (hc : ∀ j, IsClosedImmersion (f j).left) (hs : ∀ j, Surjective (f j).left) :
    IsClosedImmersion (CategoryTheory.Limits.Pi.map f).left ∧ Surjective (CategoryTheory.Limits.Pi.map f).left :=
  ⟨property (@IsClosedImmersion) f hc,property (@Surjective) f hs⟩

/-- Both inverse continuous maps belong to the product inclusion. -/
def homeo {k : Type u} [Field k] {I : Type} [Fintype I]
    {X Y : I → Over (NaiveOrthogonal.Base (A := k))} (f : ∀ j, X j ⟶ Y j)
    (hc : ∀ j, IsClosedImmersion (f j).left) (hs : ∀ j, Surjective (f j).left) :
    (∏ᶜ X).left ≃ₜ (∏ᶜ Y).left := by
  letI := (closed_surjective f hc hs).1
  exact (CategoryTheory.Limits.Pi.map f).left.isEmbedding.toHomeomorphOfSurjective (closed_surjective f hc hs).2.surj

theorem homeo_apply {k : Type u} [Field k] {I : Type} [Fintype I]
    {X Y : I → Over (NaiveOrthogonal.Base (A := k))} (f : ∀ j, X j ⟶ Y j)
    (hc : ∀ j, IsClosedImmersion (f j).left) (hs : ∀ j, Surjective (f j).left)
    (x : (∏ᶜ X).left) : homeo f hc hs x = (CategoryTheory.Limits.Pi.map f).left x := rfl

theorem homeo_symm_apply_apply {k : Type u} [Field k] {I : Type} [Fintype I]
    {X Y : I → Over (NaiveOrthogonal.Base (A := k))} (f : ∀ j, X j ⟶ Y j)
    (hc : ∀ j, IsClosedImmersion (f j).left) (hs : ∀ j, Surjective (f j).left)
    (x : (∏ᶜ X).left) : (homeo f hc hs).symm ((CategoryTheory.Limits.Pi.map f).left x) = x :=
  (homeo f hc hs).symm_apply_apply x

theorem homeo_apply_symm_apply {k : Type u} [Field k] {I : Type} [Fintype I]
    {X Y : I → Over (NaiveOrthogonal.Base (A := k))} (f : ∀ j, X j ⟶ Y j)
    (hc : ∀ j, IsClosedImmersion (f j).left) (hs : ∀ j, Surjective (f j).left)
    (y : (∏ᶜ Y).left) : (CategoryTheory.Limits.Pi.map f).left ((homeo f hc hs).symm y) = y :=
  (homeo f hc hs).apply_symm_apply y

/-- Every projection commutes with the entire product inclusion. -/
theorem map_projection {k : Type u} [Field k] {I : Type} [Fintype I]
    {X Y : I → Over (NaiveOrthogonal.Base (A := k))} (f : ∀ j, X j ⟶ Y j) (j : I) :
    (CategoryTheory.Limits.Pi.map f).left ≫ (CategoryTheory.Limits.Pi.π Y j).left = (CategoryTheory.Limits.Pi.π X j).left ≫ (f j).left :=
  congrArg Over.Hom.left (CategoryTheory.Limits.Pi.map_π f j)
end LocalDensityMass.FiniteSchemeProductInclusion
