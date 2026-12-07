import LocalDensityMass.Foundations.FlatDescent.HomogeneousOrbitFlatOpen
import LocalDensityMass.Foundations.Representations.ProjectiveConeAction

/-! Source and cone target translations for orbit geometry.
No transitivity or flatness of the ambient cone is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.OrbitTranslationGeometry
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (a : X ≅ X) (b : Y ≅ Y)
  (h : a.hom ≫ f = f ≫ b.hom)

include h in
/-- Equivariant Isos preserve the entire scheme-point image. -/
theorem image_stable : b.hom '' Set.range f = Set.range f := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨a.hom x,congrArg (fun t : X ⟶ Y => t x) h⟩
  · rintro ⟨x,rfl⟩
    refine ⟨f (a.inv x),⟨a.inv x,rfl⟩,?_⟩
    have he : a.hom (a.inv x) = x := congrArg (fun t : X ⟶ X => t x) a.inv_hom_id
    exact (congrArg (fun t : X ⟶ Y => t (a.inv x)) h).symm.trans (congrArg f he)

include h in
/-- The closure is preserved as well. No orbit scheme structure supplied. -/
theorem closure_stable : b.hom '' closure (Set.range f) = closure (Set.range f) := by
  change (Scheme.homeoOfIso b) '' closure (Set.range f) = closure (Set.range f)
  rw [(Scheme.homeoOfIso b).image_closure]
  exact congrArg closure (image_stable f a b h)
end LocalDensityMass.OrbitTranslationGeometry

namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
  (b : Basis (Fin n) k V) (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b)

/-- Left translation, with both scheme inverses, not a new group class. -/
def orbitSourceTranslation (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ E) : E ≅ E where
  hom := (toUnit E ≫ g) * 𝟙 E
  inv := (toUnit E ≫ g⁻¹) * 𝟙 E
  hom_inv_id := by
    simp only [MonObj.comp_mul,Category.comp_id,comp_toUnit_assoc,GrpObj.comp_inv,inv_mul_cancel_left]
  inv_hom_id := by
    simp only [MonObj.comp_mul,Category.comp_id,comp_toUnit_assoc,GrpObj.comp_inv,mul_inv_cancel_left]

/-- Fixed group point acts by the whole regular action. -/
def coneTranslation (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ E) :
    symmetricCone (k := k) (V := V) ⟶ symmetricCone (k := k) (V := V) :=
  conePointAction b E r (toUnit _ ≫ g) (𝟙 _)

theorem coneTranslation_on_tests
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ E)
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ symmetricCone (k := k) (V := V)) :
    q ≫ coneTranslation b E r g = conePointAction b E r (toUnit X ≫ g) q := by
  rw [coneTranslation,conePointAction_precompose,Category.comp_id,comp_toUnit_assoc]

theorem coneTranslation_one : coneTranslation b E r 1 = 𝟙 _ := by
  rw [coneTranslation,MonObj.comp_one,conePointAction_one]

/-- Composition is in the genuine LEFT action order h*g. -/
theorem coneTranslation_comp
    (g h : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ E) :
    coneTranslation b E r g ≫ coneTranslation b E r h = coneTranslation b E r (h*g) := by
  rw [coneTranslation_on_tests,coneTranslation,← conePointAction_mul,← MonObj.comp_mul]
  rfl

def coneTranslationIso (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ E) :
    symmetricCone (k := k) (V := V) ≅ symmetricCone (k := k) (V := V) where
  hom := coneTranslation b E r g
  inv := coneTranslation b E r g⁻¹
  hom_inv_id := by rw [coneTranslation_comp,inv_mul_cancel,coneTranslation_one]
  inv_hom_id := by rw [coneTranslation_comp,mul_inv_cancel,coneTranslation_one]

theorem coneOrbit_action (v : Fin n → k)
    {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E) :
    p ≫ coneOrbit b E r v = conePointAction b E r p (conePoint b X (PrimitiveLine.extend _ v)) := by
  apply coneHom_ext b
  rw [coneOrbit_coordinates,conePointAction_coordinates,conePoint_coordinates]

/-- Whole orbit equivariance with source AND target Isos. -/
theorem coneOrbit_translation_square (v : Fin n → k)
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ E) :
    (orbitSourceTranslation E g).hom ≫ coneOrbit b E r v =
      coneOrbit b E r v ≫ (coneTranslationIso b E r g).hom := by
  have h := coneOrbit_action b E r v (𝟙 E)
  simp only [Category.id_comp] at h
  change (orbitSourceTranslation E g).hom ≫ coneOrbit b E r v =
    coneOrbit b E r v ≫ coneTranslation b E r g
  rw [coneTranslation_on_tests,coneOrbit_action]
  change conePointAction b E r ((toUnit E ≫ g) * 𝟙 E) _ = _
  rw [conePointAction_mul,← h]

/-- Orbit image and its closure are invariant under the target Iso. -/
theorem coneOrbit_image_stable (v : Fin n → k)
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ E) :
    (coneTranslationIso b E r g).hom.left '' Set.range (coneOrbit b E r v).left =
      Set.range (coneOrbit b E r v).left ∧
    (coneTranslationIso b E r g).hom.left '' closure (Set.range (coneOrbit b E r v).left) =
      closure (Set.range (coneOrbit b E r v).left) :=
  ⟨OrbitTranslationGeometry.image_stable (coneOrbit b E r v).left
      ((Over.forget _).mapIso (orbitSourceTranslation E g))
      ((Over.forget _).mapIso (coneTranslationIso b E r g)) (congrArg (fun f => f.left) (coneOrbit_translation_square b E r v g)),
    OrbitTranslationGeometry.closure_stable (coneOrbit b E r v).left
      ((Over.forget _).mapIso (orbitSourceTranslation E g))
      ((Over.forget _).mapIso (coneTranslationIso b E r g)) (congrArg (fun f => f.left) (coneOrbit_translation_square b E r v g))⟩

/-- Whole pullbacks over a translated target open compare canonically. -/
def coneOrbitTranslatedPullbackIso (v : Fin n → k)
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ E)
    {U : Scheme.{u}} (j : U ⟶ (symmetricCone (k := k) (V := V)).left) :=
  TranslatedFlatOpen.comparison (coneOrbit b E r v).left
    ((Over.forget _).mapIso (orbitSourceTranslation E g))
    ((Over.forget _).mapIso (coneTranslationIso b E r g))
    (congrArg (fun f => f.left) (coneOrbit_translation_square b E r v g)) j

theorem coneOrbitTranslatedPullbackIso_projections (v : Fin n → k)
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ E)
    {U : Scheme.{u}} (j : U ⟶ (symmetricCone (k := k) (V := V)).left) :
    (coneOrbitTranslatedPullbackIso b E r v g j).hom ≫ pullback.fst j (coneOrbit b E r v).left =
      pullback.fst (j ≫ (coneTranslationIso b E r g).hom.left) (coneOrbit b E r v).left ∧
    (coneOrbitTranslatedPullbackIso b E r v g j).hom ≫ pullback.snd j (coneOrbit b E r v).left =
      pullback.snd (j ≫ (coneTranslationIso b E r g).hom.left) (coneOrbit b E r v).left ≫
        (orbitSourceTranslation E g).inv.left :=
  ⟨TranslatedFlatOpen.comparison_fst _ _ _ _ _,TranslatedFlatOpen.comparison_snd _ _ _ _ _⟩

/-- Conditional flatness transport of an entire preimage, not ambient flatness. -/
theorem coneOrbit_translated_flat (v : Fin n → k)
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ E)
    {U : Scheme.{u}} (j : U ⟶ (symmetricCone (k := k) (V := V)).left)
    [Flat (pullback.fst j (coneOrbit b E r v).left)] :
    Flat (pullback.fst (j ≫ (coneTranslationIso b E r g).hom.left) (coneOrbit b E r v).left) :=
  TranslatedFlatOpen.flat (coneOrbit b E r v).left
    ((Over.forget _).mapIso (orbitSourceTranslation E g))
    ((Over.forget _).mapIso (coneTranslationIso b E r g))
    (congrArg (fun f => f.left) (coneOrbit_translation_square b E r v g)) j

end LocalDensityMass.RepresentationProjectiveCharts
