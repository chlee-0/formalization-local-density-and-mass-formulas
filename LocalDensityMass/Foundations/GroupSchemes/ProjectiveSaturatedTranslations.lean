import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConstructibleOrbitOpen
import LocalDensityMass.Foundations.GroupSchemes.ReducedOrbitClosure

/-! Saturated product-source/cone/closed-closure translation isomorphisms,
with whole equivariant squares. No flatness or covering premise. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
  (b : Module.Basis (Fin n) k V) (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b)
local instance saturatedTranslationGLGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local notation "G" => Unitriangular.glObject k 1 ⊗ E
local notation "C" => symmetricCone (k := k) (V := V)
local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := k)))

/-- The old regular product action at a fixed product-group point. -/
def saturatedConeTranslation (g : P ⟶ G) : C ⟶ C :=
  lift (toUnit C ≫ g) (𝟙 C) ≫ saturatedConeAction b E r

theorem saturatedConeTranslation_on_tests (g : P ⟶ G)
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ C) :
    q ≫ saturatedConeTranslation b E r g =
      lift (toUnit X ≫ g) q ≫ saturatedConeAction b E r := by
  rw [saturatedConeTranslation,← Category.assoc,comp_lift]
  simp only [Category.comp_id,comp_toUnit_assoc]

theorem saturatedConeTranslation_one : saturatedConeTranslation b E r 1 = 𝟙 C := by
  rw [saturatedConeTranslation,MonObj.comp_one,saturatedConeAction_one]

/-- The exact LEFT action order is h*g. -/
theorem saturatedConeTranslation_comp (g h : P ⟶ G) :
    saturatedConeTranslation b E r g ≫ saturatedConeTranslation b E r h =
      saturatedConeTranslation b E r (h*g) := by
  rw [saturatedConeTranslation_on_tests,saturatedConeTranslation,← saturatedConeAction_associative,
    ← MonObj.comp_mul]
  rfl

def saturatedConeTranslationIso (g : P ⟶ G) : C ≅ C where
  hom := saturatedConeTranslation b E r g
  inv := saturatedConeTranslation b E r g⁻¹
  hom_inv_id := by rw [saturatedConeTranslation_comp,inv_mul_cancel,saturatedConeTranslation_one]
  inv_hom_id := by rw [saturatedConeTranslation_comp,mul_inv_cancel,saturatedConeTranslation_one]

variable (v : Fin n → k)

/-- The old saturated map is the whole orbit of the same vector. -/
theorem saturatedConeOrbit_evaluate {X : Over (NaiveOrthogonal.Base (A := k))} (w : X ⟶ G) :
    w ≫ saturatedConeOrbit b E r v =
      lift w (conePoint b X (PrimitiveLine.extend _ v)) ≫ saturatedConeAction b E r := by
  rw [saturatedConeAction_evaluate]
  simpa only [lift_comp_fst_snd] using saturatedConeOrbit_action b E r v (w ≫ fst _ _) (w ≫ snd _ _)

/-- Both source and cone Isos retain the whole orbit equation. -/
theorem saturatedConeOrbit_translation_square (g : P ⟶ G) :
    (orbitSourceTranslation G g).hom ≫ saturatedConeOrbit b E r v =
      saturatedConeOrbit b E r v ≫ (saturatedConeTranslationIso b E r g).hom := by
  change _ = saturatedConeOrbit b E r v ≫ saturatedConeTranslation b E r g
  rw [saturatedConeTranslation_on_tests,saturatedConeOrbit_evaluate]
  change lift ((toUnit G ≫ g) * 𝟙 G) _ ≫ saturatedConeAction b E r = _
  rw [saturatedConeAction_associative]
  have hf := saturatedConeOrbit_evaluate b E r v (𝟙 G)
  simp only [Category.id_comp] at hf
  rw [← hf]

theorem saturatedConeOrbit_image_stable (g : P ⟶ G) :
    (saturatedConeTranslationIso b E r g).hom.left '' Set.range (saturatedConeOrbit b E r v).left =
      Set.range (saturatedConeOrbit b E r v).left ∧
    (saturatedConeTranslationIso b E r g).hom.left '' closure (Set.range (saturatedConeOrbit b E r v).left) =
      closure (Set.range (saturatedConeOrbit b E r v).left) :=
  ⟨OrbitTranslationGeometry.image_stable (saturatedConeOrbit b E r v).left
      ((Over.forget _).mapIso (orbitSourceTranslation G g))
      ((Over.forget _).mapIso (saturatedConeTranslationIso b E r g))
      (congrArg (fun t => t.left) (saturatedConeOrbit_translation_square b E r v g)),
    OrbitTranslationGeometry.closure_stable (saturatedConeOrbit b E r v).left
      ((Over.forget _).mapIso (orbitSourceTranslation G g))
      ((Over.forget _).mapIso (saturatedConeTranslationIso b E r g))
      (congrArg (fun t => t.left) (saturatedConeOrbit_translation_square b E r v g))⟩

/-- The closed closure over the same base-field base. -/
def saturatedClosureOver : Over (NaiveOrthogonal.Base (A := k)) :=
  Over.mk (ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left ≫ (C).hom)

def saturatedClosureTranslationIso (g : P ⟶ G) :
    saturatedClosureOver b E r v ≅ saturatedClosureOver b E r v := by
  let f := (saturatedConeOrbit b E r v).left
  let a := (Over.forget _).mapIso (saturatedConeTranslationIso b E r g)
  let h := (saturatedConeOrbit_image_stable b E r v g).2
  let e := ReducedOrbitClosure.translationIso f a h
  exact Over.isoMk e (by
    change e.hom ≫ (ReducedOrbitClosure.inclusion f ≫ (C).hom) = ReducedOrbitClosure.inclusion f ≫ (C).hom
    rw [← Category.assoc,(ReducedOrbitClosure.translationIso_inclusions f a h).1,Category.assoc]
    change ReducedOrbitClosure.inclusion f ≫ ((saturatedConeTranslationIso b E r g).hom.left ≫ (C).hom) = _
    rw [(saturatedConeTranslationIso b E r g).hom.w])

theorem saturatedClosureTranslationIso_inclusions (g : P ⟶ G) :
    (saturatedClosureTranslationIso b E r v g).hom.left ≫ ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left =
      ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left ≫ (saturatedConeTranslationIso b E r g).hom.left ∧
    (saturatedClosureTranslationIso b E r v g).inv.left ≫ ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left =
      ReducedOrbitClosure.inclusion (saturatedConeOrbit b E r v).left ≫ (saturatedConeTranslationIso b E r g).inv.left :=
  ReducedOrbitClosure.translationIso_inclusions (saturatedConeOrbit b E r v).left
    ((Over.forget _).mapIso (saturatedConeTranslationIso b E r g))
    (saturatedConeOrbit_image_stable b E r v g).2

variable [IsReduced (Unitriangular.glObject k 1 ⊗ E).left]

def saturatedClosureFactorOver : G ⟶ saturatedClosureOver b E r v :=
  Over.homMk (ReducedOrbitClosure.factor (saturatedConeOrbit b E r v).left) (by
    change ReducedOrbitClosure.factor _ ≫ (ReducedOrbitClosure.inclusion _ ≫ _) = _
    rw [← Category.assoc,ReducedOrbitClosure.factor_inclusion]
    exact (saturatedConeOrbit b E r v).w)

theorem saturatedClosureFactor_translation_square (g : P ⟶ G) :
    (orbitSourceTranslation G g).hom ≫ saturatedClosureFactorOver b E r v =
      saturatedClosureFactorOver b E r v ≫ (saturatedClosureTranslationIso b E r v g).hom := by
  apply Over.OverMorphism.ext
  exact ReducedOrbitClosure.factor_equivariant (saturatedConeOrbit b E r v).left
    ((Over.forget _).mapIso (saturatedConeTranslationIso b E r g))
    (saturatedConeOrbit_image_stable b E r v g).2
    ((Over.forget _).mapIso (orbitSourceTranslation G g))
    (congrArg (fun t => t.left) (saturatedConeOrbit_translation_square b E r v g))
end LocalDensityMass.RepresentationProjectiveCharts
