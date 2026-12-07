import LocalDensityMass.Foundations.FiniteGroups.SemilinearTestCoherenceScheme

/-! Higher scalar coherence uses literal shifted test isomorphisms and the
retained groups. All scheme tests and complete point maps are preserved. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ScalarFiber
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {T : Scheme.{u}}

/-- Shift a test isomorphism using its entire underlying scheme maps. -/
def shiftedTestIso (f : T ≅ T) {X Y : Over T} (e : X ≅ Y) :
    shiftedTest f X ≅ shiftedTest f Y where
  hom := shiftedTestMap f e.hom
  inv := shiftedTestMap f e.inv
  hom_inv_id := by
    apply Over.OverMorphism.ext
    exact congrArg (fun q => q.left) e.hom_inv_id
  inv_hom_id := by
    apply Over.OverMorphism.ext
    exact congrArg (fun q => q.left) e.inv_hom_id

/-- Both associativity paths keep the same entire shifted test isomorphism. -/
theorem shiftedCompositionIso_associativity (f g h : T ≅ T) (X : Over T) :
    (shiftedCompositionIso (f.trans g) h X).trans
      (shiftedTestIso h (shiftedCompositionIso f g X)) =
    (shiftedCompositionIso f (g.trans h) X).trans
      (shiftedCompositionIso g h (shiftedTest f X)) := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  change 𝟙 X.left ≫ 𝟙 X.left = 𝟙 X.left ≫ 𝟙 X.left
  rfl

/-- Identity on the first shift gives the unit comparison path. -/
theorem shiftedCompositionIso_left_unit (f : T ≅ T) (X : Over T) :
    (shiftedCompositionIso (Iso.refl T) f X).hom =
      (shiftedTestIso f (shiftedIdentityIso X)).hom := by
  apply Over.OverMorphism.ext
  rfl

/-- Identity on the last shift gives the unit comparison path. -/
theorem shiftedCompositionIso_right_unit (f : T ≅ T) (X : Over T) :
    (shiftedCompositionIso f (Iso.refl T) X).hom =
      (shiftedIdentityIso (shiftedTest f X)).hom := by
  apply Over.OverMorphism.ext
  rfl
end LocalDensityMass.ScalarFiber

namespace LocalDensityMass.TensorScalarComponent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

/-- Literal direct-to-three-step test iso, retaining every underlying coordinate. -/
def tripleTestIso (σ τ υ : E ≃ₐ[k] E) (X : Over (Spec (.of E))) :
    ScalarFiber.shiftedTest (fieldIso (σ.trans (τ.trans υ))) X ≅
      ScalarFiber.shiftedTest (fieldIso σ) (ScalarFiber.shiftedTest (fieldIso τ)
        (ScalarFiber.shiftedTest (fieldIso υ) X)) :=
  ScalarFiber.testMapIso _ _ (by
    change X.hom ≫ (fieldIso (σ.trans (τ.trans υ))).hom =
      ((X.hom ≫ (fieldIso υ).hom) ≫ (fieldIso τ).hom) ≫ (fieldIso σ).hom
    rw [fieldIso_trans_hom, fieldIso_trans_hom]
    simp only [Category.assoc])

/-- First compose the last two scalar tests, then shift that genuine iso. -/
theorem tripleTestIso_right_path (σ τ υ : E ≃ₐ[k] E) (X : Over (Spec (.of E))) :
    tripleTestIso σ τ υ X =
      (compositionTestIso σ (τ.trans υ) X).trans
        (ScalarFiber.shiftedTestIso (fieldIso σ) (compositionTestIso τ υ X)) := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  change 𝟙 X.left = 𝟙 X.left ≫ 𝟙 X.left
  exact (Category.comp_id (𝟙 X.left)).symm

/-- First compose the first two scalar tests; both parenthesizations agree. -/
theorem tripleTestIso_left_path (σ τ υ : E ≃ₐ[k] E) (X : Over (Spec (.of E))) :
    tripleTestIso σ τ υ X =
      (compositionTestIso (σ.trans τ) υ X).trans
        (compositionTestIso σ τ (ScalarFiber.shiftedTest (fieldIso υ) X)) := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  change 𝟙 X.left = 𝟙 X.left ≫ 𝟙 X.left
  exact (Category.comp_id (𝟙 X.left)).symm

/-- All test morphisms retain the whole three-step structure comparison. -/
theorem tripleTestIso_natural (σ τ υ : E ≃ₐ[k] E) {X Y : Over (Spec (.of E))} (q : X ⟶ Y) :
    ScalarFiber.shiftedTestMap (fieldIso (σ.trans (τ.trans υ))) q ≫ (tripleTestIso σ τ υ Y).hom =
      (tripleTestIso σ τ υ X).hom ≫ ScalarFiber.shiftedTestMap (fieldIso σ)
        (ScalarFiber.shiftedTestMap (fieldIso τ) (ScalarFiber.shiftedTestMap (fieldIso υ) q)) := by
  apply Over.OverMorphism.ext
  change q.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ q.left
  rw [Category.comp_id, Category.id_comp]

variable (R : Type u) [CommRing R] [Algebra k R] [GrpObj (AffineEtaleReduction.affine (A := k) R)]
local instance associativityRight : Algebra E (R ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance associativityGroup : GrpObj (AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) R E

/-- Three scalars give the entire tensor group point, with the proper test. -/
theorem testPoints_triple (σ τ υ : E ≃ₐ[k] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :
    testPoints R (σ.trans (τ.trans υ)) X p =
      (ScalarFiber.preIsoPoints _ (tripleTestIso σ τ υ X))
        (testPoints R σ (ScalarFiber.shiftedTest (fieldIso τ) (ScalarFiber.shiftedTest (fieldIso υ) X))
          (testPoints R τ (ScalarFiber.shiftedTest (fieldIso υ) X) (testPoints R υ X p))) := by
  apply Over.OverMorphism.ext
  change (testPoints R (σ.trans (τ.trans υ)) X p).left = 𝟙 X.left ≫ _
  let q := testPoints R υ X p
  let r := testPoints R τ (ScalarFiber.shiftedTest (fieldIso υ) X) q
  let s := testPoints R σ (ScalarFiber.shiftedTest (fieldIso τ) (ScalarFiber.shiftedTest (fieldIso υ) X)) r
  have hυ := testPoints_left R υ X p
  have hτ := testPoints_left R τ (ScalarFiber.shiftedTest (fieldIso υ) X) q
  have hσ := testPoints_left R σ
    (ScalarFiber.shiftedTest (fieldIso τ) (ScalarFiber.shiftedTest (fieldIso υ) X)) r
  have h0 := testPoints_left R (σ.trans (τ.trans υ)) X p
  have h1 := congrArg (fun g => p.left ≫ g) (schemeIso_trans_hom R σ (τ.trans υ))
  have h2 := (Category.assoc p.left (schemeIso R (τ.trans υ)).hom (schemeIso R σ).hom).symm
  have h3 := congrArg (fun g => (p.left ≫ g) ≫ (schemeIso R σ).hom) (schemeIso_trans_hom R τ υ)
  have h4 := congrArg (fun g => g ≫ (schemeIso R σ).hom)
    (Category.assoc p.left (schemeIso R υ).hom (schemeIso R τ).hom).symm
  have h5 := congrArg (fun g => (g ≫ (schemeIso R τ).hom) ≫ (schemeIso R σ).hom) hυ.symm
  have h6 := congrArg (fun g => g ≫ (schemeIso R σ).hom) hτ.symm
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans
    (h6.trans (hσ.symm.trans (Category.id_comp s.left).symm)))))))
end LocalDensityMass.TensorScalarComponent
