import LocalDensityMass.Foundations.FiniteGroups.SemilinearTestGroupsScheme

/-! Test structure isomorphisms retain scalar identity and composition.
The same schemes and group structures are used throughout. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ScalarFiber
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {T : Scheme.{u}}

/-- The identity test iso keeps every underlying scheme coordinate. -/
def shiftedIdentityIso (X : Over T) : X ≅ shiftedTest (Iso.refl T) X :=
  testMapIso X.hom _ (by
    change X.hom = X.hom ≫ 𝟙 T
    exact (Category.comp_id X.hom).symm)

/-- Associativity of structure maps, with identity underlying scheme maps. -/
def shiftedCompositionIso (f g : T ≅ T) (X : Over T) :
    shiftedTest (f.trans g) X ≅ shiftedTest g (shiftedTest f X) :=
  testMapIso _ _ (by change X.hom ≫ (f.hom ≫ g.hom) = (X.hom ≫ f.hom) ≫ g.hom; rw [Category.assoc])

/-- Every test morphism retains the identity structure comparison. -/
theorem shiftedIdentityIso_natural {X Y : Over T} (q : X ⟶ Y) :
    q ≫ (shiftedIdentityIso Y).hom = (shiftedIdentityIso X).hom ≫ shiftedTestMap (Iso.refl T) q := by
  apply Over.OverMorphism.ext
  change q.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ q.left
  rw [Category.comp_id, Category.id_comp]

/-- All test morphisms retain the full composition structure comparison. -/
theorem shiftedCompositionIso_natural (f g : T ≅ T) {X Y : Over T} (q : X ⟶ Y) :
    shiftedTestMap (f.trans g) q ≫ (shiftedCompositionIso f g Y).hom =
      (shiftedCompositionIso f g X).hom ≫ shiftedTestMap g (shiftedTestMap f q) := by
  apply Over.OverMorphism.ext
  change q.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ q.left
  rw [Category.comp_id, Category.id_comp]
end LocalDensityMass.ScalarFiber

namespace LocalDensityMass.TensorScalarComponent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem fieldIso_refl_hom : (fieldIso (AlgEquiv.refl : E ≃ₐ[k] E)).hom = 𝟙 _ :=
  Spec.map_id _

/-- Base-field scalar composition keeps its contravariant Spec order. -/
theorem fieldIso_trans_hom (σ τ : E ≃ₐ[k] E) :
    (fieldIso (σ.trans τ)).hom = (fieldIso τ).hom ≫ (fieldIso σ).hom := by
  change Spec.map (CommRingCat.ofHom (τ.toRingHom.comp σ.toRingHom)) = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

theorem fieldIso_refl : fieldIso (AlgEquiv.refl : E ≃ₐ[k] E) = Iso.refl _ := by
  apply Iso.ext
  exact fieldIso_refl_hom

theorem fieldIso_trans (σ τ : E ≃ₐ[k] E) :
    fieldIso (σ.trans τ) = (fieldIso τ).trans (fieldIso σ) := by
  apply Iso.ext
  exact fieldIso_trans_hom σ τ

/-- Same entire test with identity structure. No test-equivalence certificate. -/
def identityTestIso (X : Over (Spec (.of E))) : X ≅ ScalarFiber.shiftedTest (fieldIso (AlgEquiv.refl : E ≃ₐ[k] E)) X :=
  ScalarFiber.testMapIso _ _ (by
    change X.hom = X.hom ≫ _
    rw [fieldIso_refl_hom]
    exact (Category.comp_id X.hom).symm)

/-- Same direct and two-step tests for the scalar composition order. -/
def compositionTestIso (σ τ : E ≃ₐ[k] E) (X : Over (Spec (.of E))) :
    ScalarFiber.shiftedTest (fieldIso (σ.trans τ)) X ≅
      ScalarFiber.shiftedTest (fieldIso σ) (ScalarFiber.shiftedTest (fieldIso τ) X) :=
  ScalarFiber.testMapIso _ _ (by
    change X.hom ≫ (fieldIso (σ.trans τ)).hom = (X.hom ≫ (fieldIso τ).hom) ≫ (fieldIso σ).hom
    rw [fieldIso_trans_hom, Category.assoc])

/-- Field identity test comparison keeps every test morphism. -/
theorem identityTestIso_natural {X Y : Over (Spec (.of E))} (q : X ⟶ Y) :
    q ≫ (identityTestIso (k := k) Y).hom =
      (identityTestIso (k := k) X).hom ≫ ScalarFiber.shiftedTestMap (fieldIso (AlgEquiv.refl : E ≃ₐ[k] E)) q := by
  apply Over.OverMorphism.ext
  change q.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ q.left
  rw [Category.comp_id, Category.id_comp]

theorem compositionTestIso_natural (σ τ : E ≃ₐ[k] E) {X Y : Over (Spec (.of E))} (q : X ⟶ Y) :
    ScalarFiber.shiftedTestMap (fieldIso (σ.trans τ)) q ≫ (compositionTestIso σ τ Y).hom =
      (compositionTestIso σ τ X).hom ≫ ScalarFiber.shiftedTestMap (fieldIso σ)
        (ScalarFiber.shiftedTestMap (fieldIso τ) q) := by
  apply Over.OverMorphism.ext
  change q.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ q.left
  rw [Category.comp_id, Category.id_comp]

variable (R : Type u) [CommRing R] [Algebra k R] [GrpObj (AffineEtaleReduction.affine (A := k) R)]
local instance coherenceRight : Algebra E (R ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance coherenceGroup : GrpObj (AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) R E

omit [GrpObj (AffineEtaleReduction.affine (A := k) R)] in
/-- Entire tensor scalar scheme identity. -/
theorem schemeIso_refl_hom : (schemeIso R (AlgEquiv.refl : E ≃ₐ[k] E)).hom = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (ringEquiv R (AlgEquiv.refl : E ≃ₐ[k] E)).toRingHom) = _
  rw [ringEquiv_refl]
  exact Spec.map_id _

omit [GrpObj (AffineEtaleReduction.affine (A := k) R)] in
/-- Entire tensor scalar scheme composition in Spec order. -/
theorem schemeIso_trans_hom (σ τ : E ≃ₐ[k] E) :
    (schemeIso R (σ.trans τ)).hom = (schemeIso R τ).hom ≫ (schemeIso R σ).hom := by
  change Spec.map (CommRingCat.ofHom (ringEquiv R (σ.trans τ)).toRingHom) = _
  rw [ringEquiv_trans]
  change Spec.map (CommRingCat.ofHom ((ringEquiv R τ).toRingHom.comp (ringEquiv R σ).toRingHom)) = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

/-- All tensor point groups retain identity after their test comparison. -/
theorem testPoints_identity (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :
    (ScalarFiber.preIsoPoints _ (identityTestIso (k := k) X))
      (testPoints R (AlgEquiv.refl : E ≃ₐ[k] E) X p) = p := by
  apply Over.OverMorphism.ext
  change 𝟙 X.left ≫ (testPoints R (AlgEquiv.refl : E ≃ₐ[k] E) X p).left = p.left
  exact (Category.id_comp _).trans
    ((testPoints_left R (AlgEquiv.refl : E ≃ₐ[k] E) X p).trans
      ((congrArg (fun q => p.left ≫ q) (schemeIso_refl_hom (k := k) (E := E) R)).trans
        (Category.comp_id p.left)))

/-- All tensor point groups retain full composition, with proper test structures. -/
theorem testPoints_composition (σ τ : E ≃ₐ[k] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :
    testPoints R (σ.trans τ) X p =
      (ScalarFiber.preIsoPoints _ (compositionTestIso σ τ X))
        (testPoints R σ (ScalarFiber.shiftedTest (fieldIso τ) X) (testPoints R τ X p)) := by
  apply Over.OverMorphism.ext
  change (testPoints R (σ.trans τ) X p).left = 𝟙 X.left ≫ _
  exact (testPoints_left R (σ.trans τ) X p).trans
    ((congrArg (fun g => p.left ≫ g) (schemeIso_trans_hom R σ τ)).trans
      ((Category.assoc p.left (schemeIso R τ).hom (schemeIso R σ).hom).symm.trans
        ((congrArg (fun g => g ≫ (schemeIso R σ).hom) (testPoints_left R τ X p).symm).trans
          ((testPoints_left R σ (ScalarFiber.shiftedTest (fieldIso τ) X) (testPoints R τ X p)).symm.trans
            (Category.id_comp _).symm))))
end LocalDensityMass.TensorScalarComponent
