import LocalDensityMass.Foundations.FiniteGroups.SemilinearTestCoherence
import LocalDensityMass.Foundations.FiniteGroups.SemilinearTestGroupsScheme

/-! Whole scalar identity/composition on all tests, through structure isomorphisms. Full Pi, groups and reflections retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance testCoherenceRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance testCoherenceRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance testCoherenceResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance testCoherenceResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance testCoherenceKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance testCoherenceKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance testCoherenceSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance testCoherenceSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance testCoherenceFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance testCoherenceFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance testCoherenceFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance testCoherenceTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance testCoherenceTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance testCoherenceTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance testCoherenceClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance testCoherenceClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance testCoherenceClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance testCoherenceClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance testCoherenceFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance testCoherenceOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance testCoherenceResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance testCoherenceInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

/-- Same whole scalar scheme identity. -/
theorem scalarSchemeIso_refl_hom :
    (L.scalarSchemeIso D m E (AlgEquiv.refl : E ≃ₐ[κ] E)).hom = 𝟙 _ := by
  rw [scalarSchemeIso_spec, scalarRingEquiv_refl]
  exact Spec.map_id _

/-- Same whole scalar scheme composition. -/
theorem scalarSchemeIso_trans_hom (σ τ : E ≃ₐ[κ] E) :
    (L.scalarSchemeIso D m E (σ.trans τ)).hom =
      (L.scalarSchemeIso D m E τ).hom ≫ (L.scalarSchemeIso D m E σ).hom := by
  rw [scalarSchemeIso_spec, scalarSchemeIso_spec, scalarSchemeIso_spec,
    scalarRingEquiv_trans]
  change Spec.map (CommRingCat.ofHom ((L.scalarRingEquiv D m E τ).toRingHom.comp
    (L.scalarRingEquiv D m E σ).toRingHom)) = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

theorem functionScalarSchemeIso_refl_hom :
    (L.functionScalarSchemeIso D m E (AlgEquiv.refl : E ≃ₐ[κ] E)).hom = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (L.functionScalarRingEquiv D m E
    (AlgEquiv.refl : E ≃ₐ[κ] E)).toRingHom) = _
  rw [functionScalarRingEquiv_refl]
  exact Spec.map_id _

theorem functionScalarSchemeIso_trans_hom (σ τ : E ≃ₐ[κ] E) :
    (L.functionScalarSchemeIso D m E (σ.trans τ)).hom =
      (L.functionScalarSchemeIso D m E τ).hom ≫ (L.functionScalarSchemeIso D m E σ).hom := by
  change Spec.map (CommRingCat.ofHom (L.functionScalarRingEquiv D m E (σ.trans τ)).toRingHom) =
    Spec.map (CommRingCat.ofHom (L.functionScalarRingEquiv D m E τ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (L.functionScalarRingEquiv D m E σ).toRingHom)
  rw [functionScalarRingEquiv_trans]
  have compose {B : Type u} [CommRing B] (s t : B ≃+* B) :
      Spec.map (CommRingCat.ofHom (s.trans t).toRingHom) =
        Spec.map (CommRingCat.ofHom t.toRingHom) ≫ Spec.map (CommRingCat.ofHom s.toRingHom) := by
    change Spec.map (CommRingCat.ofHom (t.toRingHom.comp s.toRingHom)) = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  exact compose (L.functionScalarRingEquiv D m E σ)
    (L.functionScalarRingEquiv D m E τ)

/-- Every test point retains identity through same test iso. -/
theorem scalarTestSource_identity (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    (ScalarFiber.preIsoPoints _ (TensorScalarComponent.identityTestIso (k := κ) X))
      (L.scalarTestSource D m E (AlgEquiv.refl : E ≃ₐ[κ] E) X p) = p := by
  apply Over.OverMorphism.ext
  change 𝟙 X.left ≫ (L.scalarTestSource D m E (AlgEquiv.refl : E ≃ₐ[κ] E) X p).left = p.left
  exact (Category.id_comp _).trans
    ((L.scalarTestSource_left D m E (AlgEquiv.refl : E ≃ₐ[κ] E) X p).trans
      ((congrArg (fun q => p.left ≫ q) (L.scalarSchemeIso_refl_hom D m E)).trans
        (Category.comp_id p.left)))

theorem scalarTestTarget_identity (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    (ScalarFiber.preIsoPoints _ (TensorScalarComponent.identityTestIso (k := κ) X))
      (L.scalarTestTarget D m E (AlgEquiv.refl : E ≃ₐ[κ] E) X p) = p := by
  apply Over.OverMorphism.ext
  change 𝟙 X.left ≫ (L.scalarTestTarget D m E (AlgEquiv.refl : E ≃ₐ[κ] E) X p).left = p.left
  exact (Category.id_comp _).trans
    ((L.scalarTestTarget_left D m E (AlgEquiv.refl : E ≃ₐ[κ] E) X p).trans
      ((congrArg (fun q => p.left ≫ q) (L.functionScalarSchemeIso_refl_hom D m E)).trans
        (Category.comp_id p.left)))

/-- Every point retains full direct/iterated scalar composition with its proper test. -/
theorem scalarTestSource_composition (σ τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    L.scalarTestSource D m E (σ.trans τ) X p =
      (ScalarFiber.preIsoPoints _ (TensorScalarComponent.compositionTestIso σ τ X))
        (L.scalarTestSource D m E σ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)
          (L.scalarTestSource D m E τ X p)) := by
  apply Over.OverMorphism.ext
  change (L.scalarTestSource D m E (σ.trans τ) X p).left = 𝟙 X.left ≫ _
  exact (L.scalarTestSource_left D m E (σ.trans τ) X p).trans
    ((congrArg (fun g => p.left ≫ g) (L.scalarSchemeIso_trans_hom D m E σ τ)).trans
      ((Category.assoc p.left (L.scalarSchemeIso D m E τ).hom
        (L.scalarSchemeIso D m E σ).hom).symm.trans
        ((congrArg (fun g => g ≫ (L.scalarSchemeIso D m E σ).hom)
          (L.scalarTestSource_left D m E τ X p).symm).trans
          ((L.scalarTestSource_left D m E σ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)
            (L.scalarTestSource D m E τ X p)).symm.trans
              (Category.id_comp _).symm))))

theorem scalarTestTarget_composition (σ τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    L.scalarTestTarget D m E (σ.trans τ) X p =
      (ScalarFiber.preIsoPoints _ (TensorScalarComponent.compositionTestIso σ τ X))
        (L.scalarTestTarget D m E σ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)
          (L.scalarTestTarget D m E τ X p)) := by
  apply Over.OverMorphism.ext
  change (L.scalarTestTarget D m E (σ.trans τ) X p).left = 𝟙 X.left ≫ _
  exact (L.scalarTestTarget_left D m E (σ.trans τ) X p).trans
    ((congrArg (fun g => p.left ≫ g) (L.functionScalarSchemeIso_trans_hom D m E σ τ)).trans
      ((Category.assoc p.left (L.functionScalarSchemeIso D m E τ).hom
        (L.functionScalarSchemeIso D m E σ).hom).symm.trans
        ((congrArg (fun g => g ≫ (L.functionScalarSchemeIso D m E σ).hom)
          (L.scalarTestTarget_left D m E τ X p).symm).trans
          ((L.scalarTestTarget_left D m E σ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)
            (L.scalarTestTarget D m E τ X p)).symm.trans
              (Category.id_comp _).symm))))

/-- Entire source MulEquiv family identity, not only individual coefficients. -/
theorem scalarTestSource_identity_equiv (X : Over (Spec (.of E))) :
    (L.scalarTestSource D m E (AlgEquiv.refl : E ≃ₐ[κ] E) X).trans
      (ScalarFiber.preIsoPoints _ (TensorScalarComponent.identityTestIso (k := κ) X)) = MulEquiv.refl _ := by
  apply MulEquiv.ext
  exact L.scalarTestSource_identity D m E X

theorem scalarTestTarget_identity_equiv (X : Over (Spec (.of E))) :
    (L.scalarTestTarget D m E (AlgEquiv.refl : E ≃ₐ[κ] E) X).trans
      (ScalarFiber.preIsoPoints _ (TensorScalarComponent.identityTestIso (k := κ) X)) = MulEquiv.refl _ := by
  apply MulEquiv.ext
  exact L.scalarTestTarget_identity D m E X

/-- Entire true scalar MulEquiv direct/iterated composition equality. -/
theorem scalarTestSource_composition_equiv (σ τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E))) :
    L.scalarTestSource D m E (σ.trans τ) X =
      (L.scalarTestSource D m E τ X).trans
        ((L.scalarTestSource D m E σ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)).trans
          (ScalarFiber.preIsoPoints _ (TensorScalarComponent.compositionTestIso σ τ X))) := by
  apply MulEquiv.ext
  exact L.scalarTestSource_composition D m E σ τ X

theorem scalarTestTarget_composition_equiv (σ τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E))) :
    L.scalarTestTarget D m E (σ.trans τ) X =
      (L.scalarTestTarget D m E τ X).trans
        ((L.scalarTestTarget D m E σ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)).trans
          (ScalarFiber.preIsoPoints _ (TensorScalarComponent.compositionTestIso σ τ X))) := by
  apply MulEquiv.ext
  exact L.scalarTestTarget_composition D m E σ τ X

/-- Iterated scalar group points keep the whole Pi square. -/
theorem scalarTest_composition_pi (σ τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    L.scalarTestTarget D m E σ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)
      (L.scalarTestTarget D m E τ X (p ≫ L.functionGroupMap D m E)) =
    L.scalarTestSource D m E σ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)
      (L.scalarTestSource D m E τ X p) ≫ L.functionGroupMap D m E := by
  rw [scalarTest_pi, scalarTest_pi]

/-- Same finite actor and complete coefficient twist on the entire iterated target test map. -/
theorem scalarTestTarget_composition_finiteActor (σ τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    (L.scalarTestTarget D m E σ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)
      (L.scalarTestTarget D m E τ X p)).left =
    p.left ≫ Spec.map (CommRingCat.ofHom (FiniteFunctionGroup.coefficientTwist
      (C := L.extendedComponentGroup D m E) (σ.trans τ).toRingEquiv).toRingHom) ≫
      (L.finiteActorIso D m E (L.finiteRestriction D m E (σ.trans τ).symm)).hom.left := by
  have h := congrArg (fun q => q.left) (L.scalarTestTarget_composition D m E σ τ X p)
  change (L.scalarTestTarget D m E (σ.trans τ) X p).left = 𝟙 X.left ≫ _ at h
  exact (h.trans (Category.id_comp _)).symm.trans
    (L.scalarTestTarget_finiteActor D m E (σ.trans τ) X p)
section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Two-step scalar points fix the same entire canonical reflected target point. -/
theorem scalarTargetPoints_composition_reflection (σ τ : E ≃ₐ[κ] E)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    let p := L.extendedGeometricPointMap D m E (L.reflectionGeometricGroupPoint D m j A
      (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) ≫ L.functionGroupMap D m E
    L.scalarTargetPoints D m E σ (L.scalarTargetPoints D m E τ p) = p := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  dsimp only
  rw [scalarTargetPoints_reflection, scalarTargetPoints_reflection]
end Reflections
end LocalDensityMass.BasedLattice
