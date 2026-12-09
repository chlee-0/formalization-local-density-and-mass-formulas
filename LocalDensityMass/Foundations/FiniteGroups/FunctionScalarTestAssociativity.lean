import LocalDensityMass.Foundations.FiniteGroups.ScalarTestAssociativityInstances
import LocalDensityMass.Foundations.FiniteGroups.SemilinearTestAssociativity
import LocalDensityMass.Foundations.FiniteGroups.SemilinearTestCoherenceScheme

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
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
attribute [local instance]
  testAssociativityRingCommRing
  testAssociativityRingAlgebra
  testAssociativityResidueCommRing
  testAssociativityResidueAlgebra
  testAssociativityKappaAlgebra
  testAssociativityKappaTower
  testAssociativitySourceRight
  testAssociativitySourceGroup
  testAssociativityFieldCommRing
  testAssociativityFieldRight
  testAssociativityFieldGroup
  testAssociativityTargetRight
  testAssociativityTargetModule
  testAssociativityTargetGroup
  testAssociativityClassGroup
  testAssociativityClassFinite
  testAssociativityClassFintype
  testAssociativityClassDecidable
  testAssociativityFunctionAlgebra
  testAssociativityOwnFieldGroup
  testAssociativityResidueGroup
  testAssociativityInvariantGroup

/-- WHOLE three-scalar native target point coherence on EVERY scheme test. -/
theorem scalarTestTarget_triple (σ τ υ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    L.scalarTestTarget D m E (σ.trans (τ.trans υ)) X p =
      (ScalarFiber.preIsoPoints _ (TensorScalarComponent.tripleTestIso σ τ υ X))
        (L.scalarTestTarget D m E σ
          (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X))
          (L.scalarTestTarget D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)
            (L.scalarTestTarget D m E υ X p))) := by
  apply Over.OverMorphism.ext
  let q := L.scalarTestTarget D m E υ X p
  let r := L.scalarTestTarget D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X) q
  let t := L.scalarTestTarget D m E σ
    (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)) r
  change (L.scalarTestTarget D m E (σ.trans (τ.trans υ)) X p).left =
    𝟙 X.left ≫ t.left
  exact ScalarFiber.comp_three_eq_of_comp
    (L.scalarTestTarget_left D m E (σ.trans (τ.trans υ)) X p)
    (L.scalarTestTarget_left D m E υ X p)
    (L.scalarTestTarget_left D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X) q)
    (L.scalarTestTarget_left D m E σ
      (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ)
        (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)) r)
    (L.functionScalarSchemeIso_trans_hom D m E σ (τ.trans υ))
    (L.functionScalarSchemeIso_trans_hom D m E τ υ)

/-- ENTIRE retained native target point MulEquiv family three-scalar equation. -/
theorem scalarTestTarget_triple_equiv (σ τ υ : E ≃ₐ[κ] E) (X : Over (Spec (.of E))) :
    L.scalarTestTarget D m E (σ.trans (τ.trans υ)) X =
      (L.scalarTestTarget D m E υ X).trans
        ((L.scalarTestTarget D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)).trans
          ((L.scalarTestTarget D m E σ
            (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X))).trans
            (ScalarFiber.preIsoPoints _ (TensorScalarComponent.tripleTestIso σ τ υ X)))) := by
  apply MulEquiv.ext
  exact L.scalarTestTarget_triple D m E σ τ υ X

/-- SAME finite actor and full field twist identify the complete three-step target map. -/
theorem scalarTestTarget_triple_finiteActor (σ τ υ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    (L.scalarTestTarget D m E σ
      (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X))
      (L.scalarTestTarget D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)
        (L.scalarTestTarget D m E υ X p))).left =
    p.left ≫ Spec.map (CommRingCat.ofHom (FiniteFunctionGroup.coefficientTwist
      (C := L.extendedComponentGroup D m E) (σ.trans (τ.trans υ)).toRingEquiv).toRingHom) ≫
      (L.finiteActorIso D m E (L.finiteRestriction D m E (σ.trans (τ.trans υ)).symm)).hom.left := by
  have h := congrArg (fun q => q.left) (L.scalarTestTarget_triple D m E σ τ υ X p)
  change (L.scalarTestTarget D m E (σ.trans (τ.trans υ)) X p).left = 𝟙 X.left ≫ _ at h
  let t := L.scalarTestTarget D m E σ
    (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X))
    (L.scalarTestTarget D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)
      (L.scalarTestTarget D m E υ X p))
  exact (h.trans (Category.id_comp t.left)).symm.trans
    (L.scalarTestTarget_finiteActor D m E (σ.trans (τ.trans υ)) X p)

end LocalDensityMass.BasedLattice
