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

/-- WHOLE three-scalar native source point coherence on EVERY scheme test. -/
theorem scalarTestSource_triple (σ τ υ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    L.scalarTestSource D m E (σ.trans (τ.trans υ)) X p =
      (ScalarFiber.preIsoPoints _ (TensorScalarComponent.tripleTestIso σ τ υ X))
        (L.scalarTestSource D m E σ
          (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X))
          (L.scalarTestSource D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)
            (L.scalarTestSource D m E υ X p))) := by
  apply Over.OverMorphism.ext
  let q := L.scalarTestSource D m E υ X p
  let r := L.scalarTestSource D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X) q
  let t := L.scalarTestSource D m E σ
    (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)) r
  change (L.scalarTestSource D m E (σ.trans (τ.trans υ)) X p).left =
    𝟙 X.left ≫ t.left
  exact ScalarFiber.comp_three_eq_of_comp
    (L.scalarTestSource_left D m E (σ.trans (τ.trans υ)) X p)
    (L.scalarTestSource_left D m E υ X p)
    (L.scalarTestSource_left D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X) q)
    (L.scalarTestSource_left D m E σ
      (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ)
        (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)) r)
    (L.scalarSchemeIso_trans_hom D m E σ (τ.trans υ))
    (L.scalarSchemeIso_trans_hom D m E τ υ)

/-- ENTIRE retained native source point MulEquiv family three-scalar equation. -/
theorem scalarTestSource_triple_equiv (σ τ υ : E ≃ₐ[κ] E) (X : Over (Spec (.of E))) :
    L.scalarTestSource D m E (σ.trans (τ.trans υ)) X =
      (L.scalarTestSource D m E υ X).trans
        ((L.scalarTestSource D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)).trans
          ((L.scalarTestSource D m E σ
            (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X))).trans
            (ScalarFiber.preIsoPoints _ (TensorScalarComponent.tripleTestIso σ τ υ X)))) := by
  apply MulEquiv.ext
  exact L.scalarTestSource_triple D m E σ τ υ X

end LocalDensityMass.BasedLattice
