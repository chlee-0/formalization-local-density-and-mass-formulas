import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints
import LocalDensityMass.Geometry.Components.ComponentSchemes.FiniteFunctionComponentGroupCore
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentPointGroup

/-! Literal field coordinates and complete finite-function evaluation reflect
whole scheme group diagrams. No algebraic closedness or reducedness input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ComponentAffine
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k R B : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]

/-- The literal same-field affine test is canonically the terminal test. -/
def sameFieldTestIso : AffineEtaleReduction.affine (A := k) k ≅ 𝟙_ (Over (Spec (.of k))) :=
  ScalarFiber.testMapIso (GroupFiberNeighborhood.scalarBaseMap (A := k) k) (𝟙 _)
    (Spec.map_id _)

/-- Both coordinate conventions retain the entire Spec map. -/
theorem sameFieldTest_coordinates (p : 𝟙_ (Over (Spec (.of k))) ⟶ AffineEtaleReduction.affine (A := k) R) :
    AffineEtaleReduction.coordinates R ((sameFieldTestIso (k := k)).hom ≫ p) = fieldPointCoordinates p := by
  apply AlgHom.ext
  intro r
  change (Spec.preimage (𝟙 _ ≫ p.left)).hom r = (Spec.preimage p.left).hom r
  rw [Category.id_comp]

/-- Full field-point postcomposition retains every algebra coefficient. -/
theorem fieldPointCoordinates_postcompose
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ AffineEtaleReduction.affine (A := k) R) (θ : B →ₐ[k] R) :
    fieldPointCoordinates (p ≫ AffineEtaleReduction.affineMap θ) = (fieldPointCoordinates p).comp θ := by
  apply AlgHom.ext
  intro b
  have h : CommRingCat.ofHom (fieldPointCoordinates (p ≫ AffineEtaleReduction.affineMap θ)).toRingHom =
      CommRingCat.ofHom ((fieldPointCoordinates p).comp θ).toRingHom := by
    apply Spec.map_injective
    rw [fieldPointCoordinates_spec]
    change p.left ≫ Spec.map (CommRingCat.ofHom θ.toRingHom) =
      Spec.map (CommRingCat.ofHom ((fieldPointCoordinates p).toRingHom.comp θ.toRingHom))
    rw [CommRingCat.ofHom_comp, Spec.map_comp, fieldPointCoordinates_spec]
  exact congrArg (fun f : CommRingCat.of B ⟶ CommRingCat.of k => f b) h

variable [GrpObj (AffineEtaleReduction.affine (A := k) R)]
/-- Field-test group identity has the entire extracted counit. -/
theorem fieldPointCoordinates_one :
    fieldPointCoordinates (1 : 𝟙_ (Over (Spec (.of k))) ⟶ AffineEtaleReduction.affine (A := k) R) =
      AffineEtaleReduction.counit (A := k) R := by
  rw [← sameFieldTest_coordinates, MonObj.comp_one]
  rfl

/-- Genuine field point multiplication retains the whole tensor comultiplication. -/
theorem fieldPointCoordinates_mul
    (p q : 𝟙_ (Over (Spec (.of k))) ⟶ AffineEtaleReduction.affine (A := k) R) :
    fieldPointCoordinates (p*q) =
      (Algebra.TensorProduct.productMap (fieldPointCoordinates p) (fieldPointCoordinates q)).comp
        (AffineEtaleReduction.comultiplication (A := k) R) := by
  rw [← sameFieldTest_coordinates, MonObj.comp_mul, AffineEtaleReduction.coordinates_mul,
    sameFieldTest_coordinates, sameFieldTest_coordinates]
  rfl
end LocalDensityMass.ComponentAffine

namespace LocalDensityMass.FiniteFunctionGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k C B : Type u} [Field k] [Fintype C] [DecidableEq C] [Group C]
  [CommRing B] [Algebra k B] [GrpObj (AffineEtaleReduction.affine (A := k) B)]
local instance reflectedFunctionGroup : GrpObj (AffineEtaleReduction.affine (A := k) (C → k)) :=
  schemeGroup (k := k) (C := C)

omit [Group C] [GrpObj (AffineEtaleReduction.affine (A := k) B)] in
/-- Whole pair tensor values are recovered from ALL ordinary function evaluations. -/
theorem pair_map_evaluation (θ : B →ₐ[k] (C → k)) (w : B ⊗[k] B) (c d : C) :
    (pairEquiv (k := k) (C := C)) (Algebra.TensorProduct.map θ θ w) (c,d) =
      Algebra.TensorProduct.productMap ((Pi.evalAlgHom k (fun _ : C => k) c).comp θ)
        ((Pi.evalAlgHom k (fun _ : C => k) d).comp θ) w := by
  exact (ComponentAffine.pairEvaluation θ
    ((pairEquiv (k := k) (C := C)).toAlgHom.comp (Algebra.TensorProduct.map θ θ))
    (fun b t c d => by
      change (pairEquiv (k := k) (C := C)) (Algebra.TensorProduct.map θ θ (b ⊗ₜ[k] t)) (c,d) = _
      rw [Algebra.TensorProduct.map_tmul, mixedEquiv_tmul]) c d w).symm

/-- All identity/product evaluations reflect the entire scheme group diagrams.
Source consumers derive these evaluations from point group maps. -/
theorem isMonHom_of_evaluations (θ : B →ₐ[k] (C → k))
    (h1 : (counit (k := k) (C := C)).comp θ = AffineEtaleReduction.counit (A := k) B)
    (hmul : ∀ c d : C,
      (Algebra.TensorProduct.productMap ((Pi.evalAlgHom k (fun _ : C => k) c).comp θ)
        ((Pi.evalAlgHom k (fun _ : C => k) d).comp θ)).comp
          (AffineEtaleReduction.comultiplication (A := k) B) =
      (Pi.evalAlgHom k (fun _ : C => k) (c*d)).comp θ) :
    IsMonHom (AffineEtaleReduction.affineMap θ) := by
  apply ComponentAffine.isMonHom_from_coordinates θ
    (AffineEtaleReduction.counit (A := k) B) (AffineEtaleReduction.comultiplication (A := k) B)
    (ComponentAffine.extracted_counit) (ComponentAffine.extracted_comultiplication)
  · rw [extracted_counit_eq]
    exact h1
  · rw [extracted_comultiplication_eq]
    apply AlgHom.ext
    intro b
    apply (pairEquiv (k := k) (C := C)).injective
    funext p
    rcases p with ⟨c,d⟩
    change (pairEquiv (k := k) (C := C)) ((comultiplication (k := k) (C := C)) (θ b)) (c,d) =
      (pairEquiv (k := k) (C := C))
        (Algebra.TensorProduct.map θ θ (AffineEtaleReduction.comultiplication (A := k) B b)) (c,d)
    rw [comultiplication_coefficient, pair_map_evaluation]
    exact (congrArg (fun f : B →ₐ[k] k => f b) (hmul c d)).symm
end LocalDensityMass.FiniteFunctionGroup
