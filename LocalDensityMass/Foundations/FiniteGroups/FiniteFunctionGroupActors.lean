import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints
import LocalDensityMass.Geometry.Components.ComponentSchemes.FiniteFunctionComponentGroupCore

/-! Finite-group automorphisms act on the retained finite-function Hopf
algebra and scheme group. Complete tensors retain the operations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.FiniteFunctionGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k C : Type u} [Field k] [Fintype C] [DecidableEq C] [Group C]
local instance actorSchemeGroup : GrpObj (AffineEtaleReduction.affine (A := k) (C → k)) := schemeGroup

/-- Precomposition by an automorphism of the finite group. -/
def actorAlgebra (a : MulAut C) : (C → k) ≃ₐ[k] (C → k) where
  toFun f c := f (a c)
  invFun f c := f (a.symm c)
  left_inv f := by funext c; exact congrArg f (a.apply_symm_apply c)
  right_inv f := by funext c; exact congrArg f (a.symm_apply_apply c)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

omit [Fintype C] [DecidableEq C] in
theorem actorAlgebra_apply (a : MulAut C) (f : C → k) (c : C) :
    actorAlgebra (k := k) a f c = f (a c) := rfl

omit [Fintype C] [DecidableEq C] in
theorem actorAlgebra_counit (a : MulAut C) :
    (counit (k := k) (C := C)).comp (actorAlgebra (k := k) a).toAlgHom = counit := by
  apply AlgHom.ext
  intro f
  change f (a 1) = f 1
  rw [map_one]

omit [Fintype C] [DecidableEq C] in
theorem actorAlgebra_antipode (a : MulAut C) :
    (antipode (k := k) (C := C)).comp (actorAlgebra (k := k) a).toAlgHom =
      (actorAlgebra (k := k) a).toAlgHom.comp antipode := by
  apply AlgHom.ext
  intro f
  funext c
  change f (a c⁻¹) = f (a c)⁻¹
  rw [map_inv]

/-- Every tensor coefficient is reindexed by the same actor in both factors. -/
theorem actorAlgebra_pair (a : MulAut C) (w : (C → k) ⊗[k] (C → k)) (c d : C) :
    (pairEquiv (k := k) (C := C)) (Algebra.TensorProduct.map (actorAlgebra (k := k) a).toAlgHom
      (actorAlgebra (k := k) a).toAlgHom w) (c,d) = (pairEquiv (k := k) (C := C)) w (a c,a d) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul f g => rw [Algebra.TensorProduct.map_tmul, mixedEquiv_tmul, mixedEquiv_tmul]; rfl

/-- Whole Hopf product diagram, reflected by the full function tensor equivalence. -/
theorem actorAlgebra_comultiplication (a : MulAut C) :
    (comultiplication (k := k) (C := C)).comp (actorAlgebra (k := k) a).toAlgHom =
      (Algebra.TensorProduct.map (actorAlgebra (k := k) a).toAlgHom
        (actorAlgebra (k := k) a).toAlgHom).comp comultiplication := by
  apply AlgHom.ext
  intro f
  apply (pairEquiv (k := k) (C := C)).injective
  funext p
  rcases p with ⟨c,d⟩
  change (pairEquiv (k := k) (C := C)) ((comultiplication (k := k) (C := C)) (actorAlgebra (k := k) a f)) (c,d) =
    (pairEquiv (k := k) (C := C)) (Algebra.TensorProduct.map (actorAlgebra (k := k) a).toAlgHom
      (actorAlgebra (k := k) a).toAlgHom ((comultiplication (k := k) (C := C)) f)) (c,d)
  rw [comultiplication_coefficient, actorAlgebra_pair, comultiplication_coefficient]
  change f (a (c*d)) = f (a c * a d)
  rw [map_mul]

/-- Over-k scheme automorphism of the RETAINED function group. -/
def actorIso (a : MulAut C) :
    AffineEtaleReduction.affine (A := k) (C → k) ≅ AffineEtaleReduction.affine (A := k) (C → k) :=
  ComponentAffine.algebraIso (actorAlgebra (k := k) a)

theorem actorIso_isMonHom (a : MulAut C) : IsMonHom (actorIso (k := k) a).hom := by
  apply ComponentAffine.isMonHom_from_coordinates (actorAlgebra (k := k) a).toAlgHom
    (counit (k := k) (C := C)) comultiplication schemeGroup_unit schemeGroup_multiplication
  · rw [extracted_counit_eq]
    exact actorAlgebra_counit a
  · rw [extracted_comultiplication_eq]
    exact actorAlgebra_comultiplication a

theorem actorIso_inv_isMonHom (a : MulAut C) : IsMonHom (actorIso (k := k) a).inv := by
  letI := actorIso_isMonHom (k := k) a
  infer_instance

/-- Every scheme test obtains a point MulEquiv, with the group structure. -/
def actorPoints (a : MulAut C) (X : Over (Spec (.of k))) :
    (X ⟶ AffineEtaleReduction.affine (A := k) (C → k)) ≃*
      (X ⟶ AffineEtaleReduction.affine (A := k) (C → k)) := by
  letI := actorIso_isMonHom (k := k) a
  exact ScalarFiber.postIsoPoints (actorIso (k := k) a) X

theorem actorPoints_left (a : MulAut C) (X : Over (Spec (.of k)))
    (p : X ⟶ AffineEtaleReduction.affine (A := k) (C → k)) :
    (actorPoints a X p).left = p.left ≫ Spec.map (CommRingCat.ofHom (actorAlgebra (k := k) a).toRingHom) := rfl

/-- Full ALL-test coordinates, including nonaffine tests, keep literal precomposition. -/
theorem actorPoints_coordinates (a : MulAut C) (X : Over (Spec (.of k)))
    (p : X ⟶ AffineEtaleReduction.affine (A := k) (C → k)) :
    NaiveOrthogonal.affineOverHomEquiv (C → k) X (actorPoints a X p) =
      (NaiveOrthogonal.affineOverHomEquiv (C → k) X p).comp (actorAlgebra (k := k) a).toAlgHom := by
  exact ComponentAffine.coordinates_spec_comp (C → k) (C → k) X p _

omit [Fintype C] [DecidableEq C] in
theorem actorAlgebra_one : actorAlgebra (k := k) (1 : MulAut C) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro f
  rfl

omit [Fintype C] [DecidableEq C] in
/-- Ring pullbacks reverse actor multiplication; the Spec scheme action is covariant. -/
theorem actorAlgebra_mul (a b : MulAut C) :
    actorAlgebra (k := k) (a*b) = (actorAlgebra (k := k) a).trans (actorAlgebra (k := k) b) := by
  apply AlgEquiv.ext
  intro f
  rfl

omit [Fintype C] [DecidableEq C] in
theorem actorIso_one : (actorIso (k := k) (1 : MulAut C)).hom = 𝟙 _ := by
  change AffineEtaleReduction.affineMap (actorAlgebra (k := k) (1 : MulAut C)).toAlgHom = _
  rw [actorAlgebra_one]
  apply Over.OverMorphism.ext
  exact Spec.map_id _

omit [Fintype C] [DecidableEq C] in
theorem actorIso_mul (a b : MulAut C) :
    (actorIso (k := k) (a*b)).hom = (actorIso (k := k) b).hom ≫ (actorIso (k := k) a).hom := by
  change AffineEtaleReduction.affineMap (actorAlgebra (k := k) (a*b)).toAlgHom =
    AffineEtaleReduction.affineMap (actorAlgebra (k := k) b).toAlgHom ≫
      AffineEtaleReduction.affineMap (actorAlgebra (k := k) a).toAlgHom
  rw [← AffineEtaleReduction.affineMap_comp, actorAlgebra_mul]
  rfl

/-- The scheme actor induces a representation on every test point group. -/
def actorPointRepresentation (X : Over (Spec (.of k))) :
    MulAut C →* MulAut (X ⟶ AffineEtaleReduction.affine (A := k) (C → k)) where
  toFun a := actorPoints a X
  map_one' := by
    apply MulEquiv.ext
    intro p
    change p ≫ (actorIso (k := k) 1).hom = p
    rw [actorIso_one, Category.comp_id]
  map_mul' a b := by
    apply MulEquiv.ext
    intro p
    change p ≫ (actorIso (k := k) (a*b)).hom =
      (p ≫ (actorIso (k := k) b).hom) ≫ (actorIso (k := k) a).hom
    rw [actorIso_mul, Category.assoc]

omit [Fintype C] [DecidableEq C] [Group C] in
/-- Coefficient twist, kept separate from the E-linear finite actor. -/
def coefficientTwist (τ : k ≃+* k) : (C → k) ≃+* (C → k) where
  toFun f c := τ (f c)
  invFun f c := τ.symm (f c)
  left_inv f := by funext c; exact τ.symm_apply_apply (f c)
  right_inv f := by funext c; exact τ.apply_symm_apply (f c)
  map_mul' f g := by funext c; exact τ.map_mul (f c) (g c)
  map_add' f g := by funext c; exact τ.map_add (f c) (g c)

omit [Fintype C] [DecidableEq C] in
/-- Coefficient twists commute with full finite class reindexing. -/
theorem coefficientTwist_actor (τ : k ≃+* k) (a : MulAut C) :
    (actorAlgebra (k := k) a).toRingEquiv.trans (coefficientTwist (C := C) τ) =
      (coefficientTwist (C := C) τ).trans (actorAlgebra (k := k) a).toRingEquiv := by
  apply RingEquiv.ext
  intro f
  rfl
end LocalDensityMass.FiniteFunctionGroup
