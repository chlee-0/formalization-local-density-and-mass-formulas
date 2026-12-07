import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteFunctionGroupReflection
import LocalDensityMass.Foundations.FiniteGroups.FiniteFunctionPointLabels
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernel

/-! Whole finite-function pullbacks of genuine finite group homomorphisms. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteFunctionGroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {k C D : Type u} [Field k] [Group C] [Group D]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
local instance mapSourceGroup : GrpObj (AffineEtaleReduction.affine (A := k) (C → k)) := schemeGroup
local instance mapTargetGroup : GrpObj (AffineEtaleReduction.affine (A := k) (D → k)) := schemeGroup

def homAlgebra (f : C →* D) : (D → k) →ₐ[k] (C → k) where
  toFun h c := h (f c)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem homAlgebra_pair (f : C →* D) (w : (D → k) ⊗[k] (D → k)) (c d : C) :
    (pairEquiv (k := k) (C := C)) (Algebra.TensorProduct.map (homAlgebra (k := k) f) (homAlgebra (k := k) f) w) (c,d) =
      (pairEquiv (k := k) (C := D)) w (f c,f d) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero,Pi.zero_apply]
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | tmul h t => rw [Algebra.TensorProduct.map_tmul,mixedEquiv_tmul,mixedEquiv_tmul]; rfl

def homScheme (f : C →* D) : AffineEtaleReduction.affine (A := k) (C → k) ⟶
    AffineEtaleReduction.affine (A := k) (D → k) := AffineEtaleReduction.affineMap (homAlgebra (k := k) f)

theorem homScheme_isMonHom (f : C →* D) : IsMonHom (homScheme (k := k) f) := by
  apply ComponentAffine.isMonHom_from_coordinates (homAlgebra (k := k) f)
    (counit (k := k) (C := D)) (comultiplication (k := k) (C := D)) schemeGroup_unit schemeGroup_multiplication
  · rw [extracted_counit_eq]
    apply AlgHom.ext
    intro h
    exact congrArg h f.map_one
  · rw [extracted_comultiplication_eq]
    apply AlgHom.ext
    intro h
    apply (pairEquiv (k := k) (C := C)).injective
    funext p
    rcases p with ⟨c,d⟩
    change (pairEquiv (k := k) (C := C)) ((comultiplication (k := k) (C := C)) (homAlgebra (k := k) f h)) (c,d) =
      (pairEquiv (k := k) (C := C)) (Algebra.TensorProduct.map (homAlgebra (k := k) f) (homAlgebra (k := k) f) ((comultiplication (k := k) (C := D)) h)) (c,d)
    rw [comultiplication_coefficient,homAlgebra_pair,comultiplication_coefficient]
    exact congrArg h (f.map_mul c d)

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem homScheme_evaluation (f : C →* D) (c : C) :
    AffineEtaleReduction.affineMap (Pi.evalAlgHom k (fun _ => k) c) ≫ homScheme (k := k) f =
      AffineEtaleReduction.affineMap (Pi.evalAlgHom k (fun _ => k) (f c)) := by
  rw [homScheme,← AffineEtaleReduction.affineMap_comp]
  rfl

omit [Group C] [Fintype C] [DecidableEq C] in
/-- Whole finite function coefficients detect maps out of a constant scheme. -/
theorem maps_ext {B : Type u} [CommRing B] [Algebra k B]
    (f g : AffineEtaleReduction.affine (A := k) (C → k) ⟶ AffineEtaleReduction.affine (A := k) B)
    (h : ∀ c : C, AffineEtaleReduction.affineMap (Pi.evalAlgHom k (fun _ => k) c) ≫ f =
      AffineEtaleReduction.affineMap (Pi.evalAlgHom k (fun _ => k) c) ≫ g) : f = g := by
  apply (AffineEtaleReduction.coordinatesEquiv B).injective
  apply AlgHom.ext
  intro b
  funext c
  have hc := congrArg (fun p => AffineEtaleReduction.coordinates B p b) (h c)
  rw [← AffineEtaleReduction.affineMap_coordinates B f,← AffineEtaleReduction.affineMap_coordinates B g,
    ← AffineEtaleReduction.affineMap_comp,← AffineEtaleReduction.affineMap_comp,
    AffineEtaleReduction.coordinates_affineMap,AffineEtaleReduction.coordinates_affineMap] at hc
  exact hc

def labelHom (f : AffineEtaleReduction.affine (A := k) (C → k) ⟶
    AffineEtaleReduction.affine (A := k) (D → k)) [IsMonHom f] : C →* D :=
  (evaluationPointEquiv (E := k) (C := D)).symm.toMonoidHom.comp
    ((GroupSchemeKernel.pointHom f (𝟙_ _)).comp (evaluationPointEquiv (E := k) (C := C)).toMonoidHom)

theorem labelHom_evaluation (f : AffineEtaleReduction.affine (A := k) (C → k) ⟶
    AffineEtaleReduction.affine (A := k) (D → k)) [IsMonHom f] (c : C) :
    AffineEtaleReduction.affineMap (Pi.evalAlgHom k (fun _ => k) c) ≫ f =
      AffineEtaleReduction.affineMap (Pi.evalAlgHom k (fun _ => k) (labelHom f c)) := by
  have h := (evaluationPointEquiv (E := k) (C := D)).apply_symm_apply
    (GroupSchemeKernel.pointHom f (𝟙_ _) (evaluationPoint (E := k) c))
  have hh := congrArg (fun p => (ComponentAffine.sameFieldTestIso (k := k)).hom ≫ p) h
  dsimp only [GroupSchemeKernel.pointHom,MonoidHom.coe_mk,OneHom.coe_mk,evaluationPoint] at hh
  simp only [← Category.assoc] at hh
  exact hh.symm

end LocalDensityMass.FiniteFunctionGroup
