import TauCeti.Algebra.Bialgebra.ComoduleAlgebra
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
import Mathlib.AlgebraicGeometry.AffineScheme

/-! # The affine orbit coordinate and rational translations

The right coaction gives a right action on affine schemes. The orbit map
at x is evaluation of its first tensor factor at x. These orbit-map identities apply without reducedness, finiteness, algebraic
closedness or characteristic assumptions. They are used in the proof of Milne 17.64.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineOrbitMap

universe u

noncomputable section

variable {R H A : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- Evaluation of the first tensor factor at the rational point. -/
def evalTensor (x : A →ₐ[R] R) : A ⊗[R] H →ₐ[R] H :=
  Algebra.TensorProduct.productMap ((Algebra.ofId R H).comp x) (AlgHom.id R H)

omit [ComoduleAlgebra R H A] in
@[simp] theorem evalTensor_tmul (x : A →ₐ[R] R) (a : A) (h : H) :
    evalTensor x (a ⊗ₜ[R] h) = x a • h := by
  simp [evalTensor, Algebra.smul_def]

/-- The coordinate map q_x of the affine orbit morphism. -/
def orbitAlgHom (x : A →ₐ[R] R) : A →ₐ[R] H :=
  (evalTensor x).comp (ComoduleAlgebra.coactAlgHom R H A)

/-- The affine scheme morphism Spec H → Spec A. -/
def orbitMap (x : A →ₐ[R] R) :
    Spec (CommRingCat.of H) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (orbitAlgHom x).toRingHom)

/-- Pullback by rational right translation on the affine scheme Spec A. -/
def translationAlgHom (g : WithConv (H →ₐ[R] R)) : A →ₐ[R] A :=
  (Algebra.TensorProduct.productMap (AlgHom.id R A)
    ((Algebra.ofId R A).comp g.ofConv)).comp (ComoduleAlgebra.coactAlgHom R H A)

/-- Translation on functions is the existing convolution action of the comodule. -/
theorem translationAlgHom_apply (g : WithConv (H →ₐ[R] R)) (a : A) :
    translationAlgHom g a = Comodule.convolutionAction (M := A)
      (WithConv.toConv g.ofConv.toLinearMap) a := by
  change (Algebra.TensorProduct.productMap (AlgHom.id R A)
    ((Algebra.ofId R A).comp g.ofConv)) (Comodule.coact (R := R) (C := H) a) = _
  rw [Comodule.convolutionAction_apply]
  generalize Comodule.coact (R := R) (C := H) a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul b h => simp [Algebra.smul_def, mul_comm]

/-- The identity rational point acts identically. -/
@[simp] theorem translationAlgHom_one :
    translationAlgHom (A := A) (1 : WithConv (H →ₐ[R] R)) = AlgHom.id R A := by
  ext a
  rw [translationAlgHom_apply, AlgHom.toLinearMap_convOne, map_one]
  rfl

/-- Composition of rational translation pullbacks uses the convolution product. -/
theorem translationAlgHom_mul (g h : WithConv (H →ₐ[R] R)) :
    translationAlgHom (A := A) (g * h) =
      (translationAlgHom g).comp (translationAlgHom h) := by
  ext a
  simp only [AlgHom.comp_apply, translationAlgHom_apply, AlgHom.toLinearMap_convMul,
    map_mul, Module.End.mul_apply]

/-- Every rational translation is an algebra automorphism; its inverse
is translation by the inverse group point. -/
def translationAlgEquiv (g : WithConv (H →ₐ[R] R)) : A ≃ₐ[R] A :=
  { translationAlgHom g with
    invFun := translationAlgHom g⁻¹
    left_inv := fun a => by
      change ((translationAlgHom (A := A) g⁻¹).comp (translationAlgHom g)) a = a
      rw [← translationAlgHom_mul, inv_mul_cancel, translationAlgHom_one]
      rfl
    right_inv := fun a => by
      change ((translationAlgHom (A := A) g).comp (translationAlgHom g⁻¹)) a = a
      rw [← translationAlgHom_mul, mul_inv_cancel, translationAlgHom_one]
      rfl }

/-- Evaluating the orbit map at a rational group point gives the
translated base point, with the right-action convention. -/
theorem point_comp_orbitAlgHom (x : A →ₐ[R] R) (g : WithConv (H →ₐ[R] R)) :
    g.ofConv.comp (orbitAlgHom x) = x.comp (translationAlgHom g) := by
  ext a
  change g.ofConv (evalTensor x (Comodule.coact (R := R) (C := H) a)) =
    x ((Algebra.TensorProduct.productMap (AlgHom.id R A)
      ((Algebra.ofId R A).comp g.ofConv)) (Comodule.coact (R := R) (C := H) a))
  generalize Comodule.coact (R := R) (C := H) a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul b h => simp [evalTensor]

/-- The orbit map sends the identity group point to the base point. -/
theorem counit_comp_orbitAlgHom (x : A →ₐ[R] R) :
    (Bialgebra.counitAlgHom R H).comp (orbitAlgHom x) = x := by
  ext a
  have h := congrArg (fun t : A ⊗[R] R =>
    TensorProduct.rid R R (TensorProduct.map x.toLinearMap LinearMap.id t))
    (Comodule.lTensor_counit_coact (R := R) (C := H) a)
  have heval (t : A ⊗[R] H) :
      (Bialgebra.counitAlgHom R H) (evalTensor x t) =
      TensorProduct.rid R R (TensorProduct.map x.toLinearMap LinearMap.id
        (Coalgebra.counit.lTensor A t)) := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul b c => simp [Algebra.smul_def, mul_comm]
  change (Bialgebra.counitAlgHom R H)
    (evalTensor x (Comodule.coact (R := R) (C := H) a)) = x a
  rw [heval]
  simpa using h

/-- The orbit coordinate respects the coactions. This is the algebraic
identity that later induces the coaction on the reduced orbit closure. -/
theorem orbitAlgHom_coact (x : A →ₐ[R] R) (a : A) :
    TensorProduct.map (orbitAlgHom x).toLinearMap (LinearMap.id : H →ₗ[R] H)
        (Comodule.coact (R := R) (C := H) a) =
      Coalgebra.comul (orbitAlgHom x a) := by
  let F : A ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
    (TensorProduct.lid R (H ⊗[R] H)).toLinearMap.comp
      (x.toLinearMap.rTensor (H ⊗[R] H))
  have hleft (t : A ⊗[R] H) :
      F (TensorProduct.assoc R A H H
        ((Comodule.coact (R := R) (C := H) (M := A)).rTensor H t)) =
      TensorProduct.map (orbitAlgHom x).toLinearMap (LinearMap.id : H →ₗ[R] H) t := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul b h =>
      change F (TensorProduct.assoc R A H H
        (Comodule.coact (R := R) (C := H) b ⊗ₜ[R] h)) = orbitAlgHom x b ⊗ₜ[R] h
      change _ = evalTensor x (Comodule.coact (R := R) (C := H) b) ⊗ₜ[R] h
      generalize Comodule.coact (R := R) (C := H) b = z
      induction z using TensorProduct.inductionOn with
      | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]
      | tmul b c => simp [F, TensorProduct.smul_tmul']
  have hright (t : A ⊗[R] H) :
      F (Coalgebra.comul.lTensor A t) = Coalgebra.comul (evalTensor x t) := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul b h => simp [F]
  have h := congrArg F (Comodule.coassoc_apply (R := R) (C := H) a)
  rw [hleft, hright] at h
  exact h

/-- Rational right translations commute with the orbit coordinate. -/
theorem orbitAlgHom_comp_translation (x : A →ₐ[R] R)
    (g : WithConv (H →ₐ[R] R)) :
    (orbitAlgHom x).comp (translationAlgHom g) =
      (TauCeti.HopfAlgebra.rightTranslationAlgHom g).comp (orbitAlgHom x) := by
  ext a
  let E : H ⊗[R] H →ₐ[R] H :=
    Algebra.TensorProduct.productMap (AlgHom.id R H) ((Algebra.ofId R H).comp g.ofConv)
  have hleft (t : A ⊗[R] H) :
      orbitAlgHom x ((Algebra.TensorProduct.productMap (AlgHom.id R A)
        ((Algebra.ofId R A).comp g.ofConv)) t) =
      E (TensorProduct.map (orbitAlgHom x).toLinearMap (LinearMap.id : H →ₗ[R] H) t) := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul b h => simp [E]
  change orbitAlgHom x ((Algebra.TensorProduct.productMap (AlgHom.id R A)
    ((Algebra.ofId R A).comp g.ofConv)) (Comodule.coact (R := R) (C := H) a)) =
    TauCeti.HopfAlgebra.rightTranslationAlgHom g (orbitAlgHom x a)
  rw [hleft, orbitAlgHom_coact, TauCeti.HopfAlgebra.rightTranslationAlgHom_apply]
  generalize Coalgebra.comul (R := R) (orbitAlgHom (H := H) x a) = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul b h => simp [E, Algebra.smul_def, mul_comm]

/-- Equivariance as a square of the affine scheme morphisms. -/
theorem orbitMap_translation (x : A →ₐ[R] R) (g : WithConv (H →ₐ[R] R)) :
    Spec.map (CommRingCat.ofHom
        (TauCeti.HopfAlgebra.rightTranslationAlgHom g).toRingHom) ≫ orbitMap x =
      orbitMap x ≫ Spec.map (CommRingCat.ofHom (translationAlgHom g).toRingHom) := by
  rw [orbitMap, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f : A →ₐ[R] H => Spec.map (CommRingCat.ofHom f.toRingHom))
    (orbitAlgHom_comp_translation x g).symm

/-- An invariant pulls back to its scalar value at the base point. -/
theorem orbitAlgHom_of_invariant (x : A →ₐ[R] R) {a : A}
    (ha : Comodule.coact (R := R) (C := H) a = a ⊗ₜ[R] (1 : H)) :
    orbitAlgHom x a = algebraMap R H (x a) := by
  change evalTensor x (Comodule.coact (R := R) (C := H) a) = _
  rw [ha, evalTensor_tmul, Algebra.smul_def, mul_one]

end

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.AffineOrbitMap
