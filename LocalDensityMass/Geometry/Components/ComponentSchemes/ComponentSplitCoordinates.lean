import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentClosureScalarBridge

/-! Rational point labels retain all split coefficients. Whole right
scalar recovery identifies old comparison maps with extended geometric
coordinates, without a group or coordinate model certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.Obj
namespace LocalDensityMass.ComponentCoordinates
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k E R : Type u} [Field k] [Field E] [Algebra k E] [CommRing R] [Algebra k R]
local instance nativeRight : Algebra E (R ⊗[k] E) := Algebra.TensorProduct.rightAlgebra

/-- Field evaluation on the full left geometric tensor, from a right point. -/
def leftCoordinates (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (R ⊗[k] E))) :
    E ⊗[k] R →ₐ[E] E :=
  (ComponentAffine.fieldPointCoordinates p).comp (Algebra.TensorProduct.commRight k E R).toAlgHom

/-- Right/left Spec class, retaining the whole point. -/
def leftClass (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (R ⊗[k] E))) :
    ConnectedComponents (PrimeSpectrum (E ⊗[k] R)) :=
  ClopenComponents.homeoEquivalence (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.commRight k E R).symm.toRingEquiv) (ComponentPointGroup.pointClass _ p)

/-- Entire field evaluation kernel is the same point class. -/
theorem leftCoordinates_class
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (R ⊗[k] E))) :
    ConnectedComponents.mk (PrimeSpectrum.comap (leftCoordinates p).toRingHom ⟨⊥, inferInstance⟩) = leftClass p := by
  change ConnectedComponents.mk (PrimeSpectrum.comap (Algebra.TensorProduct.commRight k E R).toRingHom
    (PrimeSpectrum.comap (ComponentAffine.fieldPointCoordinates p).toRingHom ⟨⊥, inferInstance⟩)) = _
  have h := congrArg (fun f : Spec (.of E) ⟶ Spec (.of (R ⊗[k] E)) => f (IsLocalRing.closedPoint E))
    (ComponentAffine.fieldPointCoordinates_spec p)
  have hz : (⟨⊥, inferInstance⟩ : PrimeSpectrum E) = IsLocalRing.closedPoint E := Subsingleton.elim _ _
  rw [hz]
  change ConnectedComponents.mk (PrimeSpectrum.comap (Algebra.TensorProduct.commRight k E R).toRingHom
    ((Spec.map (CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates p).toRingHom)) (IsLocalRing.closedPoint E))) = _
  dsimp only at h
  rw [h]
  rfl

/-- Every split function is evaluated at its component label. -/
theorem split_evaluation [Finite (ConnectedComponents (PrimeSpectrum (E ⊗[k] R)))]
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (R ⊗[k] E)))
    (f : ConnectedComponents (PrimeSpectrum (E ⊗[k] R)) → E) :
    leftCoordinates p (GeometricSplitComparison.comparison f) = f (leftClass p) := by
  letI := Fintype.ofFinite (ConnectedComponents (PrimeSpectrum (E ⊗[k] R)))
  letI := connectedComponents_discrete (PrimeSpectrum (E ⊗[k] R))
  change leftCoordinates p (FiniteComponentIdempotents.splitAlgebraMap
    ConnectedComponents.mk ConnectedComponents.continuous_coe f) = _
  rw [FiniteComponentIdempotents.splitAlgebraMap_evaluation, leftCoordinates_class]
section ScalarMap
variable {B : Type u} [CommRing B] [Algebra k B]
local instance nativeRightB : Algebra E (B ⊗[k] E) := Algebra.TensorProduct.rightAlgebra

/-- Whole tensor-Spec coordinate orientation commutes with literal scalar extension. -/
theorem commRight_scalarMap (θ : B →ₐ[k] R) (z : B ⊗[k] E) :
    Algebra.TensorProduct.commRight k E R (ComponentSplitField.scalarMap (K := E) θ
      ((Algebra.TensorProduct.commRight k E B).symm z)) =
    ComponentAffineField.coordinateMap E θ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a => rfl

/-- Entire right scalar evaluation is the same left tensor comparison evaluation. -/
theorem right_scalar_evaluation
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (R ⊗[k] E)))
    (θ : B →ₐ[k] R) (z : B ⊗[k] E) :
    ComponentAffine.fieldPointCoordinates p (ComponentAffineField.coordinateMap E θ z) =
      leftCoordinates p (ComponentSplitField.scalarMap (K := E) θ
        ((Algebra.TensorProduct.commRight k E B).symm z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a => rfl
end ScalarMap
end LocalDensityMass.ComponentCoordinates

namespace LocalDensityMass.ComponentRecovery
universe u
variable {k J E B S C R : Type u} [Field k] [Field J] [Field E]
  [Algebra k J] [Algebra k E] [Algebra J E] [IsScalarTower k J E]
  [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
  [CommRing C] [Algebra J C] [CommRing R] [Algebra J R]
local instance recoveryRightB : Algebra E (B ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance recoveryRightC : Algebra E (C ⊗[J] E) := Algebra.TensorProduct.rightAlgebra
local instance recoveryRightS : Algebra E (S ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance recoveryRightR : Algebra E (R ⊗[J] E) := Algebra.TensorProduct.rightAlgebra

/-- Direct right scalar recovery from the geometric equivalence. -/
def rightExtend (e : J ⊗[k] B ≃ₐ[J] C) : B ⊗[k] E ≃ₐ[E] C ⊗[J] E :=
  (Algebra.TensorProduct.commRight k E B).symm.trans
    ((ComponentClosureScalar.extend (E := E) e).trans (Algebra.TensorProduct.commRight J E C))

theorem rightExtend_tmul (e : J ⊗[k] B ≃ₐ[J] C) (b : B) (a : E) :
    rightExtend (E := E) e (b ⊗ₜ[k] a) = e (1 ⊗ₜ[k] b) ⊗ₜ[J] a := by
  change Algebra.TensorProduct.commRight J E C
    (ComponentClosureScalar.extend (E := E) e (a ⊗ₜ[k] b)) = _
  rw [ComponentClosureScalar.extend_tmul]
  rfl

/-- Entire comparison square on all right tensors. No new comparison is substituted. -/
theorem rightExtend_square (e : J ⊗[k] B ≃ₐ[J] C) (s : J ⊗[k] S ≃ₐ[J] R)
    (φ : B →ₐ[k] S) (θ : C →ₐ[J] R)
    (h : s.toAlgHom.comp (ComponentSplitField.scalarMap (K := J) φ) = θ.comp e.toAlgHom)
    (z : B ⊗[k] E) :
    rightExtend (E := E) s (ComponentAffineField.coordinateMap E φ z) =
      ComponentAffineField.coordinateMap E θ (rightExtend (E := E) e z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a =>
    change rightExtend (E := E) s (φ b ⊗ₜ[k] a) = _
    rw [rightExtend_tmul, rightExtend_tmul]
    change s (1 ⊗ₜ[k] φ b) ⊗ₜ[J] a = θ (e (1 ⊗ₜ[k] b)) ⊗ₜ[J] a
    exact congrArg (fun r => r ⊗ₜ[J] a) (AlgHom.congr_fun h (1 ⊗ₜ[k] b))
end LocalDensityMass.ComponentRecovery
