import LocalDensityMass.Foundations.HopfAlgebras.AffineGroupCoalgebra
import Mathlib.RingTheory.HopfAlgebra.Primitive

/-! Hopf data from the entire coordinate maps of an affine group.
The group is an input object. No coalgebra,Hopf,point-detection, or reducedness
certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineHopf
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]

theorem left_counit :
    (Algebra.TensorProduct.productMap ((Algebra.ofId k R).comp (counit (A := k) R))
      (AlgHom.id k R)).comp (comultiplication (A := k) R) = AlgHom.id k R := by
  have h := coordinates_mul R (1 : affine (A := k) R ⟶ affine (A := k) R) (𝟙 _)
  rw [one_mul,AffineGroupCoalgebra.coordinates_id,coordinates_one] at h
  exact h.symm

theorem comultiplication_coassoc :
    (Algebra.TensorProduct.assoc k k k R R R).toAlgHom.comp
      ((Algebra.TensorProduct.map (comultiplication (A := k) R) (AlgHom.id k R)).comp
        (comultiplication (A := k) R)) =
      (Algebra.TensorProduct.map (AlgHom.id k R) (comultiplication (A := k) R)).comp
        (comultiplication (A := k) R) := by
  apply AlgHom.ext
  intro r
  have h := AlgHom.congr_fun (AffineGroupCoalgebra.coassociativity (k := k) R) r
  exact (congrArg (Algebra.TensorProduct.assoc k k k R R R) h).trans
    ((Algebra.TensorProduct.assoc k k k R R R).apply_symm_apply _)

theorem comultiplication_left_counit :
    (Algebra.TensorProduct.map (counit (A := k) R) (AlgHom.id k R)).comp
      (comultiplication (A := k) R) = (Algebra.TensorProduct.lid k R).symm.toAlgHom := by
  have he : (Algebra.TensorProduct.lid k R).toAlgHom.comp
      (Algebra.TensorProduct.map (counit (A := k) R) (AlgHom.id k R)) =
      Algebra.TensorProduct.productMap ((Algebra.ofId k R).comp (counit (A := k) R))
        (AlgHom.id k R) := by ext a b <;> simp [Algebra.smul_def]
  apply AlgHom.ext
  intro r
  apply (Algebra.TensorProduct.lid k R).injective
  exact (AlgHom.congr_fun he (comultiplication (A := k) R r)).trans
    ((AlgHom.congr_fun (left_counit (k := k) R) r).trans
      ((Algebra.TensorProduct.lid k R).apply_symm_apply r).symm)

theorem comultiplication_right_counit :
    (Algebra.TensorProduct.map (AlgHom.id k R) (counit (A := k) R)).comp
      (comultiplication (A := k) R) = (Algebra.TensorProduct.rid k k R).symm.toAlgHom := by
  have he : (Algebra.TensorProduct.rid k k R).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k R) (counit (A := k) R)) =
      Algebra.TensorProduct.productMap (AlgHom.id k R)
        ((Algebra.ofId k R).comp (counit (A := k) R)) := by ext a b <;> simp [Algebra.smul_def]
  apply AlgHom.ext
  intro r
  apply (Algebra.TensorProduct.rid k k R).injective
  exact (AlgHom.congr_fun he (comultiplication (A := k) R r)).trans
    ((AlgHom.congr_fun (AffineGroupCoalgebra.right_counit (k := k) R) r).trans
      ((Algebra.TensorProduct.rid k k R).apply_symm_apply r).symm)

/-- Delta and epsilon define the bialgebra. -/
def bialgebra : Bialgebra k R := Bialgebra.ofAlgHom (comultiplication (A := k) R)
  (counit (A := k) R) (comultiplication_coassoc R) (comultiplication_left_counit R) (comultiplication_right_counit R)

theorem left_antipode :
    (Algebra.TensorProduct.lift (coinverse (A := k) R) (AlgHom.id k R)
      (fun _ _ => Commute.all _ _)).comp (comultiplication (A := k) R) =
      (Algebra.ofId k R).comp (counit (A := k) R) := by
  have h := coordinates_mul R ((𝟙 (affine (A := k) R))⁻¹) (𝟙 _)
  rw [inv_mul_cancel,coordinates_one,coordinates_inv,AffineGroupCoalgebra.coordinates_id,
    AlgHom.id_comp] at h
  exact h.symm

theorem right_antipode :
    (Algebra.TensorProduct.lift (AlgHom.id k R) (coinverse (A := k) R)
      (fun _ _ => Commute.all _ _)).comp (comultiplication (A := k) R) =
      (Algebra.ofId k R).comp (counit (A := k) R) := by
  have h := coordinates_mul R (𝟙 (affine (A := k) R)) ((𝟙 _)⁻¹)
  rw [mul_inv_cancel,coordinates_one,coordinates_inv,AffineGroupCoalgebra.coordinates_id,
    AlgHom.id_comp] at h
  exact h.symm

/-- Inverse supplies the antipode, with both equations. -/
def hopf : HopfAlgebra k R := by
  let σ := coinverse (A := k) R
  have hL := left_antipode (k := k) R
  have hR := right_antipode (k := k) R
  letI := bialgebra (k := k) R
  exact HopfAlgebra.ofAlgHom σ hL hR

local instance ownHopf : HopfAlgebra k R := hopf (k := k) R

/-- The structure retains the entire coordinate operations. -/
theorem comulAlgHom_eq_comultiplication : Bialgebra.comulAlgHom k R = comultiplication (A := k) R := rfl
theorem counitAlgHom_eq_counit : Bialgebra.counitAlgHom k R = counit (A := k) R := rfl
theorem antipode_eq_coinverse : HopfAlgebra.antipode k (A := R) =
    (coinverse (A := k) R).toLinearMap := rfl

theorem primitive_iff (r : R) : Bialgebra.IsPrimitiveElem k r ↔
    comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1 :=
  Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul

theorem primitive_counit (r : R) (hr : Bialgebra.IsPrimitiveElem k r) :
    counit (A := k) R r = 0 := hr.counit_eq_zero

theorem primitive_coinverse (r : R) (hr : Bialgebra.IsPrimitiveElem k r) :
    coinverse (A := k) R r = -r := hr.antipode_eq_neg

end LocalDensityMass.AffineHopf
