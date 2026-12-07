import LocalDensityMass.Foundations.FlatDescent.SymmetricTensorDiagonal
import LocalDensityMass.Foundations.Unipotence.AffineCoordinateVerschiebung

/-! Canonical symmetric-diagonal Verschiebung VALUES on arbitrary commutative
affine groups. Naturality and zero-V heredity retain whole nonreduced closed
subgroups. A general multiplicative construction is not asserted here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineVerschiebungNaturality
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] [IsCommMonObj (affine (A := k) R)]

def value (r : R) : R := SymmetricTensorDiagonal.diagonal (comultiplication (A := k) R r)

theorem value_square (r : R) : value (k := k) R r ^ 2 =
    AffineCoordinateVerschiebung.square (k := k) R r :=
  SymmetricTensorDiagonal.diagonal_square _ (AffineCoordinateVerschiebung.comul_symmetric R r)

/-- This extends the reduced-coordinate construction. -/
theorem value_eq_reduced_map [IsReduced R] (r : R) :
    value (k := k) R r = AffineCoordinateVerschiebung.map (k := k) R r := by
  apply SymmetricTensorSquareRoot.frobenius_injective (k := k)
  exact (value_square R r).trans (AffineCoordinateVerschiebung.map_square R r).symm

variable {S : Type u} [CommRing S] [Algebra k S]
  [GrpObj (affine (A := k) S)] [IsCommMonObj (affine (A := k) S)]

omit [CharP k 2] [PerfectRing k 2] [IsCommMonObj (affine (A := k) R)]
  [IsCommMonObj (affine (A := k) S)] in
/-- Both group multiplication diagrams give the whole tensor equation. -/
theorem comul_natural (f : R →ₐ[k] S) [IsMonHom (affineMap f)] :
    (comultiplication (A := k) S).comp f =
      (Algebra.TensorProduct.map f f).comp (comultiplication (A := k) R) := by
  let p : affine (A := k) (S ⊗[k] S) ⟶ affine (A := k) S :=
    affineMap (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] S)
  let q : affine (A := k) (S ⊗[k] S) ⟶ affine (A := k) S :=
    affineMap (Algebra.TensorProduct.includeRight : S →ₐ[k] S ⊗[k] S)
  have hpost (x : affine (A := k) (S ⊗[k] S) ⟶ affine (A := k) S) :
      coordinates R (x ≫ affineMap f) = (coordinates S x).comp f := by
    rw [← affineMap_coordinates S x,← affineMap_comp,coordinates_affineMap]
    rw [coordinates_affineMap]
  have he := congrArg (coordinates R) (MonObj.mul_comp p q (affineMap f))
  have hid : Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] S)
      Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _) = AlgHom.id k _ := by
    ext x <;> simp
  have hf : Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft.comp f)
      (Algebra.TensorProduct.includeRight.comp f) (fun _ _ => Commute.all _ _) =
      Algebra.TensorProduct.map f f := by ext x <;> simp
  simpa only [hpost,coordinates_mul,p,q,coordinates_affineMap,hid,hf,AlgHom.id_comp] using he

omit [CharP k 2] [PerfectRing k 2] [IsCommMonObj (affine (A := k) R)]
  [IsCommMonObj (affine (A := k) S)] in
theorem counit_natural (f : R →ₐ[k] S) [IsMonHom (affineMap f)] :
    (counit (A := k) S).comp f = counit (A := k) R := by
  apply (coordinatesEquiv R).symm.injective
  simp only [coordinatesEquiv,Equiv.coe_fn_symm_mk,affineMap_comp]
  simp only [counit,affineMap_coordinates]
  exact MonObj.one_comp _

omit [IsCommMonObj (affine (A := k) S)] in
/-- Whole naturality, with NO reducedness on either side. -/
theorem value_natural (f : R →ₐ[k] S) [IsMonHom (affineMap f)] (r : R) :
    f (value (k := k) R r) = value (k := k) S (f r) := by
  have h := SymmetricTensorDiagonal.natural f.toLinearMap
    (comultiplication (A := k) R r) (AffineCoordinateVerschiebung.comul_symmetric R r)
  change f (value (k := k) R r) = SymmetricTensorDiagonal.diagonal
    (Algebra.TensorProduct.map f f (comultiplication (A := k) R r)) at h
  rw [← AlgHom.comp_apply,← comul_natural R f] at h
  exact h

omit [IsCommMonObj (affine (A := k) S)] in
/-- A surjective whole coordinate map carries zero V to its entire target.
Only the algebra R is reduced. S retains all infinitesimals. -/
theorem quotient_value_eq_augmentation [IsReduced R]
    (hR : (𝟙 (affine (A := k) R))^2 = 1)
    (f : R →ₐ[k] S) [IsMonHom (affineMap f)] (hf : Function.Surjective f) (s : S) :
    value (k := k) S s = algebraMap k S
      ((frobeniusEquiv k 2).symm (counit (A := k) S s)) := by
  obtain ⟨r,rfl⟩ := hf s
  rw [← value_natural R f,value_eq_reduced_map,
    AffineCoordinateVerschiebung.map_eq_augmentation R hR]
  simp only [RingHom.comp_apply,AlgHom.commutes]
  change algebraMap k S ((frobeniusEquiv k 2).symm (counit (A := k) R r)) =
    algebraMap k S ((frobeniusEquiv k 2).symm (counit (A := k) S (f r)))
  exact congrArg (fun c => algebraMap k S ((frobeniusEquiv k 2).symm c))
    (AlgHom.congr_fun (counit_natural R f) r).symm

end LocalDensityMass.AffineVerschiebungNaturality
