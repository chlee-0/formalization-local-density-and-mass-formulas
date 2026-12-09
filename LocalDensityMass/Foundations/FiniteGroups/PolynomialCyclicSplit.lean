import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.AdjoinRoot

/-! The integral polynomial root-of-unity algebra, with its evaluation
splitting. No field or inverse of two is used. -/

open Polynomial Module

namespace LocalDensityMass.PolynomialCyclicSplit

universe u
variable {O : Type u} [CommRing O] (l : ℕ) [NeZero l]

/-- The literal polynomial defining the group of l-th roots of unity. -/
noncomputable def polynomial : O[X] := X ^ l - 1

/-- The entire polynomial quotient, rather than a point-set model. -/
abbrev coordinate := AdjoinRoot (polynomial (O := O) l)

theorem monic : (polynomial (O := O) l).Monic :=
  monic_X_pow_sub_C 1 (NeZero.ne l)

omit [NeZero l] in
/-- The quotient generator has l-th power one. -/
theorem root_pow : (AdjoinRoot.root (polynomial (O := O) l)) ^ l = 1 := by
  have h := AdjoinRoot.eval₂_root (polynomial (O := O) l)
  change Polynomial.eval₂ (AdjoinRoot.of (polynomial (O := O) l))
    (AdjoinRoot.root (polynomial (O := O) l)) (X ^ l - 1 : O[X]) = 0 at h
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at h
  exact sub_eq_zero.mp h

variable (a : O) (ha : a ^ l = 1)

/-- Evaluation at all the retained powers of the primitive scalar. -/
noncomputable def evaluation : coordinate (O := O) l →ₐ[O] (Fin l → O) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId O (Fin l → O)) (fun i => a ^ (i : ℕ)) (by
    ext i
    simp only [polynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one,
      Pi.sub_apply, Pi.pow_apply, Pi.one_apply, Pi.zero_apply]
    rw [← pow_mul, Nat.mul_comm, pow_mul, ha, one_pow, sub_self])

omit [NeZero l] in
@[simp] theorem evaluation_root (i : Fin l) :
    evaluation l a ha (AdjoinRoot.root (polynomial (O := O) l)) i = a ^ (i : ℕ) := by
  simp [evaluation]

omit [NeZero l] in
@[simp] theorem evaluation_mk (f : O[X]) (i : Fin l) :
    evaluation l a ha (AdjoinRoot.mk (polynomial (O := O) l) f) i = f.eval (a ^ (i : ℕ)) := by
  change eval₂ (algebraMap O (Fin l → O)) (fun i => a ^ (i : ℕ)) f i = _
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [eval₂_add, Pi.add_apply, eval_add, hf, hg]
  | monomial n c => simp

variable {E : Type u} [CommRing E]

/-- Scalar change between the two entire polynomial quotients. -/
noncomputable def scalarMap (ρ : O →+* E) : coordinate (O := O) l →+* coordinate (O := E) l :=
  AdjoinRoot.lift ((AdjoinRoot.of (polynomial (O := E) l)).comp ρ)
    (AdjoinRoot.root (polynomial (O := E) l)) (by
      change Polynomial.eval₂ ((AdjoinRoot.of (polynomial (O := E) l)).comp ρ)
        (AdjoinRoot.root (polynomial (O := E) l)) (X ^ l - 1 : O[X]) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one, root_pow, sub_self])

omit [NeZero l] in
/-- Every polynomial coefficient commutes with the quotient scalar map. -/
theorem scalarMap_mk (ρ : O →+* E) (f : O[X]) :
    scalarMap l ρ (AdjoinRoot.mk (polynomial (O := O) l) f) =
      AdjoinRoot.mk (polynomial (O := E) l) (f.map ρ) := by
  rw [scalarMap, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map]
  exact AdjoinRoot.aeval_eq (f.map ρ)

omit [NeZero l] in
/-- The full evaluation square retains every quotient element and every scalar coefficient. -/
theorem evaluation_scalar (ρ : O →+* E) (w : coordinate (O := O) l) (i : Fin l) :
    ρ (evaluation l a ha w i) =
      evaluation l (ρ a) (by rw [← map_pow, ha, map_one]) (scalarMap l ρ w) i := by
  induction w using AdjoinRoot.induction_on with
  | ih f =>
    rw [scalarMap_mk, evaluation_mk, evaluation_mk]
    rw [Polynomial.eval_map, ← map_pow, Polynomial.eval₂_at_apply]

variable [Nontrivial O]

/-- The monic quotient has the full power basis, indexed by the l. -/
noncomputable def basis : Basis (Fin l) O (coordinate (O := O) l) :=
  (AdjoinRoot.powerBasis' (monic (O := O) l)).basis.reindex
    (finCongr (by
      change (polynomial (O := O) l).natDegree = l
      simpa only [polynomial, Polynomial.C_1] using
        (natDegree_X_pow_sub_C (R := O) (n := l) (1 : O))))

@[simp] theorem basis_apply (i : Fin l) :
    basis (O := O) l i = (AdjoinRoot.root (polynomial (O := O) l)) ^ (i : ℕ) := by
  rw [basis, Basis.reindex_apply, (AdjoinRoot.powerBasis' (monic (O := O) l)).basis_eq_pow]
  rfl

/-- The entire evaluation map has the Vandermonde matrix in the quotient basis. -/
theorem evaluation_matrix :
    LinearMap.toMatrix (basis (O := O) l) (Pi.basisFun O (Fin l))
      (evaluation l a ha).toLinearMap = Matrix.vandermonde (fun i : Fin l => a ^ (i : ℕ)) := by
  ext i j
  simp [LinearMap.toMatrix_apply, Matrix.vandermonde_apply]

omit [NeZero l] [Nontrivial O] in
/-- Distinct power differences being units makes the whole evaluation matrix invertible. -/
theorem determinant_unit
    (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ))) :
    IsUnit (Matrix.vandermonde (fun i : Fin l => a ^ (i : ℕ))).det := by
  rw [Matrix.det_vandermonde]
  apply IsUnit.prod_iff.mpr
  intro i _
  apply IsUnit.prod_iff.mpr
  intro j hj
  exact hu j i (Finset.mem_Ioi.mp hj).ne'

/-- Integral evaluation is bijective on the full polynomial quotient. -/
theorem evaluation_bijective
    (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ))) :
    Function.Bijective (evaluation l a ha) := by
  let b := basis (O := O) l
  let f := (evaluation l a ha).toLinearMap
  let t := f.comp b.equivFun.symm.toLinearMap
  have ht : t.toMatrix' = Matrix.vandermonde (fun i : Fin l => a ^ (i : ℕ)) := by
    ext i j
    simp [t, f, b, LinearMap.toMatrix', Matrix.vandermonde_apply]
  have hu' : IsUnit t.toMatrix' :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (ht.symm ▸ determinant_unit l a hu)
  have hb : Function.Bijective t := by
    have heq : Matrix.toLin (Pi.basisFun O (Fin l)) (Pi.basisFun O (Fin l)) t.toMatrix' = t := by
      rw [Matrix.toLin_eq_toLin', Matrix.toLin'_toMatrix']
    rw [← heq]
    exact (Matrix.toLinearEquiv (Pi.basisFun O (Fin l)) t.toMatrix'
      (Matrix.isUnit_iff_isUnit_det _ |>.mp hu')).bijective
  have he : f = t.comp b.equivFun.toLinearMap := by
    ext x
    simp [t]
  rw [show (evaluation l a ha : coordinate (O := O) l → (Fin l → O)) =
    fun x => t (b.equivFun x) by funext x; exact LinearMap.congr_fun he x]
  exact hb.comp b.equivFun.bijective

/-- The genuine integral algebra splitting, with forward map equal to evaluation. -/
noncomputable def splitting
    (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ))) :
    coordinate (O := O) l ≃ₐ[O] (Fin l → O) :=
  AlgEquiv.ofBijective (evaluation l a ha) (evaluation_bijective l a ha hu)

end LocalDensityMass.PolynomialCyclicSplit
