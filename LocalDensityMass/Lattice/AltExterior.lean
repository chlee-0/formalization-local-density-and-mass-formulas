import LocalDensityMass.Foundations.LatticeTheory.IntegralSymmetrization
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-! Integral Alt=ker(sym), with upper coordinates. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.VolumeMatrices
variable (A : Type*) [CommRing A] (n : ℕ)
private abbrev UpperPair := {ij : Fin n × Fin n // ij.1 < ij.2}

private def originalAltUpper : LinearMap.ker (symMap A n) →ₗ[A] (UpperPair n → A) where
  toFun X ij := X.val ij.val.1 ij.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def originalUpperMatrix (x : UpperPair n → A) : Matrix (Fin n) (Fin n) A :=
  fun i j => if h : i < j then x ⟨(i,j),h⟩ else if h : j < i then -x ⟨(j,i),h⟩ else 0

private theorem originalUpperMatrix_mem (x : UpperPair n → A) :
    originalUpperMatrix A n x ∈ LinearMap.ker (symMap A n) := by
  change symMap A n (originalUpperMatrix A n x)=0
  apply Subtype.ext
  ext i j
  change originalUpperMatrix A n x i j+originalUpperMatrix A n x j i=0
  rcases lt_trichotomy i j with h|rfl|h
  · simp [originalUpperMatrix,h,not_lt_of_ge h.le]
  · simp [originalUpperMatrix]
  · simp [originalUpperMatrix,h,not_lt_of_ge h.le]

private def originalUpperAlt : (UpperPair n → A) →ₗ[A] LinearMap.ker (symMap A n) where
  toFun x := ⟨originalUpperMatrix A n x,originalUpperMatrix_mem A n x⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    by_cases h : i < j
    · simp [originalUpperMatrix,h]
    · by_cases h' : j < i <;> simp [originalUpperMatrix,h,h',neg_add,add_comm]
  map_smul' a x := by
    apply Subtype.ext
    ext i j
    by_cases h : i < j
    · simp [originalUpperMatrix,h]
    · by_cases h' : j < i <;> simp [originalUpperMatrix,h,h',smul_neg]

section Integral
variable [IsDomain A] [CharZero A]
private theorem originalAlt_entry (X : LinearMap.ker (symMap A n)) (i j : Fin n) :
    X.val i j+X.val j i=0 := by
  have h : symMap A n X.val=0 := X.property
  exact congrArg (fun Y : symmetricLattice A n => Y.val i j) h

/-- Whole integral Alt has its upper-coordinate equivalence. -/
private def originalAltUpperEquiv : LinearMap.ker (symMap A n) ≃ₗ[A] (UpperPair n → A) :=
  LinearEquiv.ofLinearMap (originalAltUpper A n) (originalUpperAlt A n)
    (by
      apply LinearMap.ext
      intro x
      funext ij
      change originalUpperMatrix A n x ij.val.1 ij.val.2=x ij
      dsimp only [originalUpperMatrix]
      rw [dif_pos ij.property])
    (by
      apply LinearMap.ext
      intro X
      apply Subtype.ext
      ext i j
      change originalUpperMatrix A n (originalAltUpper A n X) i j=X.val i j
      rcases lt_trichotomy i j with h|rfl|h
      · dsimp only [originalUpperMatrix]
        rw [dif_pos h]
        rfl
      · have hd : (2:A)*X.val i i=0 := by
          simpa only [two_mul] using originalAlt_entry A n X i i
        have hx : X.val i i=0 := (mul_eq_zero.mp hd).resolve_left two_ne_zero
        simp [originalUpperMatrix,hx]
      · have hx : -X.val j i=X.val i j := by
          exact (eq_neg_of_add_eq_zero_left (originalAlt_entry A n X i j)).symm
        dsimp only [originalUpperMatrix]
        rw [dif_neg (not_lt_of_ge h.le),dif_pos h]
        change -X.val j i=X.val i j
        exact hx)

/-- The same integral Alt basis,from every upper entry. -/
private def originalAltBasis : Module.Basis (UpperPair n) A (LinearMap.ker (symMap A n)) :=
  (Pi.basisFun A (UpperPair n)).map (originalAltUpperEquiv A n).symm

private def originalSkewPair : (Fin n → A) →ₗ[A] (Fin n → A) →ₗ[A]
    Matrix (Fin n) (Fin n) A :=
  vecMulVecBilin A A - (vecMulVecBilin A A).flip

private theorem originalSkewPair_mem (v w : Fin n → A) :
    originalSkewPair A n v w ∈ LinearMap.ker (symMap A n) := by
  change symMap A n (originalSkewPair A n v w)=0
  apply Subtype.ext
  ext i j
  change (v i*w j-w i*v j)+(v j*w i-w j*v i)=0
  ring

private def originalAltPair : (Fin n → A) →ₗ[A] (Fin n → A) →ₗ[A]
    LinearMap.ker (symMap A n) :=
  LinearMap.mk₂ A (fun v w => ⟨originalSkewPair A n v w,originalSkewPair_mem A n v w⟩)
    (by intro v w z;apply Subtype.ext;exact LinearMap.congr_fun (map_add (originalSkewPair A n) v w) z)
    (by intro a v w;apply Subtype.ext;exact LinearMap.congr_fun (map_smul (originalSkewPair A n) a v) w)
    (by intro v w z;apply Subtype.ext;exact map_add (originalSkewPair A n v) w z)
    (by intro a v w;apply Subtype.ext;exact map_smul (originalSkewPair A n v) a w)

private theorem originalAltPair_isAlt : (originalAltPair A n).IsAlt := by
  intro v
  apply Subtype.ext
  change Matrix.vecMulVec v v-Matrix.vecMulVec v v=0
  exact sub_self _

private theorem originalAltPair_basis (ij : UpperPair n) :
    originalAltPair A n (Pi.basisFun A (Fin n) ij.val.1)
      (Pi.basisFun A (Fin n) ij.val.2)=originalAltBasis A n ij := by
  apply (originalAltUpperEquiv A n).injective
  have hb : originalAltUpperEquiv A n (originalAltBasis A n ij)=
      Pi.basisFun A (UpperPair n) ij := by
    change originalAltUpperEquiv A n
      ((originalAltUpperEquiv A n).symm (Pi.basisFun A (UpperPair n) ij))=_
    exact (originalAltUpperEquiv A n).apply_symm_apply _
  rw [hb]
  funext kl
  change (Pi.basisFun A (Fin n) ij.val.1) kl.val.1 *
    (Pi.basisFun A (Fin n) ij.val.2) kl.val.2 -
    (Pi.basisFun A (Fin n) ij.val.2) kl.val.1 *
    (Pi.basisFun A (Fin n) ij.val.1) kl.val.2 =
      (Pi.basisFun A (UpperPair n) ij) kl
  simp only [Pi.basisFun_apply,Pi.single_apply]
  by_cases h : ij=kl
  · subst kl
    simp [ne_of_lt ij.property,Ne.symm (ne_of_lt ij.property)]
  · have hforward : ¬(kl.val.1=ij.val.1 ∧ kl.val.2=ij.val.2) := by
      intro hh
      exact h (Subtype.ext (Prod.ext hh.1 hh.2)).symm
    have hreverse : ¬(kl.val.1=ij.val.2 ∧ kl.val.2=ij.val.1) := by
      intro hh
      have hi:=ij.property
      have hk:=kl.property
      rw [hh.1,hh.2] at hk
      exact (lt_asymm hi hk)
    split_ifs <;> simp_all

/-- Direct fixed Tau recognition of same integral Alt,from its upper basis. -/
def integralAltExteriorEquiv : (⋀[A]^2 (Fin n → A)) ≃ₗ[A]
    LinearMap.ker (symMap A n) :=
  (originalAltPair_isAlt A n).exteriorSquareEquiv (Pi.basisFun A (Fin n))
    (originalAltBasis A n) (originalAltPair_basis A n)

/-- Every wedge has its skew outer-product matrix. -/
theorem integralAltExteriorEquiv_wedge (v w : Fin n → A) :
    (integralAltExteriorEquiv A n (exteriorPower.ιMulti A 2 ![v,w])).val =
      Matrix.vecMulVec v w-Matrix.vecMulVec w v := by
  have h := (originalAltPair_isAlt A n).exteriorSquareEquiv_ιMulti
    (Pi.basisFun A (Fin n)) (originalAltBasis A n) (originalAltPair_basis A n) ![v,w]
  exact congrArg Subtype.val h

end Integral
end LocalDensityMass.VolumeMatrices
