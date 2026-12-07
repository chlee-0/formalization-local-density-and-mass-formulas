import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.CharP.Reduced

/-! Whole symmetric tensors in characteristic two. No finite-dimensional,
reduced, domain or receiving-algebra hypothesis is used for root existence. -/
noncomputable section
open scoped TensorProduct BigOperators
namespace LocalDensityMass.SymmetricTensorSquareRoot
universe u v
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  {R : Type v} [CommRing R] [Algebra k R]
include k

/-- The coefficient equation also includes the zero ring. -/
theorem two_zero : (2 : R) = 0 := by
  have h := congrArg (algebraMap k R) (CharP.ofNat_eq_zero k 2)
  simpa only [map_ofNat,map_zero] using h

/-- Whole squaring is a ring hom without requiring a receiving CharP instance. -/
def frobenius : R →+* R where
  toFun x := x^2
  map_one' := one_pow 2
  map_mul' := fun x y => mul_pow x y 2
  map_zero' := zero_pow (by decide)
  map_add' x y := by simp only [add_sq,two_zero (k := k),zero_mul,add_zero]

theorem frobenius_injective [IsReduced R] : Function.Injective (frobenius (k := k) (R := R)) := by
  intro x y h
  change x^2 = y^2 at h
  have hn (z : R) : -z = z := by
    apply (neg_eq_iff_add_eq_zero).mpr
    rw [← two_mul,two_zero (k := k),zero_mul]
  apply sub_eq_zero.mp
  apply IsReduced.eq_zero
  refine ⟨2,?_⟩
  rw [sub_eq_add_neg,hn,add_sq]
  simp only [two_zero (k := k),zero_mul,add_zero,h]
  rw [← two_mul,two_zero (k := k),zero_mul]

/-- The literal coordinate interchange for an arbitrary (possibly infinite) basis. -/
theorem repr_swap {ι : Type*} (b : Module.Basis ι k R) (t : R ⊗[k] R) (i j : ι) :
    (b.tensorProduct b).repr (TensorProduct.comm k R R t) (i,j) =
      (b.tensorProduct b).repr t (j,i) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
  | add x y hx hy => simp [hx,hy]

/-- Off-diagonal terms cancel in pairs, retaining the whole finite support. -/
theorem off_diagonal_sum {ι : Type*} [DecidableEq ι] (b : ι → R) (a : (ι × ι) →₀ k)
    (ha : ∀ i j, a (i,j) = a (j,i)) :
    ∑ p ∈ a.support.filter (fun p => p.1 ≠ p.2), a p • (b p.1 * b p.2) = 0 := by
  classical
  let s := a.support.filter (fun p => p.1 ≠ p.2)
  apply Finset.sum_involution (fun p _ => p.swap)
  · intro p hp
    have hc : a p.swap = a p := (ha p.1 p.2).symm
    rw [hc]
    simp only [Prod.fst_swap,Prod.snd_swap,mul_comm (b p.2) (b p.1)]
    rw [← two_smul k,Algebra.smul_def,CharP.ofNat_eq_zero k 2,map_zero,zero_mul]
  · intro p hp hn he
    exact (Finset.mem_filter.mp hp).2 (congrArg Prod.fst he).symm
  · intro p hp
    exact Prod.swap_swap p
  · intro p hp
    have h := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨?_,Ne.symm h.2⟩
    apply Finsupp.mem_support_iff.mpr
    have hn := Finsupp.mem_support_iff.mp h.1
    exact fun he => hn ((ha p.1 p.2).trans he)

/-- A symmetric tensor's product is a square. The proof pairs every
coefficient, then takes only scalar Frobenius roots on the diagonal. -/
theorem exists_square (t : R ⊗[k] R) (ht : TensorProduct.comm k R R t = t) :
    ∃ x : R, x ^ 2 = Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R) t := by
  classical
  let b := Module.Free.chooseBasis k R
  let a := (b.tensorProduct b).repr t
  have ha (i j) : a (i,j) = a (j,i) := by
    exact (congrArg (fun z => (b.tensorProduct b).repr z (i,j)) ht).symm.trans
      (repr_swap b t i j)
  let s := a.support.filter (fun p => p.1 = p.2)
  let x : R := ∑ p ∈ s, (frobeniusEquiv k 2).symm (a p) • b p.1
  refine ⟨x,?_⟩
  have hprod : Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R) t =
      ∑ p ∈ a.support, a p • (b p.1 * b p.2) := by
    have he := (b.tensorProduct b).linearCombination_repr t
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at he
    have h := congrArg (Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R)) he
    simpa only [map_sum,map_smul,Module.Basis.tensorProduct_apply',
      Algebra.TensorProduct.productMap_apply_tmul,AlgHom.id_apply] using h.symm
  have hoff := off_diagonal_sum b a ha
  have hsplit := Finset.sum_filter_add_sum_filter_not a.support
    (fun p : _ × _ => p.1 = p.2) (fun p => a p • (b p.1 * b p.2))
  have hdiag : (∑ p ∈ s, a p • (b p.1 * b p.2)) =
      Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R) t := by
    rw [hprod,← hsplit,hoff,add_zero]
  change (∑ p ∈ s, (frobeniusEquiv k 2).symm (a p) • b p.1)^2 = _
  change frobenius (k := k) (R := R) (∑ p ∈ s, (frobeniusEquiv k 2).symm (a p) • b p.1) = _
  rw [map_sum]
  rw [← hdiag]
  apply Finset.sum_congr rfl
  intro p hp
  have he := (Finset.mem_filter.mp hp).2
  change (((frobeniusEquiv k 2).symm (a p)) • b p.1)^2 = _
  simp only [Algebra.smul_def]
  rw [mul_pow,← map_pow,frobeniusEquiv_symm_pow_p,he,pow_two]

end LocalDensityMass.SymmetricTensorSquareRoot
