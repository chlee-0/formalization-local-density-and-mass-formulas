import LocalDensityMass.Foundations.FlatDescent.SymmetricTensorSquareRoot

/-! The symmetric tensor diagonal is detected by ALL linear functionals into
the perfect base field. Naturality uses cancellation in the FIELD, never in a
possibly nonreduced receiving algebra. No finite-dimensional hypothesis. -/
noncomputable section
open scoped TensorProduct BigOperators
namespace LocalDensityMass.SymmetricTensorDiagonal
universe u v w
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  {M : Type v} [AddCommGroup M] [Module k M]
  {N : Type w} [AddCommGroup N] [Module k N]

/-- The whole scalar quadratic test attached to a linear functional. -/
def test (l : M →ₗ[k] k) : M ⊗[k] M →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map l l)

@[simp] theorem test_tmul (l : M →ₗ[k] k) (x y : M) :
    test l (x ⊗ₜ[k] y) = l x * l y := by simp [test]

/-- A basis expression; the theorems below remove dependence on that basis
for symmetric tensors, including over nonreduced coordinate algebras. -/
def diagonal (t : M ⊗[k] M) : M := by
  classical
  let b := Module.Free.chooseBasis k M
  let a := (b.tensorProduct b).repr t
  exact ∑ p ∈ a.support.filter (fun p => p.1 = p.2),
    (frobeniusEquiv k 2).symm (a p) • b p.1

/-- Every field-valued linear test determines the diagonal. -/
theorem test_square (t : M ⊗[k] M) (ht : TensorProduct.comm k M M t = t)
    (l : M →ₗ[k] k) : (l (diagonal t))^2 = test l t := by
  classical
  let b := Module.Free.chooseBasis k M
  let a := (b.tensorProduct b).repr t
  have hswap (i j) : (b.tensorProduct b).repr (TensorProduct.comm k M M t) (i,j) =
      (b.tensorProduct b).repr t (j,i) := by
    clear ht a
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Module.Basis.tensorProduct_repr_tmul_apply,mul_comm]
    | add x y hx hy => simp [hx,hy]
  have ha (i j) : a (i,j) = a (j,i) :=
    (congrArg (fun z => (b.tensorProduct b).repr z (i,j)) ht).symm.trans (hswap i j)
  let s := a.support.filter (fun p => p.1 = p.2)
  have hprod : test l t = ∑ p ∈ a.support, a p * (l (b p.1) * l (b p.2)) := by
    have he := (b.tensorProduct b).linearCombination_repr t
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at he
    have h := congrArg (test l) he
    simpa only [map_sum,map_smul,Module.Basis.tensorProduct_apply',test_tmul,
      smul_eq_mul] using h.symm
  have hoff := SymmetricTensorSquareRoot.off_diagonal_sum (k := k)
    (fun i => l (b i)) a ha
  have hsplit := Finset.sum_filter_add_sum_filter_not a.support
    (fun p : _ × _ => p.1 = p.2) (fun p => a p * (l (b p.1) * l (b p.2)))
  have hoff' : ∑ p ∈ a.support.filter (fun p => p.1 ≠ p.2),
      a p * (l (b p.1) * l (b p.2)) = 0 := by simpa only [smul_eq_mul] using hoff
  have hdiag : (∑ p ∈ s, a p * (l (b p.1) * l (b p.2))) = test l t := by
    rw [hprod,← hsplit,hoff',add_zero]
  change (l (∑ p ∈ s, (frobeniusEquiv k 2).symm (a p) • b p.1))^2 = _
  rw [map_sum]
  change SymmetricTensorSquareRoot.frobenius (k := k) (R := k)
    (∑ p ∈ s, l ((frobeniusEquiv k 2).symm (a p) • b p.1)) = _
  rw [map_sum,← hdiag]
  apply Finset.sum_congr rfl
  intro p hp
  have he := (Finset.mem_filter.mp hp).2
  change (l ((frobeniusEquiv k 2).symm (a p) • b p.1))^2 = _
  rw [map_smul,smul_eq_mul,mul_pow,frobeniusEquiv_symm_pow_p,he,pow_two]

theorem eq_of_tests (x y : M) (h : ∀ l : M →ₗ[k] k, l x = l y) : x = y := by
  apply (Module.Free.chooseBasis k M).repr.injective
  ext i
  exact h ((Module.Free.chooseBasis k M).coord i)

/-- A uniqueness principle with cancellation ONLY in the base field. -/
theorem unique (t : M ⊗[k] M) (ht : TensorProduct.comm k M M t = t)
    (x : M) (hx : ∀ l : M →ₗ[k] k, (l x)^2 = test l t) : x = diagonal t := by
  apply eq_of_tests (k := k)
  intro l
  apply SymmetricTensorSquareRoot.frobenius_injective (k := k) (R := k)
  exact (hx l).trans (test_square t ht l).symm

theorem test_map (f : M →ₗ[k] N) (l : N →ₗ[k] k) (t : M ⊗[k] M) :
    test l (TensorProduct.map f f t) = test (l.comp f) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [hx,hy]

theorem map_symmetric (f : M →ₗ[k] N) (t : M ⊗[k] M)
    (ht : TensorProduct.comm k M M t = t) :
    TensorProduct.comm k N N (TensorProduct.map f f t) = TensorProduct.map f f t := by
  have he : TensorProduct.comm k N N (TensorProduct.map f f t) =
      TensorProduct.map f f (TensorProduct.comm k M M t) := by
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp [hx,hy]
  rw [he,ht]

/-- Whole naturality under every linear map. No injectivity, surjectivity,
reducedness, flatness or algebra structure on either vector space. -/
theorem natural (f : M →ₗ[k] N) (t : M ⊗[k] M)
    (ht : TensorProduct.comm k M M t = t) :
    f (diagonal t) = diagonal (TensorProduct.map f f t) := by
  apply unique _ (map_symmetric f t ht)
  intro l
  exact (test_square t ht (l.comp f)).trans (test_map f l t).symm

theorem diagonal_tmul (x : M) : diagonal (x ⊗ₜ[k] x) = x := by
  symm
  apply unique _ (by simp)
  intro l
  simp [pow_two]

/-- Trace tensors have zero diagonal, even if their multiplication happens to
vanish for additional reasons in a receiving algebra. -/
theorem diagonal_trace (x y : M) : diagonal (x ⊗ₜ[k] y + y ⊗ₜ[k] x) = 0 := by
  symm
  apply unique _ (by simp [add_comm])
  intro l
  simp only [map_zero,zero_pow (by decide : 2 ≠ 0),map_add,test_tmul]
  rw [mul_comm (l y) (l x),← two_mul,CharP.ofNat_eq_zero k 2,zero_mul]

theorem diagonal_add (s t : M ⊗[k] M)
    (hs : TensorProduct.comm k M M s = s) (ht : TensorProduct.comm k M M t = t) :
    diagonal (s+t) = diagonal s + diagonal t := by
  symm
  apply unique _ (by simp [hs,ht])
  intro l
  simp only [map_add,add_sq,CharP.ofNat_eq_zero k 2,zero_mul,add_zero,
    test_square s hs,test_square t ht]

/-- The mixed term is invisible but the full diagonal survives. For the
coordinate t of mu2 this returns t, even when t^2=0. -/
theorem diagonal_trace_add_tmul (x y : M) :
    diagonal ((x ⊗ₜ[k] y + y ⊗ₜ[k] x) + x ⊗ₜ[k] x) = x := by
  rw [diagonal_add _ _ (by simp [add_comm]) (by simp),diagonal_trace,diagonal_tmul,zero_add]

theorem diagonal_smul (c : k) (t : M ⊗[k] M)
    (ht : TensorProduct.comm k M M t = t) :
    diagonal (c • t) = (frobeniusEquiv k 2).symm c • diagonal t := by
  symm
  apply unique _ (by simp [ht])
  intro l
  rw [map_smul,smul_eq_mul,mul_pow,frobeniusEquiv_symm_pow_p,
    test_square t ht,map_smul,smul_eq_mul]

/-- In an algebra, the canonical diagonal squares to the entire product.
The algebra may be nonreduced, the zero ring, or infinite dimensional. -/
theorem diagonal_square {R : Type v} [CommRing R] [Algebra k R]
    (t : R ⊗[k] R) (ht : TensorProduct.comm k R R t = t) :
    (diagonal t)^2 = Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R) t := by
  classical
  let b := Module.Free.chooseBasis k R
  let a := (b.tensorProduct b).repr t
  have ha (i j) : a (i,j) = a (j,i) := by
    exact (congrArg (fun z => (b.tensorProduct b).repr z (i,j)) ht).symm.trans
      (SymmetricTensorSquareRoot.repr_swap b t i j)
  let s := a.support.filter (fun p => p.1 = p.2)
  have hprod : Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R) t =
      ∑ p ∈ a.support, a p • (b p.1 * b p.2) := by
    have he := (b.tensorProduct b).linearCombination_repr t
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at he
    have h := congrArg (Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R)) he
    simpa only [map_sum,map_smul,Module.Basis.tensorProduct_apply',
      Algebra.TensorProduct.productMap_apply_tmul,AlgHom.id_apply] using h.symm
  have hoff := SymmetricTensorSquareRoot.off_diagonal_sum b a ha
  have hsplit := Finset.sum_filter_add_sum_filter_not a.support
    (fun p : _ × _ => p.1 = p.2) (fun p => a p • (b p.1 * b p.2))
  have hdiag : (∑ p ∈ s, a p • (b p.1 * b p.2)) =
      Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R) t := by
    rw [hprod,← hsplit,hoff,add_zero]
  change SymmetricTensorSquareRoot.frobenius (k := k) (R := R)
    (∑ p ∈ s, (frobeniusEquiv k 2).symm (a p) • b p.1) = _
  rw [map_sum,← hdiag]
  apply Finset.sum_congr rfl
  intro p hp
  have he := (Finset.mem_filter.mp hp).2
  change (((frobeniusEquiv k 2).symm (a p)) • b p.1)^2 = _
  simp only [Algebra.smul_def]
  rw [mul_pow,← map_pow,frobeniusEquiv_symm_pow_p,he,pow_two]

end LocalDensityMass.SymmetricTensorDiagonal
