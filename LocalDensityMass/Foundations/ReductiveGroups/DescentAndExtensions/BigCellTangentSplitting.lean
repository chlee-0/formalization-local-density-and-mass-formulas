import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.ConjugationCoefficients
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Derivation.Basic

/-! # Tangent splitting for the big cell (background for Milne 17.61(a))

Main result `exists_derivation_split_unipotentOpposite_parabolic`: for a cocharacter `l` of an
affine group `G = Spec H` over a commutative ring `R`, every `R`-derivation `D : H → L` along the
counit (`H` acts on `L` through `ε`) is a sum `D = D₋ + D₊` of derivations along the counit, with
`D₋` zero on the whole defining ideal of `U(l⁻¹)` and `D₊` zero on the whole defining ideal of
`P(l)`. So `Lie G = Lie U(l⁻¹) + Lie P(l)`. With `D' = D₋ ⊗ ε + ε ⊗ D₊` this is the derivation
lifting needed by the cotangent criterion `injective_lTensor_of_derivation_lift` at the identity
of `U(l⁻¹) × P(l)` (Milne 13.33(d), tangent step). No field, finite-type, smoothness or
reductivity premise is used.

The first part (`coeffSumOn` to `exists_derivation_split`) uses only Mathlib: for any
`c : H →ₐ[R] H[T;T⁻¹]` whose coefficients satisfy the three `CoactionData` identities,
`D₊ = D ∘ (∑_{n ≥ 0} c_n)` and `D₋ = D ∘ (∑_{n < 0} c_n)`. The second part instantiates `c` with
universal conjugation, using `ConjugationCoefficients`.
-/

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section Core

open LaurentPolynomial

variable {R H M : Type*} [CommRing R] [CommRing H] [Algebra R H] [AddCommGroup M] [Module R M]

/-- The sum of the coefficients of `p` in the degrees satisfying `S`. -/
noncomputable def coeffSumOn (S : ℤ → Prop) [DecidablePred S] (p : LaurentPolynomial H) : H :=
  (p.coeff.filter S).sum fun _ a => a

section CoeffSumOn

variable (S : ℤ → Prop) [DecidablePred S]

theorem coeffSumOn_add (p q : LaurentPolynomial H) :
    coeffSumOn S (p + q) = coeffSumOn S p + coeffSumOn S q := by
  classical
  simp only [coeffSumOn, AddMonoidAlgebra.coeff_add, Finsupp.filter_add]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem coeffSumOn_sub (p q : LaurentPolynomial H) :
    coeffSumOn S (p - q) = coeffSumOn S p - coeffSumOn S q := by
  have h := coeffSumOn_add S (p - q) q
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem coeffSumOn_C_mul (a : H) (p : LaurentPolynomial H) :
    coeffSumOn S (C a * p) = a * coeffSumOn S p := by
  classical
  rw [← smul_eq_C_mul, coeffSumOn, coeffSumOn, AddMonoidAlgebra.coeff_smul, Finsupp.filter_smul,
    Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  rfl

theorem coeffSumOn_C (a : H) : coeffSumOn S (C a) = if S 0 then a else 0 := by
  classical
  have hc : (C a : LaurentPolynomial H).coeff = Finsupp.single 0 a := rfl
  rw [coeffSumOn, hc]
  split_ifs with h
  · rw [Finsupp.filter_single_of_pos _ h, Finsupp.sum_single_index rfl]
  · rw [Finsupp.filter_single_of_neg _ h, Finsupp.sum_zero_index]

theorem coeffSumOn_mem {J : Ideal H} {p : LaurentPolynomial H} (hp : ∀ n, p.coeff n ∈ J) :
    coeffSumOn S p ∈ J := by
  classical
  rw [coeffSumOn, Finsupp.sum]
  refine J.sum_mem fun n _ => ?_
  rw [Finsupp.filter_apply]
  split_ifs
  · exact hp n
  · exact J.zero_mem

end CoeffSumOn

theorem coeff_mul_mem {J K : Ideal H} {p q : LaurentPolynomial H} (hp : ∀ n, p.coeff n ∈ J)
    (hq : ∀ n, q.coeff n ∈ K) (n : ℤ) : (p * q).coeff n ∈ J * K := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine (J * K).sum_mem fun i _ => ?_
  rw [Finsupp.sum]
  refine (J * K).sum_mem fun j _ => ?_
  split_ifs
  · exact Ideal.mul_mem_mul (hp i) (hq j)
  · exact (J * K).zero_mem

variable (ε : H →ₐ[R] R) (D : H →ₗ[R] M)

/-- A linear map satisfying the Leibniz rule along `ε` vanishes on `(ker ε)²`. -/
theorem map_eq_zero_of_mem_ker_sq (hD : ∀ x y, D (x * y) = ε x • D y + ε y • D x) {z : H}
    (hz : z ∈ RingHom.ker ε * RingHom.ker ε) : D z = 0 := by
  refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun a b ha hb => ?_)
  · rw [hD, RingHom.mem_ker.mp hx, RingHom.mem_ker.mp hy, zero_smul, zero_smul, add_zero]
  · rw [map_add, ha, hb, add_zero]

/-- Removing the constant term leaves coefficients in `ker ε` for a concentrated `p`. -/
theorem coeff_sub_C_mem {p : LaurentPolynomial H} (hp : ∀ i : ℤ, i ≠ 0 → ε (p.coeff i) = 0)
    (n : ℤ) : (p - C (p.coeff 0)).coeff n ∈ RingHom.ker ε := by
  classical
  have hc : (C (p.coeff 0) : LaurentPolynomial H).coeff = Finsupp.single 0 (p.coeff 0) := rfl
  rw [RingHom.mem_ker]
  change ε ((p.coeff - (C (p.coeff 0) : LaurentPolynomial H).coeff) n) = 0
  rw [hc, Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; simp
  · rw [sub_zero]; exact hp n (Ne.symm h)

/-- **Leibniz rule for truncated coefficient sums.** If the coefficients of `p` and `q` outside
degree zero lie in `ker ε`, then `D ∘ coeffSumOn S` satisfies the Leibniz rule on `p * q`. -/
theorem map_coeffSumOn_mul (S : ℤ → Prop) [DecidablePred S]
    (hD : ∀ x y, D (x * y) = ε x • D y + ε y • D x) {p q : LaurentPolynomial H}
    (hp : ∀ i : ℤ, i ≠ 0 → ε (p.coeff i) = 0) (hq : ∀ i : ℤ, i ≠ 0 → ε (q.coeff i) = 0) :
    D (coeffSumOn S (p * q)) =
      ε (p.coeff 0) • D (coeffSumOn S q) + ε (q.coeff 0) • D (coeffSumOn S p) := by
  set a := p.coeff 0
  set b := q.coeff 0
  set p' := p - C a with hp'
  set q' := q - C b with hq'
  have hpm : ∀ n, p'.coeff n ∈ RingHom.ker ε := coeff_sub_C_mem ε hp
  have hqm : ∀ n, q'.coeff n ∈ RingHom.ker ε := coeff_sub_C_mem ε hq
  have hpp : p = C a + p' := by rw [hp']; ring
  have hqq : q = C b + q' := by rw [hq']; ring
  have hprod : p * q = C (a * b) + C a * q' + C b * p' + p' * q' := by
    rw [hpp, hqq, map_mul]; ring
  have hεp' : ε (coeffSumOn S p') = 0 := RingHom.mem_ker.mp (coeffSumOn_mem S hpm)
  have hεq' : ε (coeffSumOn S q') = 0 := RingHom.mem_ker.mp (coeffSumOn_mem S hqm)
  have h0 : D (coeffSumOn S (p' * q')) = 0 :=
    map_eq_zero_of_mem_ker_sq ε D hD (coeffSumOn_mem S (coeff_mul_mem hpm hqm))
  rw [hprod]
  simp only [coeffSumOn_add, map_add, h0, add_zero, coeffSumOn_C_mul, hD a, hD b, hεp', hεq',
    zero_smul, coeffSumOn_C]
  conv_rhs => rw [hqq, hpp]
  simp only [coeffSumOn_add, coeffSumOn_C, map_add, smul_add]
  split_ifs
  · rw [hD a]; abel
  · simp only [map_zero, smul_zero, zero_add]

section Smul

variable (S : ℤ → Prop) [DecidablePred S]

theorem coeffSumOn_smul (a : H) (p : LaurentPolynomial H) :
    coeffSumOn S (a • p) = a * coeffSumOn S p := by
  rw [smul_eq_C_mul, coeffSumOn_C_mul]

theorem coeffSumOn_of_coeff_eq_single {p : LaurentPolynomial H} {m : ℤ} {x : H}
    (hp : p.coeff = Finsupp.single m x) : coeffSumOn S p = if S m then x else 0 := by
  classical
  rw [coeffSumOn, hp]
  split_ifs with h
  · rw [Finsupp.filter_single_of_pos _ h, Finsupp.sum_single_index rfl]
  · rw [Finsupp.filter_single_of_neg _ h, Finsupp.sum_zero_index]

theorem coeffSumOn_add_not (p : LaurentPolynomial H) :
    coeffSumOn S p + coeffSumOn (fun n => ¬ S n) p = p.coeff.sum fun _ a => a := by
  classical
  rw [coeffSumOn, coeffSumOn, ← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.filter_add_filter_not]

/-- Any `H`-algebra evaluation sending every `T n` to `1` is the sum of all coefficients. -/
theorem eval_eq_sum_coeff (e : LaurentPolynomial H →ₐ[H] H) (he : ∀ n, e (T n) = 1)
    (p : LaurentPolynomial H) : e p = p.coeff.sum fun _ a => a := by
  classical
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, AddMonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
  | C_mul_T n a =>
    have hT : (C a * T n : LaurentPolynomial H).coeff = Finsupp.single n a := by
      rw [← LaurentPolynomial.single_eq_C_mul_T]; rfl
    rw [map_mul, he, mul_one, hT, Finsupp.sum_single_index rfl]
    exact (e.commutes a)

end Smul

/-! ### Abstract splitting of derivations along a degree-zero-concentrated coaction -/

section Split

variable {L : Type*} [CommRing L] [Algebra R L] [Algebra H L]

/-- Hypotheses on `c` (for universal conjugation by a cocharacter: counit of coefficients,
evaluation at `1`, and coefficients are weight vectors). -/
structure CoactionData (ε : H →ₐ[R] R) (c : H →ₐ[R] LaurentPolynomial H) : Prop where
  counit_coeff : ∀ h n, ε ((c h).coeff n) = if n = 0 then ε h else 0
  sum_coeff : ∀ h, ((c h).coeff.sum fun _ a => a) = h
  coeff_coeff : ∀ h m, (c ((c h).coeff m)).coeff = Finsupp.single m ((c h).coeff m)

/-- The `R`-linear map `h ↦ ∑_{S n} (c h)_n`. -/
noncomputable def coeffSumOnLinear (c : H →ₐ[R] LaurentPolynomial H) (S : ℤ → Prop)
    [DecidablePred S] : H →ₗ[R] H where
  toFun h := coeffSumOn S (c h)
  map_add' x y := by rw [map_add, coeffSumOn_add]
  map_smul' r x := by
    rw [map_smul, ← algebraMap_smul H r (c x), coeffSumOn_smul, RingHom.id_apply,
      Algebra.smul_def]

theorem smul_eq_counit_smul {ε : H →ₐ[R] R}
    (hL : ∀ x : H, algebraMap H L x = algebraMap R L (ε x)) (x : H) (m : L) :
    x • m = ε x • m := by
  rw [Algebra.smul_def, Algebra.smul_def, hL]

/-- **The `S`-part of a derivation along `ε`.** -/
noncomputable def splitDerivation {ε : H →ₐ[R] R} {c : H →ₐ[R] LaurentPolynomial H}
    (hL : ∀ x : H, algebraMap H L x = algebraMap R L (ε x)) (hc : CoactionData ε c)
    (S : ℤ → Prop) [DecidablePred S] (D : Derivation R H L) : Derivation R H L :=
  Derivation.mk' (D.toLinearMap ∘ₗ coeffSumOnLinear c S) fun a b => by
    have hD : ∀ x y : H, D.toLinearMap (x * y) =
        ε x • D.toLinearMap y + ε y • D.toLinearMap x := by
      intro x y
      change D (x * y) = ε x • D y + ε y • D x
      rw [Derivation.leibniz, smul_eq_counit_smul hL, smul_eq_counit_smul hL, add_comm]
    have hconc : ∀ x : H, ∀ i : ℤ, i ≠ 0 → ε ((c x).coeff i) = 0 := by
      intro x i hi; rw [hc.counit_coeff]; exact ite_eq_right_iff.mpr fun h => absurd h hi
    have h0 : ∀ x : H, ε ((c x).coeff 0) = ε x := by
      intro x; rw [hc.counit_coeff]; exact ite_eq_left_iff.mpr fun h => absurd rfl h
    change D.toLinearMap (coeffSumOn S (c (a * b))) =
      a • D.toLinearMap (coeffSumOn S (c b)) + b • D.toLinearMap (coeffSumOn S (c a))
    rw [map_mul, map_coeffSumOn_mul ε D.toLinearMap S hD (hconc a) (hconc b), h0, h0,
      smul_eq_counit_smul hL, smul_eq_counit_smul hL]

variable {ε : H →ₐ[R] R} {c : H →ₐ[R] LaurentPolynomial H}

theorem splitDerivation_apply (hL : ∀ x : H, algebraMap H L x = algebraMap R L (ε x))
    (hc : CoactionData ε c) (S : ℤ → Prop) [DecidablePred S] (D : Derivation R H L) (h : H) :
    splitDerivation hL hc S D h = D (coeffSumOn S (c h)) := rfl

theorem splitDerivation_add_not (hL : ∀ x : H, algebraMap H L x = algebraMap R L (ε x))
    (hc : CoactionData ε c) (S : ℤ → Prop) [DecidablePred S] (D : Derivation R H L) :
    splitDerivation hL hc S D + splitDerivation hL hc (fun n => ¬ S n) D = D := by
  ext h
  rw [Derivation.add_apply, splitDerivation_apply, splitDerivation_apply, ← map_add,
    coeffSumOn_add_not, hc.sum_coeff]

theorem splitDerivation_coeff (hL : ∀ x : H, algebraMap H L x = algebraMap R L (ε x))
    (hc : CoactionData ε c) (S : ℤ → Prop) [DecidablePred S] (D : Derivation R H L) (h : H)
    (m : ℤ) :
    splitDerivation hL hc S D ((c h).coeff m) = if S m then D ((c h).coeff m) else 0 := by
  rw [splitDerivation_apply, coeffSumOn_of_coeff_eq_single S (hc.coeff_coeff h m)]
  split_ifs <;> simp

/-- A derivation along `ε` that vanishes on a generating set inside `ker ε` vanishes on the
ideal it generates. -/
theorem derivation_eq_zero_of_mem_span (hL : ∀ x : H, algebraMap H L x = algebraMap R L (ε x))
    (D : Derivation R H L) {s : Set H} (hs : ∀ y ∈ s, D y = 0 ∧ ε y = 0) {x : H}
    (hx : x ∈ Ideal.span s) : D x = 0 ∧ ε x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hs y hy
  | zero => exact ⟨D.map_zero, ε.map_zero⟩
  | add a b _ _ ha hb =>
    exact ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [map_add, ha.2, hb.2, add_zero]⟩
  | smul a b _ hb =>
    refine ⟨?_, by rw [smul_eq_mul, map_mul, hb.2, mul_zero]⟩
    rw [smul_eq_mul, Derivation.leibniz, hb.1, smul_zero, zero_add, smul_eq_counit_smul hL, hb.2,
      zero_smul]

/-- **Abstract tangent splitting.** A derivation along `ε` is the sum of a derivation vanishing on
the ideal generated by the positive-degree coefficients of `c` and by `c₀(h) - ε(h)`, and a
derivation vanishing on the ideal generated by the negative-degree coefficients of `c`. -/
theorem exists_derivation_split (hL : ∀ x : H, algebraMap H L x = algebraMap R L (ε x))
    (hc : CoactionData ε c) (D : Derivation R H L) :
    ∃ Dm Dp : Derivation R H L, D = Dm + Dp ∧
      (∀ x ∈ Ideal.span ({y | ∃ h : H, ∃ m : ℤ, 0 < m ∧ (c h).coeff m = y} ∪
          {y | ∃ h : H, (c h).coeff 0 - algebraMap R H (ε h) = y}), Dm x = 0) ∧
      (∀ x ∈ Ideal.span {y | ∃ h : H, ∃ m : ℤ, m < 0 ∧ (c h).coeff m = y}, Dp x = 0) := by
  classical
  refine ⟨splitDerivation hL hc (fun n => ¬ (0 ≤ n)) D, splitDerivation hL hc (fun n => 0 ≤ n) D,
    ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [add_comm, splitDerivation_add_not]
  · refine (derivation_eq_zero_of_mem_span hL _ (fun y hy => ?_) hx).1
    rcases hy with ⟨h, m, hm, rfl⟩ | ⟨h, rfl⟩
    · refine ⟨?_, ?_⟩
      · rw [splitDerivation_coeff]; exact ite_eq_right_iff.mpr fun h => absurd hm.le h
      · rw [hc.counit_coeff]; exact ite_eq_right_iff.mpr fun h => absurd h hm.ne'
    · refine ⟨?_, ?_⟩
      · rw [map_sub, splitDerivation_coeff, Derivation.map_algebraMap, sub_zero]
        exact ite_eq_right_iff.mpr fun h => absurd le_rfl h
      · rw [map_sub, hc.counit_coeff, AlgHom.commutes, Algebra.algebraMap_self,
          RingHom.id_apply]
        simp
  · refine (derivation_eq_zero_of_mem_span hL _ (fun y hy => ?_) hx).1
    rcases hy with ⟨h, m, hm, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [splitDerivation_coeff]; exact ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hm)
    · rw [hc.counit_coeff]; exact ite_eq_right_iff.mpr fun h => absurd h hm.ne

end Split

end Core

section Conjugation

open WithConv TauCeti

variable {R : Type*} {H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- Universal conjugation by a cocharacter satisfies the three coefficient identities. -/
theorem coactionData_conjugationAlgHom (l : H →ₐc[R] LaurentPolynomial R) :
    CoactionData (Bialgebra.counitAlgHom R H) (Cocharacter.conjugationAlgHom l) where
  counit_coeff h n := counit_coeff_conjugationAlgHom l h n
  sum_coeff h := by
    rw [← eval_eq_sum_coeff (laurentEval (R := H) (1 : Hˣ)) laurentEval_one_T]
    exact laurentEval_one_conjugationAlgHom l h
  coeff_coeff h m := by
    ext k
    rw [coeff_conjugationAlgHom_coeff, Finsupp.single_apply]
    by_cases hk : k = m
    · subst hk; simp
    · simp [hk, Ne.symm hk]

/-- **Tangent splitting for the big cell (Milne 13.33(d), tangent step).** Every derivation along
the counit is `D₋ + D₊` with `D₋` zero on the whole ideal of `U(l⁻¹)` and `D₊` zero on the whole
ideal of `P(l)`. -/
theorem exists_derivation_split_unipotentOpposite_parabolic (l : H →ₐc[R] LaurentPolynomial R)
    {L : Type*} [CommRing L] [Algebra R L] [Algebra H L]
    (hL : ∀ x : H, algebraMap H L x = algebraMap R L (Coalgebra.counit (R := R) x))
    (D : Derivation R H L) :
    ∃ Dm Dp : Derivation R H L, D = Dm + Dp ∧
      (∀ x ∈ BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter, Dm x = 0) ∧
      (∀ x ∈ Cocharacter.parabolicDefiningHopfIdeal l, Dp x = 0) := by
  obtain ⟨Dm, Dp, hD, hm, hp⟩ := exists_derivation_split (ε := Bialgebra.counitAlgHom R H)
    (c := Cocharacter.conjugationAlgHom l) hL (coactionData_conjugationAlgHom l) D
  refine ⟨Dm, Dp, hD, fun x hx => hm x ?_, fun x hx => hp x ?_⟩
  · rw [← HopfIdeal.mem_toIdeal, BialgHom.unipotentDefiningHopfIdeal_toIdeal,
      Cocharacter.parabolicDefiningHopfIdeal_toIdeal] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    refine Ideal.add_mem _ (Ideal.span_mono ?_ hy) (Ideal.span_mono ?_ hz)
    · rintro _ ⟨h, n, hn, rfl⟩
      refine Or.inl ⟨h, -n, neg_pos.mpr hn, ?_⟩
      rw [coeff_conjugationAlgHom_oppositeCocharacter]
    · rintro _ ⟨h, rfl⟩
      refine Or.inr ⟨h, ?_⟩
      rw [coeff_conjugationAlgHom_oppositeCocharacter, neg_zero]
      all_goals rfl
  · rw [← HopfIdeal.mem_toIdeal, Cocharacter.parabolicDefiningHopfIdeal_toIdeal] at hx
    exact hx

end Conjugation

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
