import LocalDensityMass.Foundations.OrthogonalGroups.CharacteristicTwoSymmetry

/-! The odd-case symmetry lift retains the polar radical line,
full quadratic isometry and quotient transvection, without assuming
polar nondegeneracy of the quadratic space. -/
noncomputable section
open Module
namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V)

/-- Whole linear transvection expression, before quotienting the radical line. -/
def transvectionLinear (v : V) (c : K) : V →ₗ[K] V where
  toFun x := x + (c * QuadraticMap.polar Q x v) • v
  map_add' x y := by
    simp only [QuadraticMap.polar_add_left, mul_add, add_smul]
    abel
  map_smul' a x := by
    simp only [QuadraticMap.polar_smul_left, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]
    rw [mul_left_comm]
omit [CharP K 2] in
@[simp] theorem transvectionLinear_apply (v x : V) (c : K) :
    transvectionLinear Q v c x = x + (c * QuadraticMap.polar Q x v) • v := rfl

theorem transvectionLinear_involutive (v : V) (c : K) :
    Function.Involutive (transvectionLinear Q v c) := by
  intro x
  simp only [transvectionLinear_apply, QuadraticMap.polar_add_left,
    QuadraticMap.polar_smul_left, symmetry_polar_self, smul_zero, add_zero]
  rw [add_assoc, ← add_smul, ← two_mul]
  have ht : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  rw [ht, zero_mul, zero_smul, add_zero]


/-- Entire raw polar preservation, even if its radical is nonzero. -/
theorem transvectionLinear_polar (v x y : V) (c : K) :
    QuadraticMap.polar Q (transvectionLinear Q v c x) (transvectionLinear Q v c y) =
      QuadraticMap.polar Q x y := by
  simp only [transvectionLinear_apply, QuadraticMap.polar_add_left,
    QuadraticMap.polar_add_right, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, symmetry_polar_self, smul_eq_mul]
  rw [QuadraticMap.polar_comm _ v y]
  have ht : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  linear_combination ht * (c * QuadraticMap.polar Q x v * QuadraticMap.polar Q y v)

/-- No quadratic form is descended along this line: Q(r)=1 is retained. -/
def radicalLine (r : V) : Submodule K V := Submodule.span K {r}

/-- The transvection on V/(K r), derived from the radical condition. -/
def quotientTransvectionLinear (r v : V) (c : K)
    (hr : ∀ x, QuadraticMap.polar Q r x = 0) :
    (V ⧸ radicalLine (K := K) r) →ₗ[K] (V ⧸ radicalLine (K := K) r) :=
  (radicalLine (K := K) r).liftQ ((radicalLine (K := K) r).mkQ.comp (transvectionLinear Q v c)) (by
    apply Submodule.span_le.mpr
    intro x hx
    have hxr : x = r := Set.mem_singleton_iff.mp hx
    subst x
    change (radicalLine (K := K) r).mkQ (transvectionLinear Q v c r) = 0
    simp only [transvectionLinear_apply, hr v, mul_zero, zero_smul, add_zero]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span (Set.mem_singleton r)))

omit [CharP K 2] in
@[simp] theorem quotientTransvectionLinear_mk (r v x : V) (c : K)
    (hr : ∀ y, QuadraticMap.polar Q r y = 0) :
    quotientTransvectionLinear Q r v c hr ((radicalLine (K := K) r).mkQ x) =
      (radicalLine (K := K) r).mkQ x + (c * QuadraticMap.polar Q x v) • (radicalLine (K := K) r).mkQ v := by
  change (radicalLine (K := K) r).mkQ (x + (c * QuadraticMap.polar Q x v) • v) = _
  rw [map_add, map_smul]

theorem quotientTransvectionLinear_involutive (r v : V) (c : K)
    (hr : ∀ x, QuadraticMap.polar Q r x = 0) :
    Function.Involutive (quotientTransvectionLinear Q r v c hr) := by
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) z
  change (radicalLine (K := K) r).mkQ (transvectionLinear Q v c (transvectionLinear Q v c x)) =
    (radicalLine (K := K) r).mkQ x
  rw [transvectionLinear_involutive]

/-- Both inverse quotient actions are the transvection. -/
def quotientTransvectionEquiv (r v : V) (c : K)
    (hr : ∀ x, QuadraticMap.polar Q r x = 0) :
    (V ⧸ radicalLine (K := K) r) ≃ₗ[K] (V ⧸ radicalLine (K := K) r) where
  toLinearMap := quotientTransvectionLinear Q r v c hr
  invFun := quotientTransvectionLinear Q r v c hr
  left_inv := quotientTransvectionLinear_involutive Q r v c hr
  right_inv := quotientTransvectionLinear_involutive Q r v c hr


omit [CharP K 2] in
/-- Raw polar form on V/(K r), without descending Q along a vector of norm one. -/
def quotientPolar (r : V) (hr : ∀ x, QuadraticMap.polar Q r x = 0) :
    LinearMap.BilinForm K (V ⧸ radicalLine (K := K) r) := by
  let S := radicalLine (K := K) r
  let f : V →ₗ[K] (V ⧸ S) →ₗ[K] K :=
    { toFun x := S.liftQ (Q.polarBilin x) (by
        change Submodule.span K {r} ≤ _
        rw [Submodule.span_le]
        intro z hz
        have hzr : z = r := Set.mem_singleton_iff.mp hz
        subst z
        change QuadraticMap.polar Q x r = 0
        rw [QuadraticMap.polar_comm, hr x])
      map_add' x y := by
        apply LinearMap.ext
        intro z
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective S z
        exact Q.polar_add_left x y z
      map_smul' a x := by
        apply LinearMap.ext
        intro z
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective S z
        exact Q.polar_smul_left a x z }
  exact S.liftQ f (by
    change Submodule.span K {r} ≤ _
    rw [Submodule.span_le]
    intro z hz
    have hzr : z = r := Set.mem_singleton_iff.mp hz
    subst z
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S x
    exact hr x)

omit [CharP K 2] in
@[simp] theorem quotientPolar_mk (r x y : V)
    (hr : ∀ z, QuadraticMap.polar Q r z = 0) :
    quotientPolar Q r hr ((radicalLine (K := K) r).mkQ x)
      ((radicalLine (K := K) r).mkQ y) = QuadraticMap.polar Q x y := rfl

/-- The quotient form is alternating, including a zero quotient. -/
theorem quotientPolar_isAlt (r : V) (hr : ∀ x, QuadraticMap.polar Q r x = 0) :
    (quotientPolar Q r hr).IsAlt := by
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) z
  exact symmetry_polar_self Q x

/-- True polar-form preservation by both inverse quotient transvection actions. -/
theorem quotientTransvectionEquiv_polar (r v : V) (c : K)
    (hr : ∀ x, QuadraticMap.polar Q r x = 0) (x y : V ⧸ radicalLine (K := K) r) :
    quotientPolar Q r hr (quotientTransvectionEquiv Q r v c hr x)
      (quotientTransvectionEquiv Q r v c hr y) = quotientPolar Q r hr x y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) y
  change QuadraticMap.polar Q (transvectionLinear Q v c x) (transvectionLinear Q v c y) =
    QuadraticMap.polar Q x y
  exact transvectionLinear_polar Q v x y c

omit [CharP K 2] in
/-- Literal whole normalized Q and raw polar of the shifted radical direction. -/
theorem radical_shift_quadratic (r v : V) (a : K)
    (hr : ∀ x, QuadraticMap.polar Q r x = 0) (hQr : Q r = 1) :
    Q (v + a • r) = Q v + a^2 := by
  rw [QuadraticMap.map_add Q, Q.map_smul, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_comm _ v r, hr v, hQr]
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, pow_two]

omit [CharP K 2] in
/-- Geometric square root constructs the normalized lift parameter. -/
theorem exists_radical_shift [IsAlgClosed K] (r v : V) (c : K)
    (hr : ∀ x, QuadraticMap.polar Q r x = 0) (hQr : Q r = 1) (hc : c ≠ 0) :
    ∃ a : K, Q (v + a • r) = c⁻¹ ∧ Q (v + a • r) ≠ 0 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (c⁻¹ - Q v) (by decide : 0 < 2)
  refine ⟨a, ?_, ?_⟩
  · rw [radical_shift_quadratic Q r v a hr hQr, ha, add_sub_cancel]
  · rw [radical_shift_quadratic Q r v a hr hQr, ha, add_sub_cancel]
    exact inv_ne_zero hc

/-- The full lifted symmetry gives exactly the transvection on the radical quotient; both full inverse actions are already the same symmetry. -/
theorem radical_shift_symmetry_quotient (r v x : V) (a c : K)
    (hr : ∀ y, QuadraticMap.polar Q r y = 0)
    (hshift : Q (v + a • r) = c⁻¹) (hc : c ≠ 0) :
    (radicalLine (K := K) r).mkQ (symmetryIsometry Q (v + a • r) (hshift.symm ▸ inv_ne_zero hc) x) =
      quotientTransvectionEquiv Q r v c hr ((radicalLine (K := K) r).mkQ x) := by
  have hx : QuadraticMap.polar Q x (v + a • r) = QuadraticMap.polar Q x v := by
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_comm _ x r, hr x, smul_zero, add_zero]
  have hmk : (radicalLine (K := K) r).mkQ (v + a • r) = (radicalLine (K := K) r).mkQ v := by
    rw [map_add, map_smul]
    have hz : (radicalLine (K := K) r).mkQ r = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_singleton r))
    rw [hz, smul_zero, add_zero]
  rw [symmetryIsometry_apply, map_add, map_smul, hx, hshift, hmk]
  change _ = quotientTransvectionLinear Q r v c hr ((radicalLine (K := K) r).mkQ x)
  rw [quotientTransvectionLinear_mk]
  congr 2
  simp only [div_eq_mul_inv, inv_inv, mul_comm]
end LocalDensityMass.Quadratic
