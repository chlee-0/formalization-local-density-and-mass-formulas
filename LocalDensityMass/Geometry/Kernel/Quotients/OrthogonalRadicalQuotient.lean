import LocalDensityMass.Foundations.OrthogonalGroups.RadicalTransvectionLift

/-! The normalized radical quotient carries a nondegenerate
alternating form and a faithful quadratic-orthogonal action. -/
noncomputable section
open Module
namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V) (r : V)
  (hr : ∀ x, QuadraticMap.polar Q r x = 0)
  (hQr : Q r = 1)
  (hker : LinearMap.ker Q.polarBilin = radicalLine (K := K) r)

include hker in
/-- The same quotient polar form is actually nondegenerate when the whole
kernel is the retained line; odd ambient polar form remains degenerate. -/
theorem quotientPolar_nondegenerate : (quotientPolar Q r hr).Nondegenerate := by
  apply (quotientPolar_isAlt Q r hr).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro z hz
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) z
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [← hker]
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro y
  exact hz ((radicalLine (K := K) r).mkQ y)

omit [CharP K 2] in
/-- Every true quadratic isometry preserves the entire raw polar form. -/
theorem isometry_polar (g : Q.IsometryEquiv Q) (x y : V) :
    QuadraticMap.polar Q (g x) (g y) = QuadraticMap.polar Q x y := by
  simp only [QuadraticMap.polar, ← map_add, g.map_app]

include hr hQr hker
/-- Every quadratic isometry fixes the same normalized radical vector,
using whole kernel equality and field Frobenius injectivity. -/
theorem isometry_fix_radical (g : Q.IsometryEquiv Q) : g r = r := by
  have hg : g r ∈ LinearMap.ker Q.polarBilin := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := g.surjective y
    change QuadraticMap.polar Q (g r) (g x) = 0
    rw [isometry_polar, hr x]
  rw [hker] at hg
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hg
  have hsq : a^2 = 1 := by
    have h := g.map_app r
    rw [← ha, Q.map_smul, hQr] at h
    simpa only [smul_eq_mul, mul_one, pow_two] using h
  have ha1 : a = 1 := frobenius_inj K 2 (by
    simpa only [_root_.frobenius_def, one_pow] using hsq)
  rw [← ha, ha1, one_smul]

/-- Quadratic isometry induces a true quotient linear map, derived
from the fixed-vector law rather than a preservation certificate. -/
def isometryQuotientLinear (g : Q.IsometryEquiv Q) :
    (V ⧸ radicalLine (K := K) r) →ₗ[K] (V ⧸ radicalLine (K := K) r) :=
  (radicalLine (K := K) r).mapQ (radicalLine (K := K) r) g.toLinearEquiv.toLinearMap (by
    change Submodule.span K {r} ≤ _
    rw [Submodule.span_singleton_le_iff_mem]
    change g r ∈ radicalLine (K := K) r
    rw [isometry_fix_radical Q r hr hQr hker g]
    exact Submodule.subset_span (Set.mem_singleton r))

@[simp] theorem isometryQuotientLinear_mk (g : Q.IsometryEquiv Q) (x : V) :
    isometryQuotientLinear Q r hr hQr hker g ((radicalLine (K := K) r).mkQ x) =
      (radicalLine (K := K) r).mkQ (g x) := rfl

/-- Both quotient inverse projections are the old isometry/inverse. -/
def isometryQuotientEquiv (g : Q.IsometryEquiv Q) :
    (V ⧸ radicalLine (K := K) r) ≃ₗ[K] (V ⧸ radicalLine (K := K) r) where
  toLinearMap := isometryQuotientLinear Q r hr hQr hker g
  invFun := isometryQuotientLinear Q r hr hQr hker g.symm
  left_inv := by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) z
    change (radicalLine (K := K) r).mkQ (g.symm (g x)) = _
    exact congrArg (radicalLine (K := K) r).mkQ (g.toLinearEquiv.symm_apply_apply x)
  right_inv := by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) z
    change (radicalLine (K := K) r).mkQ (g (g.symm x)) = _
    exact congrArg (radicalLine (K := K) r).mkQ (g.toLinearEquiv.apply_symm_apply x)

/-- Every quotient isometry preserves the nondegenerate alternating form. -/
theorem isometryQuotientEquiv_polar (g : Q.IsometryEquiv Q)
    (x y : V ⧸ radicalLine (K := K) r) :
    quotientPolar Q r hr (isometryQuotientEquiv Q r hr hQr hker g x)
      (isometryQuotientEquiv Q r hr hQr hker g y) = quotientPolar Q r hr x y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) y
  exact isometry_polar Q g x y

/-- Equal quotient actions detect the entire true quadratic isometry. -/
theorem isometryQuotientEquiv_injective :
    Function.Injective (isometryQuotientEquiv Q r hr hQr hker) := by
  intro g h heq
  apply DFunLike.ext
  intro x
  have he : (radicalLine (K := K) r).mkQ (g x - h x) = 0 := by
    have hx := congrArg (fun f : (V ⧸ radicalLine (K := K) r) ≃ₗ[K] _ =>
      f ((radicalLine (K := K) r).mkQ x)) heq
    change (radicalLine (K := K) r).mkQ (g x) = (radicalLine (K := K) r).mkQ (h x) at hx
    rw [map_sub, hx, sub_self]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp he)
  have hsum : g x = h x + a • r := by
    exact (sub_eq_iff_eq_add.mp ha.symm).trans (add_comm _ _)
  have hasq : a^2 = 0 := by
    have hnorm : Q (g x) = Q (h x) := (g.map_app x).trans (h.map_app x).symm
    rw [hsum, radical_shift_quadratic Q r (h x) a hr hQr] at hnorm
    exact add_eq_left.mp hnorm
  have ha0 : a = 0 := eq_zero_of_pow_eq_zero hasq
  rw [hsum, ha0, zero_smul, add_zero]
end LocalDensityMass.Quadratic
