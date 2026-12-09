import LocalDensityMass.Geometry.Kernel.SchemeKernel.ScalarBilinearKernel
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalScheme
import Mathlib.Algebra.CharP.Reduced

/-! Odd-factor scheme preparation: whole radical-line action over all algebras.
Only reduced tests force a fixed radical vector; the full mu_2 scalar is retained. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {k T V : Type u} [Field k] [CharP k 2] [CommRing T] [Algebra k T]
  [AddCommGroup V] [Module k V] [Module.Free k V]
  (Q : QuadraticForm k V) (r₀ : V) (hQr : Q r₀ ≠ 0)
  (hker : LinearMap.ker Q.polarBilin = Submodule.span k {r₀})

include hker in
/-- The same full polar kernel extends exactly to every algebra, not only fields. -/
theorem scalar_polar_kernel_eq_line :
    LinearMap.ker (ScalarExtension.quadratic (T := T) Q).polarBilin =
      Submodule.span T {(1 : T) ⊗ₜ[k] r₀} := by
  rw [ScalarExtension.quadratic_polar]
  exact ScalarExtension.bilinear_ring_kernel_eq_span Q.polarBilin r₀ hker

include hQr hker
/-- Every true receiving isometry retains its mu_2 radical-line scalar. -/
theorem isometry_radical_scalar
    (g : (ScalarExtension.quadratic (T := T) Q).IsometryEquiv
      (ScalarExtension.quadratic (T := T) Q)) :
    ∃ a : T, a^2 = 1 ∧ g (1 ⊗ₜ[k] r₀) = a • (1 ⊗ₜ[k] r₀) := by
  have hk := scalar_polar_kernel_eq_line (T := T) Q r₀ hker
  have hr : (1 : T) ⊗ₜ[k] r₀ ∈
      LinearMap.ker (ScalarExtension.quadratic (T := T) Q).polarBilin :=
    by
      rw [hk]
      exact Submodule.subset_span (Set.mem_singleton _)
  have hg : g (1 ⊗ₜ[k] r₀) ∈
      LinearMap.ker (ScalarExtension.quadratic (T := T) Q).polarBilin := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := g.surjective y
    change QuadraticMap.polar (ScalarExtension.quadratic (T := T) Q)
      (g (1 ⊗ₜ[k] r₀)) (g x) = 0
    have hp : QuadraticMap.polar (ScalarExtension.quadratic (T := T) Q)
        (g (1 ⊗ₜ[k] r₀)) (g x) =
      QuadraticMap.polar (ScalarExtension.quadratic (T := T) Q) (1 ⊗ₜ[k] r₀) x := by
      simp only [QuadraticMap.polar, ← map_add, g.map_app]
    exact hp.trans (LinearMap.congr_fun hr x)
  rw [hk] at hg
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hg
  refine ⟨a, ?_, ha.symm⟩
  have hp := g.map_app (1 ⊗ₜ[k] r₀)
  rw [← ha, QuadraticMap.map_smul, ScalarExtension.quadratic_tmul] at hp
  have hc : IsUnit (algebraMap k T (Q r₀)) :=
    (isUnit_iff_ne_zero.mpr hQr).map (algebraMap k T)
  apply hc.mul_right_cancel
  simpa only [smul_eq_mul, mul_one, one_mul, pow_two] using hp

/-- Reduction is the precise extra hypothesis needed for fixed-vector action. -/
theorem isometry_fix_radical_of_reduced [IsReduced T]
    (g : (ScalarExtension.quadratic (T := T) Q).IsometryEquiv
      (ScalarExtension.quadratic (T := T) Q)) :
    g (1 ⊗ₜ[k] r₀) = 1 ⊗ₜ[k] r₀ := by
  obtain ⟨a,ha,hg⟩ := isometry_radical_scalar Q r₀ hQr hker g
  have h2 : (2 : T) = 0 := by
    have hk : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap k T) hk
  have hn : IsNilpotent (a-1) := by
    refine ⟨2, ?_⟩
    calc
      (a-1)^2 = a^2-2*a+1 := by ring
      _ = 0 := by
        rw [ha,h2,zero_mul,sub_zero]
        simpa only [one_add_one_eq_two] using h2
  rw [hg, sub_eq_zero.mp hn.eq_zero, one_smul]

variable {r : ℕ} (b : Basis (Fin r) k V)

/-- Both full forward/inverse actions fix the radical on every reduced test. -/
theorem point_fix_radical_of_reduced [IsReduced T] (g : pointGroup b Q T) :
    NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g.val (1 ⊗ₜ[k] r₀) = 1 ⊗ₜ[k] r₀ ∧
    (NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g.val).symm (1 ⊗ₜ[k] r₀) = 1 ⊗ₜ[k] r₀ := by
  let e := Quadratic.orthogonalIsometry (pointsOrthogonalEquiv b Q T g)
  exact ⟨isometry_fix_radical_of_reduced Q r₀ hQr hker e,
    isometry_fix_radical_of_reduced Q r₀ hQr hker e.symm⟩

/-- The nilradical quotient itself is a retained reduced receiving test. -/
theorem reducedUniversalPoint_fix_radical :
    let S := Ring b Q ⧸ nilradical (Ring b Q)
    let q := Ideal.Quotient.mkₐ k (nilradical (Ring b Q))
    NaiveOrthogonal.linearEquiv 0 (b.baseChange S) (represented b Q q).val (1 ⊗ₜ[k] r₀) =
      1 ⊗ₜ[k] r₀ := by
  letI : IsReduced (Ring b Q ⧸ nilradical (Ring b Q)) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  exact (point_fix_radical_of_reduced Q r₀ hQr hker b
    (represented b Q (Ideal.Quotient.mkₐ k (nilradical (Ring b Q))))).1
end LocalDensityMass.QuadraticOrthogonal
