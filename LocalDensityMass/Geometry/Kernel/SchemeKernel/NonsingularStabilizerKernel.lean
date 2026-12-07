import LocalDensityMass.Foundations.OrthogonalGroups.OddQuadraticGeneration

/-! Whole kernel of restriction to the r-perpendicular hyperplane.
The two possible maps are identity and the symmetry in r. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V) (r : V)

omit [CharP K 2] in
/-- All vectors have hyperplane-plus-transverse coordinates. -/
theorem nonsingularPerp_decomposition (v x : V)
    (hv : QuadraticMap.polar Q r v ≠ 0) :
    x - (QuadraticMap.polar Q r x / QuadraticMap.polar Q r v) • v ∈ nonsingularPerp Q r := by
  apply (mem_nonsingularPerp Q r _).mpr
  rw [sub_eq_add_neg,QuadraticMap.polar_add_right,QuadraticMap.polar_neg_right,
    QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]
  rw [div_mul_cancel₀ _ hv,add_neg_cancel]

omit [CharP K 2] in
/-- Fixing every hyperplane vector forces the entire transverse displacement
into the Kr, without a selected-coordinate or density assumption. -/
theorem nonsingularRestriction_displacement [FiniteDimensional K V] (hN : Q.polarBilin.Nondegenerate)
    (g : nonsingularStabilizer Q r) (hg : nonsingularRestrictionHom Q r g = 1) (v : V) :
    g.val.val v - v ∈ radicalLine (K := K) r := by
  rw [← nonsingularPerp_orthogonal Q r hN]
  intro x hx
  have hfix : g.val.val x = x := by
    have h := congrArg (fun a => ((a : orthogonalGroup (nonsingularPerpQuadratic Q r)).val
      (⟨x,hx⟩ : nonsingularPerp Q r) : V)) hg
    exact h
  have hp := isometry_polar Q (orthogonalIsometry g.val) x v
  change QuadraticMap.polar Q (g.val.val x) (g.val.val v) = QuadraticMap.polar Q x v at hp
  rw [hfix] at hp
  change QuadraticMap.polar Q x (g.val.val v-v) = 0
  rw [sub_eq_add_neg,QuadraticMap.polar_add_right,QuadraticMap.polar_neg_right,hp,add_neg_cancel]

/-- Entire restriction kernel consists of exactly identity and symmetry_r. -/
theorem nonsingularRestriction_kernel_cases [FiniteDimensional K V] (hN : Q.polarBilin.Nondegenerate)
    (hQr : Q r = 1) (g : nonsingularStabilizer Q r)
    (hg : nonsingularRestrictionHom Q r g = 1) :
    g.val = 1 ∨ g.val = quadraticSymmetry Q r (hQr.symm ▸ one_ne_zero) := by
  have hr0 : r ≠ 0 := by intro hz; exact one_ne_zero (hQr.symm.trans (hz ▸ Q.map_zero))
  obtain ⟨v,hv⟩ : ∃ v, QuadraticMap.polar Q r v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hr0 (hN.1 r h)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (nonsingularRestriction_displacement Q r hN g hg v)
  have hgv : g.val.val v = v + a • r := by
    exact (sub_eq_iff_eq_add.mp ha.symm).trans (add_comm _ _)
  have hcoef : a * (a + QuadraticMap.polar Q r v) = 0 := by
    have hn := g.val.property v
    rw [hgv,QuadraticMap.map_add Q,Q.map_smul,hQr,
      QuadraticMap.polar_smul_right,QuadraticMap.polar_comm Q v r] at hn
    simp only [smul_eq_mul,mul_one] at hn
    linear_combination hn
  have hfix (x : nonsingularPerp Q r) : g.val.val x = (x : V) := by
    exact congrArg (fun a => ((a : orthogonalGroup (nonsingularPerpQuadratic Q r)).val x : V)) hg
  have hwhole (x : V) : g.val.val x = x +
      ((QuadraticMap.polar Q r x / QuadraticMap.polar Q r v) * a) • r := by
    let t := QuadraticMap.polar Q r x / QuadraticMap.polar Q r v
    let c : nonsingularPerp Q r := ⟨x-t•v,nonsingularPerp_decomposition Q r v x hv⟩
    calc
      g.val.val x = g.val.val ((c : V)+t•v) := by congr 1; exact (sub_add_cancel x (t•v)).symm
      _ = (c : V)+t•(v+a•r) := by rw [map_add,map_smul,hfix,hgv]
      _ = x+(t*a)•r := by dsimp [c]; module
  rcases mul_eq_zero.mp hcoef with ha0 | hab
  · left
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rw [hwhole,ha0,mul_zero,zero_smul,add_zero]
    rfl
  · have hab' : a = QuadraticMap.polar Q r v := by
      have ht : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
      linear_combination hab - ht * QuadraticMap.polar Q r v
    right
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rw [hwhole,hab',div_mul_cancel₀ _ hv,quadraticSymmetry_apply,hQr,div_one,
      QuadraticMap.polar_comm Q r x]

/-- The r-symmetry fixes every hyperplane point and is itself in the kernel. -/
theorem nonsingularRestriction_radical_symmetry (hQr : Q r = 1) :
    ∃ g : nonsingularStabilizer Q r,
      g.val = quadraticSymmetry Q r (hQr.symm ▸ one_ne_zero) ∧
      nonsingularRestrictionHom Q r g = 1 := by
  let g : nonsingularStabilizer Q r :=
    ⟨quadraticSymmetry Q r (hQr.symm ▸ one_ne_zero),by
      change (quadraticSymmetry Q r _).val r = r
      rw [quadraticSymmetry_apply,symmetry_polar_self,zero_div,zero_smul,add_zero]⟩
  refine ⟨g,rfl,?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change (quadraticSymmetry Q r _).val x = (x : V)
  rw [quadraticSymmetry_apply,QuadraticMap.polar_comm Q (x : V) r,
    (mem_nonsingularPerp Q r x).mp x.property,zero_div,zero_smul,add_zero]

/-- Exact constructed hyperplane data. This is an output, never an input
certificate to the lattice-facing theorem. -/
structure NonsingularGeometry : Prop where
  norm : Q r = 1
  kernel : LinearMap.ker (nonsingularPerpQuadratic Q r).polarBilin =
    radicalLine (K := K) (nonsingularPerpVector Q r)
  regular : radical (nonsingularPerpQuadratic Q r) = ⊥
  codimension : Module.finrank K (nonsingularPerp Q r) + 1 = Module.finrank K V
  kernel_cases : ∀ g : nonsingularStabilizer Q r, nonsingularRestrictionHom Q r g = 1 →
    g.val = 1 ∨ g.val = quadraticSymmetry Q r (norm.symm ▸ one_ne_zero)

/-- Construction from polar nondegeneracy and the retained norm-one vector. -/
theorem nonsingularGeometry [FiniteDimensional K V] (hN : Q.polarBilin.Nondegenerate)
    (hQr : Q r = 1) : NonsingularGeometry Q r :=
  ⟨hQr,nonsingularPerp_kernel Q r hN,nonsingularPerp_regular Q r hN hQr,
    nonsingularPerp_finrank Q r hN hQr,fun g hg => nonsingularRestriction_kernel_cases Q r hN hQr g hg⟩

end LocalDensityMass.Quadratic
