import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticSymmetryCorrections
import LocalDensityMass.Geometry.Residual.SymplecticComplement
import LocalDensityMass.Geometry.Residual.OddSymplecticComparison

/-! The nonsingular-vector hyperplane, its entire polar kernel, and
restriction of the same whole quadratic isometries. Q is restricted, never
passed to the radical quotient. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V) (r : V)

/-- Literal polar perpendicular hyperplane of the chosen vector. -/
def nonsingularPerp : Submodule K V := LinearMap.BilinForm.orthogonal Q.polarBilin (radicalLine (K := K) r)

omit [CharP K 2] in
@[simp] theorem mem_nonsingularPerp (x : V) :
    x ∈ nonsingularPerp Q r ↔ QuadraticMap.polar Q r x = 0 := by
  constructor
  · intro hx
    exact hx r (Submodule.subset_span (Set.mem_singleton r))
  · intro hx y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    change QuadraticMap.polar Q (a • r) x = 0
    rw [QuadraticMap.polar_smul_left,hx,smul_zero]

/-- The quadratic polynomial on the hyperplane. -/
def nonsingularPerpQuadratic : QuadraticForm K (nonsingularPerp Q r) :=
  Q.comp (nonsingularPerp Q r).subtype

omit [CharP K 2] in
@[simp] theorem nonsingularPerpQuadratic_apply (x : nonsingularPerp Q r) :
    nonsingularPerpQuadratic Q r x = Q (x : V) := rfl

omit [CharP K 2] in
@[simp] theorem nonsingularPerp_polar (x y : nonsingularPerp Q r) :
    QuadraticMap.polar (nonsingularPerpQuadratic Q r) x y =
      QuadraticMap.polar Q (x : V) (y : V) := rfl

/-- The same vector belongs to the hyperplane because the polar form is alternating. -/
def nonsingularPerpVector : nonsingularPerp Q r :=
  ⟨r,(mem_nonsingularPerp Q r r).mpr (symmetry_polar_self Q r)⟩

@[simp] theorem nonsingularPerpVector_norm (hQr : Q r = 1) :
    nonsingularPerpQuadratic Q r (nonsingularPerpVector Q r) = 1 := hQr

theorem nonsingularPerpVector_polar (x : nonsingularPerp Q r) :
    QuadraticMap.polar (nonsingularPerpQuadratic Q r) (nonsingularPerpVector Q r) x = 0 :=
  (mem_nonsingularPerp Q r x).mp x.property

omit [CharP K 2] in
/-- Whole ambient double perpendicular is the line, with nondegeneracy and finite dimension rather than a rank certificate. -/
theorem nonsingularPerp_orthogonal [FiniteDimensional K V]
    (hN : Q.polarBilin.Nondegenerate) :
    LinearMap.BilinForm.orthogonal Q.polarBilin (nonsingularPerp Q r) = radicalLine (K := K) r := by
  exact LinearMap.BilinForm.orthogonal_orthogonal hN
    (fun x y h => (QuadraticMap.polar_comm Q y x).trans h) _

/-- Entire restricted polar kernel is the normalized vector line. -/
theorem nonsingularPerp_kernel [FiniteDimensional K V]
    (hN : Q.polarBilin.Nondegenerate) :
    LinearMap.ker (nonsingularPerpQuadratic Q r).polarBilin =
      radicalLine (K := K) (nonsingularPerpVector Q r) := by
  ext x
  constructor
  · intro hx
    have ho : (x : V) ∈ LinearMap.BilinForm.orthogonal Q.polarBilin (nonsingularPerp Q r) := by
      intro y hy
      exact (QuadraticMap.polar_comm Q y x).trans
        (congrArg (fun f : nonsingularPerp Q r →ₗ[K] K => f ⟨y,hy⟩)
          (LinearMap.mem_ker.mp hx))
    rw [nonsingularPerp_orthogonal Q r hN] at ho
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ho
    exact Submodule.mem_span_singleton.mpr ⟨a,Subtype.ext ha⟩
  · intro hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    change QuadraticMap.polar (nonsingularPerpQuadratic Q r)
      (a • nonsingularPerpVector Q r) y = 0
    rw [QuadraticMap.polar_smul_left,nonsingularPerpVector_polar,smul_zero]

/-- The restricted quadratic radical really is zero although its polar radical
is a line. This uses the entire quadratic norm and Q(r)=1. -/
theorem nonsingularPerp_regular [FiniteDimensional K V]
    (hN : Q.polarBilin.Nondegenerate) (hQr : Q r = 1) :
    radical (nonsingularPerpQuadratic Q r) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hk : x ∈ LinearMap.ker (nonsingularPerpQuadratic Q r).polarBilin := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    exact hx.2 y
  rw [nonsingularPerp_kernel Q r hN] at hk
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hk
  have hsq : a^2 = 0 := by
    have h := hx.1
    rw [← ha,(nonsingularPerpQuadratic Q r).map_smul,
      nonsingularPerpVector_norm Q r hQr] at h
    simpa only [smul_eq_mul,mul_one,pow_two] using h
  have ha0 : a = 0 := eq_zero_of_pow_eq_zero hsq
  rw [← ha,ha0,zero_smul]
  exact Submodule.zero_mem _

omit [CharP K 2] in
/-- Codimension one, without natural subtraction at the zero boundary. -/
theorem nonsingularPerp_finrank [FiniteDimensional K V]
    (hN : Q.polarBilin.Nondegenerate) (hQr : Q r = 1) :
    Module.finrank K (nonsingularPerp Q r) + 1 = Module.finrank K V := by
  have hr0 : r ≠ 0 := by intro hz; exact one_ne_zero (hQr.symm.trans (hz ▸ Q.map_zero))
  have hR : LinearMap.BilinForm.IsRefl Q.polarBilin :=
    fun x y h => (QuadraticMap.polar_comm Q y x).trans h
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal hR (radicalLine (K := K) r)
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hN,inf_bot_eq,
    finrank_bot,add_zero] at h
  change Module.finrank K (Submodule.span K {r}) + Module.finrank K (nonsingularPerp Q r) = _ at h
  rw [finrank_span_singleton hr0] at h
  omega

/-- Subgroup of Q-isometries fixing the chosen vector. -/
def nonsingularStabilizer : Subgroup (orthogonalGroup Q) where
  carrier := {g | g.val r = r}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by change g.val (h.val r) = r; rw [hh,hg]
  inv_mem' {g} hg := g.val.symm_apply_eq.mpr hg.symm

omit [CharP K 2] in
/-- Both the map and its inverse preserve the hyperplane. -/
theorem nonsingularStabilizer_preserves (g : nonsingularStabilizer Q r)
    (x : nonsingularPerp Q r) : g.val.val x ∈ nonsingularPerp Q r := by
  apply (mem_nonsingularPerp Q r _).mpr
  have h := isometry_polar Q (orthogonalIsometry g.val) r x
  change QuadraticMap.polar Q (g.val.val r) (g.val.val x) = _ at h
  rw [g.property] at h
  exact h.trans ((mem_nonsingularPerp Q r x).mp x.property)

/-- Whole restriction retains both old forward/inverse values. -/
def nonsingularRestriction (g : nonsingularStabilizer Q r) :
    orthogonalGroup (nonsingularPerpQuadratic Q r) := by
  let f : nonsingularPerp Q r →ₗ[K] nonsingularPerp Q r :=
    { toFun x := ⟨g.val.val x,nonsingularStabilizer_preserves Q r g x⟩
      map_add' x y := Subtype.ext (map_add g.val.val (x:V) (y:V))
      map_smul' a x := Subtype.ext (map_smul g.val.val a (x:V)) }
  let e : nonsingularPerp Q r ≃ₗ[K] nonsingularPerp Q r :=
    { toLinearMap := f
      invFun x := ⟨g.val.val.symm x,nonsingularStabilizer_preserves Q r g⁻¹ x⟩
      left_inv x := Subtype.ext (g.val.val.symm_apply_apply x)
      right_inv x := Subtype.ext (g.val.val.apply_symm_apply x) }
  exact ⟨e,fun x => g.val.property x⟩

omit [CharP K 2] in
@[simp] theorem nonsingularRestriction_apply (g : nonsingularStabilizer Q r)
    (x : nonsingularPerp Q r) :
    ((nonsingularRestriction Q r g).val x : V) = g.val.val x := rfl

omit [CharP K 2] in
@[simp] theorem nonsingularRestriction_symm_apply (g : nonsingularStabilizer Q r)
    (x : nonsingularPerp Q r) :
    ((nonsingularRestriction Q r g).val.symm x : V) = g.val.val.symm x := rfl

/-- True unit/product/inverse-compatible restriction homomorphism. -/
def nonsingularRestrictionHom : nonsingularStabilizer Q r →*
    orthogonalGroup (nonsingularPerpQuadratic Q r) where
  toFun := nonsingularRestriction Q r
  map_one' := by apply Subtype.ext; apply LinearEquiv.ext; intro x; rfl
  map_mul' g h := by apply Subtype.ext; apply LinearEquiv.ext; intro x; rfl

/-- Every hyperplane symmetry is the restriction of the same ambient direction. -/
def nonsingularSymmetry (v : nonsingularPerp Q r)
    (hv : nonsingularPerpQuadratic Q r v ≠ 0) : nonsingularStabilizer Q r :=
  by
    have hv' : Q v.val ≠ 0 := hv
    refine ⟨quadraticSymmetry Q v.val hv', ?_⟩
    change (quadraticSymmetry Q v.val hv').val r = r
    rw [quadraticSymmetry_apply,(mem_nonsingularPerp Q r v).mp v.property,
      zero_div,zero_smul,add_zero]

@[simp] theorem nonsingularRestrictionHom_symmetry (v : nonsingularPerp Q r)
    (hv : nonsingularPerpQuadratic Q r v ≠ 0) :
    nonsingularRestrictionHom Q r (nonsingularSymmetry Q r v hv) =
      quadraticSymmetry (nonsingularPerpQuadratic Q r) v hv := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  rfl

end LocalDensityMass.Quadratic
