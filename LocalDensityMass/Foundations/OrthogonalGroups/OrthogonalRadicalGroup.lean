import LocalDensityMass.Geometry.Kernel.Quotients.OrthogonalRadicalQuotient

/-! A true faithful group homomorphism to automorphisms preserving the quotient polar form. No target group law certificate is supplied. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
/-- True linear isometry subgroup of a whole bilinear form, including zero spaces. -/
def polarIsometryGroup (B : LinearMap.BilinForm K W) : Subgroup (W ≃ₗ[K] W) where
  carrier := {g | ∀ x y, B (g x) (g y) = B x y}
  one_mem' x y := rfl
  mul_mem' {g h} hg hh x y := by
    change B (g (h x)) (g (h y)) = B x y
    rw [hg, hh]
  inv_mem' {g} hg x y := by
    have h := hg (g.symm x) (g.symm y)
    rw [g.apply_symm_apply, g.apply_symm_apply] at h
    exact h.symm

variable [CharP K 2] (Q : QuadraticForm K V) (r : V)
  (hr : ∀ x, QuadraticMap.polar Q r x = 0) (hQr : Q r = 1)
  (hker : LinearMap.ker Q.polarBilin = radicalLine (K := K) r)
/-- Orthogonal-to-quotient-polar homomorphism, preserving unit/product/inverse. -/
def radicalQuotientHom : orthogonalGroup Q →* polarIsometryGroup (quotientPolar Q r hr) where
  toFun g := ⟨isometryQuotientEquiv Q r hr hQr hker (orthogonalIsometry g),
    isometryQuotientEquiv_polar Q r hr hQr hker (orthogonalIsometry g)⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) z
    rfl
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) z
    rfl

/-- No whole Q-isometry is lost on the radical quotient. -/
theorem radicalQuotientHom_injective : Function.Injective (radicalQuotientHom Q r hr hQr hker) := by
  intro g h heq
  have hlin := congrArg Subtype.val heq
  have hi := isometryQuotientEquiv_injective Q r hr hQr hker hlin
  exact Subtype.ext (congrArg QuadraticMap.IsometryEquiv.toLinearEquiv hi)

/-- Whole old linear action retained on every quotient projection. -/
theorem radicalQuotientHom_mk (g : orthogonalGroup Q) (x : V) :
    (radicalQuotientHom Q r hr hQr hker g).val ((radicalLine (K := K) r).mkQ x) =
      (radicalLine (K := K) r).mkQ (g.val x) := rfl
/-- Retained shifted full symmetry has the same quotient transvection group value. -/
theorem radicalQuotientHom_symmetry_shift (v : V) (a c : K)
    (hc : c ≠ 0) (hshift : Q (v + a • r) = c⁻¹) :
    (radicalQuotientHom Q r hr hQr hker
      ⟨(symmetryIsometry Q (v + a • r) (hshift.symm ▸ inv_ne_zero hc)).toLinearEquiv,
        (symmetryIsometry Q (v + a • r) (hshift.symm ▸ inv_ne_zero hc)).map_app⟩).val =
      quotientTransvectionEquiv Q r v c hr := by
  apply LinearEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) z
  exact radical_shift_symmetry_quotient Q r v x a c hr hshift hc

end LocalDensityMass.Quadratic
