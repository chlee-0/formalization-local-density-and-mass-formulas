import LocalDensityMass.Geometry.Residual.SymplecticGeneration
import LocalDensityMass.Foundations.OrthogonalGroups.OddTransvectionRange

/-! Finite-dimensional odd orthogonal/polar comparison, from the whole
kernel, shifted generators, and proved symplectic generation. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [CharP K 2] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (Q : QuadraticForm K V) (r : V)
  (hr : ∀ x, QuadraticMap.polar Q r x = 0) (hQr : Q r = 1)
  (hker : LinearMap.ker Q.polarBilin = radicalLine (K := K) r)

/-- Every true quotient polar isometry lifts to a whole Q-isometry. -/
theorem radicalQuotientHom_surjective :
    Function.Surjective (radicalQuotientHom Q r hr hQr hker) := by
  have hN := quotientPolar_nondegenerate Q r hr hker
  have hgen := transvectionSubgroup_eq_top _ (quotientPolar_isAlt Q r hr) hN
  have hrange := transvectionSubgroup_le_radicalQuotient_range Q r hr hQr hker
  intro g
  apply hrange
  rw [hgen]
  trivial

/-- Group equivalence on the same old quotient action. -/
def radicalQuotientMulEquiv : orthogonalGroup Q ≃*
    polarIsometryGroup (quotientPolar Q r hr) :=
  MulEquiv.ofBijective (radicalQuotientHom Q r hr hQr hker)
    ⟨radicalQuotientHom_injective Q r hr hQr hker,
      radicalQuotientHom_surjective Q r hr hQr hker⟩

@[simp] theorem radicalQuotientMulEquiv_apply (g : orthogonalGroup Q) :
    radicalQuotientMulEquiv Q r hr hQr hker g = radicalQuotientHom Q r hr hQr hker g := rfl

end LocalDensityMass.Quadratic
