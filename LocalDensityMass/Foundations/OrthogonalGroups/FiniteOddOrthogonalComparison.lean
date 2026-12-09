import LocalDensityMass.Geometry.Residual.SymplecticGeneration
import LocalDensityMass.Foundations.OrthogonalGroups.OddTransvectionRange
import LocalDensityMass.LocalDensity.Dyadic.DensityResidualGroupPoints
import LocalDensityMass.Geometry.Kernel.SchemeKernel.PolarKernelScalarExtensionBasic

/-! Finite-field odd full orthogonal groups act as the full polar-isometry group
of their radical quotient. The finite Frobenius square root replaces the
algebraically closed hypothesis of the existing geometric comparison. -/
noncomputable section
open Module
namespace LocalDensityMass.Quadratic
variable {k V : Type*} [Field k] [Finite k] [CharP k 2]
  [AddCommGroup V] [Module k V] (Q : QuadraticForm k V)

private theorem finite_shift (r v : V) (c : k)
    (hr : ∀ x, QuadraticMap.polar Q r x = 0) (hQr : Q r = 1) :
    ∃ a : k, Q (v + a • r) = c⁻¹ := by
  obtain ⟨a,ha⟩ := isSquare_of_charTwo' (c⁻¹ - Q v)
  have ha2 : a^2 = c⁻¹ - Q v := by simpa only [pow_two] using ha.symm
  exact ⟨a, by rw [radical_shift_quadratic Q r v a hr hQr, ha2, add_sub_cancel]⟩

private theorem finite_transvection_mem_range (r : V)
    (hr : ∀ x, QuadraticMap.polar Q r x = 0) (hQr : Q r = 1)
    (hker : LinearMap.ker Q.polarBilin = radicalLine (K := k) r)
    (z : V ⧸ radicalLine (K := k) r) (c : k) :
    polarTransvection (quotientPolar Q r hr) (quotientPolar_isAlt Q r hr) z c ∈
      (radicalQuotientHom Q r hr hQr hker).range := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := k) r) z
  by_cases hc : c = 0
  · subst c
    have ht : polarTransvection (quotientPolar Q r hr) (quotientPolar_isAlt Q r hr)
        ((radicalLine (K := k) r).mkQ v) 0 = 1 := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      simp
    change polarTransvection (quotientPolar Q r hr) (quotientPolar_isAlt Q r hr)
      ((radicalLine (K := k) r).mkQ v) 0 ∈ _
    rw [ht]
    exact (radicalQuotientHom Q r hr hQr hker).range.one_mem
  · obtain ⟨a,ha⟩ := finite_shift Q r v c hr hQr
    refine ⟨⟨(symmetryIsometry Q (v+a•r) (ha.symm ▸ inv_ne_zero hc)).toLinearEquiv,
      (symmetryIsometry Q (v+a•r) (ha.symm ▸ inv_ne_zero hc)).map_app⟩, ?_⟩
    apply Subtype.ext
    exact (radicalQuotientHom_symmetry_shift Q r hr hQr hker v a c hc ha).trans
      (polarTransvection_quotient Q r hr v c).symm

private theorem finite_radicalQuotient_surjective [FiniteDimensional k V] (r : V)
    (hr : ∀ x, QuadraticMap.polar Q r x = 0) (hQr : Q r = 1)
    (hker : LinearMap.ker Q.polarBilin = radicalLine (K := k) r) :
    Function.Surjective (radicalQuotientHom Q r hr hQr hker) := by
  have hN := quotientPolar_nondegenerate Q r hr hker
  have hgen := transvectionSubgroup_eq_top _ (quotientPolar_isAlt Q r hr) hN
  have hrange : transvectionSubgroup (quotientPolar Q r hr) (quotientPolar_isAlt Q r hr) ≤
      (radicalQuotientHom Q r hr hQr hker).range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨z,c⟩,rfl⟩
    exact finite_transvection_mem_range Q r hr hQr hker z c
  intro g
  apply hrange
  rw [hgen]
  trivial

/-- Finite-field odd full-O comparison with its normalized radical
and quotient, including the dimension-one case with zero quotient. -/
theorem finite_odd_orthogonal_polarQuotient_equiv [FiniteDimensional k V]
    (hQ : radical Q = ⊥) (ho : Odd (finrank k V)) :
    ∃ (r : V) (hQr : Q r = 1) (hr : ∀ x, QuadraticMap.polar Q r x = 0),
      (quotientPolar Q r hr).Nondegenerate ∧
      finrank k (V ⧸ radicalLine (K := k) r) + 1 = finrank k V ∧
      ∃ E : orthogonalGroup Q ≃* polarIsometryGroup (quotientPolar Q r hr),
        ∀ (g : orthogonalGroup Q) (x : V),
          (E g).val ((radicalLine (K := k) r).mkQ x) =
            (radicalLine (K := k) r).mkQ (g.val x) ∧
          (E g).val.symm ((radicalLine (K := k) r).mkQ x) =
            (radicalLine (K := k) r).mkQ (g.val.symm x) := by
  obtain ⟨v,hQv,hv⟩ := (odd_finrank_iff_polar_witness Q hQ).mp ho
  obtain ⟨a,ha⟩ := isSquare_of_charTwo' (Q v)⁻¹
  have ha2 : a^2 = (Q v)⁻¹ := by simpa only [pow_two] using ha.symm
  let r : V := a • v
  have hQr : Q r = 1 := by
    dsimp [r]
    rw [Q.map_smul]
    change (a*a)*Q v = 1
    rw [← pow_two, ha2, inv_mul_cancel₀ hQv]
  have hr : ∀ x, QuadraticMap.polar Q r x = 0 := by
    intro x
    dsimp [r]
    rw [QuadraticMap.polar_smul_left, hv x, smul_zero]
  have hker : LinearMap.ker Q.polarBilin = radicalLine (K := k) r :=
    polar_kernel_eq_span Q hQ r (by rw [hQr]; exact one_ne_zero) hr
  have hr0 : r ≠ 0 := by rintro h; exact (zero_ne_one : (0 : k) ≠ 1) (by simpa [h] using hQr)
  have hdim := (radicalLine (K := k) r).finrank_quotient_add_finrank
  have hline : finrank k (radicalLine (K := k) r) = 1 := finrank_span_singleton hr0
  rw [hline] at hdim
  let E : orthogonalGroup Q ≃* polarIsometryGroup (quotientPolar Q r hr) :=
    MulEquiv.ofBijective (radicalQuotientHom Q r hr hQr hker)
      ⟨radicalQuotientHom_injective Q r hr hQr hker,
        finite_radicalQuotient_surjective Q r hr hQr hker⟩
  refine ⟨r,hQr,hr,quotientPolar_nondegenerate Q r hr hker,hdim,E,?_⟩
  intro g x
  exact ⟨rfl,rfl⟩
end LocalDensityMass.Quadratic

open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Same odd residual group and H_i(kappa) count are compared
to the nondegenerate polar quotient. No vector or count certificate. -/
theorem density_residualOdd_finitePolarComparison (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    ∃ (r : L.Residual D i) (hQr : L.residualQuadratic D i r = 1)
      (hr : ∀ x, QuadraticMap.polar (L.residualQuadratic D i) r x = 0),
      (Quadratic.quotientPolar (L.residualQuadratic D i) r hr).Nondegenerate ∧
      finrank κ (L.Residual D i ⧸ Quadratic.radicalLine (K := κ) r) + 1 =
        L.residualDimension D i ∧
      ∃ E : L.residualOrthogonalGroup D i ≃*
        Quadratic.polarIsometryGroup (Quadratic.quotientPolar (L.residualQuadratic D i) r hr),
        Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
          Over.mk (L.residualReducedQuadraticProjection D i)) =
          Nat.card (Quadratic.polarIsometryGroup
            (Quadratic.quotientPolar (L.residualQuadratic D i) r hr)) ∧
        ∀ (g : L.residualOrthogonalGroup D i) (x : L.Residual D i),
          (E g).val ((Quadratic.radicalLine (K := κ) r).mkQ x) =
            (Quadratic.radicalLine (K := κ) r).mkQ (g.val x) ∧
          (E g).val.symm ((Quadratic.radicalLine (K := κ) r).mkQ x) =
            (Quadratic.radicalLine (K := κ) r).mkQ (g.val.symm x) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  obtain ⟨r,hQr,hr,hN,hdim,E,hE⟩ := Quadratic.finite_odd_orthogonal_polarQuotient_equiv
    (L.residualQuadratic D i) (L.residual_quadratic_radical_eq_bot D i) ho
  refine ⟨r,hQr,hr,hN,hdim,E,?_,hE⟩
  rw [L.density_residualOrthogonalPoints_card D i]
  exact Nat.card_congr E.toEquiv
end LocalDensityMass.BasedLattice
