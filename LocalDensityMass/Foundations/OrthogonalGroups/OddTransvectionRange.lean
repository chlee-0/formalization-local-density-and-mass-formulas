import LocalDensityMass.Geometry.Residual.SymplecticTransvections

/-! Exact identification with retained odd quotient transvections and whole
word containment in the orthogonal-to-polar homomorphism range. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V) (r : V) (hr : ∀ x, QuadraticMap.polar Q r x = 0)

/-- Both inverse arrays agree with the prior quotient transvection. -/
theorem polarTransvection_quotient (v : V) (c : K) :
    (polarTransvection (quotientPolar Q r hr) (quotientPolar_isAlt Q r hr)
      ((radicalLine (K := K) r).mkQ v) c).val = quotientTransvectionEquiv Q r v c hr := by
  apply LinearEquiv.ext
  intro z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) z
  change (polarTransvection (quotientPolar Q r hr) (quotientPolar_isAlt Q r hr)
    ((radicalLine (K := K) r).mkQ v) c).val ((radicalLine (K := K) r).mkQ x) =
    quotientTransvectionEquiv Q r v c hr ((radicalLine (K := K) r).mkQ x)
  rw [polarTransvection_apply, quotientPolar_mk]
  exact (quotientTransvectionLinear_mk Q r v x c hr).symm

/-- Every quotient generator is the image of a whole Q-isometry;
zero parameters use the true identity, not a division by zero. -/
theorem polarTransvection_mem_radicalQuotient_range [IsAlgClosed K]
    (hQr : Q r = 1) (hker : LinearMap.ker Q.polarBilin = radicalLine (K := K) r)
    (z : V ⧸ radicalLine (K := K) r) (c : K) :
    polarTransvection (quotientPolar Q r hr) (quotientPolar_isAlt Q r hr) z c ∈
      (radicalQuotientHom Q r hr hQr hker).range := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (radicalLine (K := K) r) z
  by_cases hc : c = 0
  · subst c
    have ht : polarTransvection (quotientPolar Q r hr) (quotientPolar_isAlt Q r hr)
        ((radicalLine (K := K) r).mkQ v) 0 = 1 := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      simp
    change polarTransvection (quotientPolar Q r hr) (quotientPolar_isAlt Q r hr)
      ((radicalLine (K := K) r).mkQ v) 0 ∈ _
    rw [ht]
    exact (radicalQuotientHom Q r hr hQr hker).range.one_mem
  · obtain ⟨a,ha,_⟩ := exists_radical_shift Q r v c hr hQr hc
    refine ⟨⟨(symmetryIsometry Q (v+a•r) (ha.symm ▸ inv_ne_zero hc)).toLinearEquiv,
      (symmetryIsometry Q (v+a•r) (ha.symm ▸ inv_ne_zero hc)).map_app⟩, ?_⟩
    apply Subtype.ext
    exact (radicalQuotientHom_symmetry_shift Q r hr hQr hker v a c hc ha).trans
      (polarTransvection_quotient Q r hr v c).symm

/-- ALL transvection words, not just single generators, lie in the true range. -/
theorem transvectionSubgroup_le_radicalQuotient_range [IsAlgClosed K]
    (hQr : Q r = 1) (hker : LinearMap.ker Q.polarBilin = radicalLine (K := K) r) :
    transvectionSubgroup (quotientPolar Q r hr) (quotientPolar_isAlt Q r hr) ≤
      (radicalQuotientHom Q r hr hQr hker).range := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨z,c⟩,rfl⟩
  exact polarTransvection_mem_radicalQuotient_range Q r hr hQr hker z c

end LocalDensityMass.Quadratic
