import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticSymmetryCorrections
import LocalDensityMass.Foundations.GroupSchemes.SingularPartnerTransitivity
import LocalDensityMass.Foundations.OrthogonalGroups.EvenPolarNondegeneracyBasic

/-! Characteristic-two singular-vector and ordered-pair transport in
the same full quadratic group, without splitness or orbit certificates.
Common-pairing and quadratic-symmetry constructions are existing suppliers. -/
noncomputable section
open Module
namespace LocalDensityMass.Quadratic
variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]

/-- The full group transports any TWO GIVEN nonzero singular vectors.
The entire Q is preserved, with no finiteness or splitness premise. -/
theorem exists_orthogonal_map_nonzero_singular (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (e e' : V)
    (he0 : e ≠ 0) (he'0 : e' ≠ 0) (he : Q e = 0) (he' : Q e' = 0) :
    ∃ g : orthogonalGroup Q, g.val e = e' := by
  by_cases hpol : QuadraticMap.polar Q e e' = 0
  · obtain ⟨w,hew,he'w⟩ := exists_common_pairing Q.polarBilin hB e e' he0 he'0
    change QuadraticMap.polar Q e w ≠ 0 at hew
    change QuadraticMap.polar Q e' w ≠ 0 at he'w
    let y := (QuadraticMap.polar Q e w)⁻¹ • w
    have hey : QuadraticMap.polar Q e y = 1 := by
      simp [y,QuadraticMap.polar_smul_right,smul_eq_mul,inv_mul_cancel₀ hew]
    have he'y : QuadraticMap.polar Q e' y ≠ 0 := by
      simpa only [y,QuadraticMap.polar_smul_right,smul_eq_mul] using
        mul_ne_zero (inv_ne_zero hew) he'w
    let z := y - (Q y) • e
    have hz : Q z = 0 := by
      rw [show z = y - (Q y) • e from rfl,sub_eq_add_neg,QuadraticMap.map_add Q,
        Q.map_neg,Q.map_smul (Q y) e,he,smul_zero,add_zero,QuadraticMap.polar_neg_right,
        QuadraticMap.polar_smul_right,QuadraticMap.polar_comm Q y e,hey,
        smul_eq_mul,mul_one,add_neg_cancel]
    have hez : QuadraticMap.polar Q e z = 1 := by
      simp only [z,QuadraticMap.polar_sub_right,QuadraticMap.polar_smul_right,
        symmetry_polar_self,smul_zero,sub_zero,hey]
    have he'z : QuadraticMap.polar Q e' z ≠ 0 := by
      simpa only [z,QuadraticMap.polar_sub_right,QuadraticMap.polar_smul_right,
        QuadraticMap.polar_comm Q e' e,hpol,smul_zero,sub_zero] using he'y
    have hez0 : QuadraticMap.polar Q e z ≠ 0 := hez.symm ▸ one_ne_zero
    have hze' : QuadraticMap.polar Q z e' ≠ 0 := by
      rwa [QuadraticMap.polar_comm Q z e']
    have hezQ : Q e = Q z := he.trans hz.symm
    have hze'Q : Q z = Q e' := hz.trans he'.symm
    let a := quadraticSymmetry Q (z-e) ((equal_norm_difference Q e z hezQ).symm ▸ hez0)
    let b := quadraticSymmetry Q (e'-z) ((equal_norm_difference Q z e' hze'Q).symm ▸ hze')
    refine ⟨b*a,?_⟩
    change b.val (a.val e) = e'
    rw [quadraticSymmetry_send Q e z hezQ hez0,
      quadraticSymmetry_send Q z e' hze'Q hze']
  · have hQ : Q e = Q e' := he.trans he'.symm
    exact ⟨quadraticSymmetry Q (e'-e) ((equal_norm_difference Q e e' hQ).symm ▸ hpol),
      quadraticSymmetry_send Q e e' hQ hpol⟩

/-- TWO GIVEN singular normalized ordered pairs are transported by ONE member
of the same full O(Q). No dimension, splitness or orbit data is supplied. -/
theorem exists_orthogonal_map_singularPair (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (e f e' f' : V)
    (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1)
    (he' : Q e' = 0) (hf' : Q f' = 0) (hef' : Q.polarBilin e' f' = 1) :
    ∃ g : orthogonalGroup Q, g.val e = e' ∧ g.val f = f' := by
  have he0 : e ≠ 0 := by rintro rfl; simpa using hef
  have he'0 : e' ≠ 0 := by rintro rfl; simpa using hef'
  obtain ⟨g,hge⟩ := exists_orthogonal_map_nonzero_singular Q hB e e' he0 he'0 he he'
  have hgf : Q (g.val f) = 0 := (g.property f).trans hf
  have hpair : Q.polarBilin e' (g.val f) = 1 := by
    rw [← hge]
    change QuadraticMap.polar Q (g.val e) (g.val f) = 1
    simp only [QuadraticMap.polar,← map_add]
    rw [g.property (e+f),g.property e,g.property f]
    exact hef
  obtain ⟨h,hhe,hhf⟩ := exists_orthogonal_fix_singular_map_partner Q e' (g.val f) f'
    he' hgf hf' hpair hef'
  refine ⟨h*g,?_,?_⟩
  · change h.val (g.val e) = e'
    rw [hge,hhe]
  · exact hhf

end LocalDensityMass.Quadratic
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Same even residual Q/module/full group transports both GIVEN pair
members. Radical zero and parity provide full polar internally; splitness and caller transport/isometry/orbit certificates are unnecessary. -/
theorem density_residualEven_map_singularPair (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (e f e' f' : L.Residual D i)
    (he : letI := L.residualModule D i; L.residualQuadratic D i e = 0)
    (hf : letI := L.residualModule D i; L.residualQuadratic D i f = 0)
    (hef : letI := L.residualModule D i; (L.residualQuadratic D i).polarBilin e f = 1)
    (he' : letI := L.residualModule D i; L.residualQuadratic D i e' = 0)
    (hf' : letI := L.residualModule D i; L.residualQuadratic D i f' = 0)
    (hef' : letI := L.residualModule D i; (L.residualQuadratic D i).polarBilin e' f' = 1) :
    ∃ g : L.residualOrthogonalGroup D i, g.val e = e' ∧ g.val f = f' := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hp : Even (finrank κ (L.Residual D i)) :=
    ⟨L.residualDimension D i / 2, by
      change L.residualDimension D i = _
      omega⟩
  have hk : LinearMap.ker (L.residualQuadratic D i).polarBilin = ⊥ :=
    Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
      (L.residual_quadratic_radical_eq_bot D i) hp
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB : (L.residualQuadratic D i).polarBilin.Nondegenerate :=
    hr.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  exact Quadratic.exists_orthogonal_map_singularPair (L.residualQuadratic D i) hB
    e f e' f' he hf hef he' hf' hef'

end LocalDensityMass.BasedLattice
