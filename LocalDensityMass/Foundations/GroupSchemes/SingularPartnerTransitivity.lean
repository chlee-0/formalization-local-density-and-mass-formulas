import LocalDensityMass.Foundations.OrthogonalGroups.OrthogonalActions
import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Basic

/-! Fixed-first-direction transport in the SAME full quadratic group.
The Eichler transvection is the existing Apache-2.0 TauCeti construction at the
project's fixed dependency pin. Its parameter is derived from the GIVEN pair
members, without a caller isometry, complement or orbit certificate. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The full quadratic group fixes a GIVEN singular first direction
and transports any two of its normalized singular partners. This holds over
any commutative ring, including characteristic two and degenerate forms. -/
theorem exists_orthogonal_fix_singular_map_partner (Q : QuadraticForm R V)
    (e f f' : V) (he : Q e = 0) (hf : Q f = 0) (hf' : Q f' = 0)
    (hef : Q.polarBilin e f = 1) (hef' : Q.polarBilin e f' = 1) :
    ∃ g : orthogonalGroup Q, g.val e = e ∧ g.val f = f' := by
  change QuadraticMap.polar Q e f = 1 at hef
  change QuadraticMap.polar Q e f' = 1 at hef'
  let s := QuadraticMap.polar Q f f'
  let w := f' - f - s • e
  have hfe : QuadraticMap.polar Q f e = 1 :=
    (QuadraticMap.polar_comm Q f e).trans hef
  have hew : QuadraticMap.polar Q e w = 0 := by
    simp [w, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_self, he, hef, hef']
  have hfw : QuadraticMap.polar Q f w = 0 := by
    simp [w, s, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_self, hf, hfe, smul_eq_mul]
  have hqw : Q w = -s := by
    simp only [w, sub_eq_add_neg, QuadraticMap.map_add Q, Q.map_neg,
      Q.map_smul, he, hf, hf', smul_zero, add_zero, zero_add,
      QuadraticMap.polar_add_left, QuadraticMap.polar_neg_left,
      QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right,
      hfe, QuadraticMap.polar_comm Q f' e, hef',
      QuadraticMap.polar_comm Q f' f, smul_eq_mul]
    dsimp [s]
    ring
  let g : orthogonalGroup Q :=
    ⟨QuadraticMap.transvection Q he hew,
      TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp
        (QuadraticMap.transvection_mem_orthogonalGroup he hew)⟩
  refine ⟨g, QuadraticMap.transvection_apply_self he hew, ?_⟩
  change QuadraticMap.transvection Q he hew f = f'
  rw [QuadraticMap.transvection_apply, hfe, hfw, hqw]
  simp only [one_smul, zero_smul, sub_zero, mul_one]
  dsimp [w]
  module

end LocalDensityMass.Quadratic
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same residual full group fixes the singular first
vector and carries either GIVEN normalized singular partner to the other.
No parity, splitness, ramification or polar nondegeneracy premise is needed. -/
theorem density_residual_orthogonal_fix_singular_map_partner (i : ℕ)
    (e f f' : L.Residual D i)
    (he : letI := L.residualModule D i; L.residualQuadratic D i e = 0)
    (hf : letI := L.residualModule D i; L.residualQuadratic D i f = 0)
    (hf' : letI := L.residualModule D i; L.residualQuadratic D i f' = 0)
    (hef : letI := L.residualModule D i; (L.residualQuadratic D i).polarBilin e f = 1)
    (hef' : letI := L.residualModule D i; (L.residualQuadratic D i).polarBilin e f' = 1) :
    ∃ g : L.residualOrthogonalGroup D i, g.val e = e ∧ g.val f = f' := by
  letI := L.residualModule D i
  exact Quadratic.exists_orthogonal_fix_singular_map_partner
    (L.residualQuadratic D i) e f f' he hf hf' hef hef'

end LocalDensityMass.BasedLattice
