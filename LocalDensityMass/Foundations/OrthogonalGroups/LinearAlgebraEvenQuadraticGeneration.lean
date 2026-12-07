import LocalDensityMass.Foundations.OrthogonalGroups.EvenQuadraticGeneration
import LocalDensityMass.Foundations.OrthogonalGroups.EvenSymmetryCorrections

/-! Even residual geometric groups: nonsingular hyperplane/kernel
and generation in the full forward/inverse matrix group. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [Field K] [Algebra κ K] [IsAlgClosed K]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Public positive-even data constructs norm-one vector, regular hyperplane, whole radical line, codimension one and exact kernel cases. -/
theorem exists_evenResidualStabilizerGeometry (i : ℕ)
    (he : Even (L.residualDimension D i)) (hp : 0 < L.residualDimension D i) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
    ∃ r : K ⊗[κ] L.Residual D i, Quadratic.NonsingularGeometry Q r := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  let b := (L.residualQuadraticBasis D i).baseChange K
  letI := Module.Finite.of_basis b
  have hdim : Module.finrank K (K ⊗[κ] L.Residual D i) = L.residualDimension D i := by
    change Module.finrank K (K ⊗[κ] L.Residual D i) = Module.finrank κ (L.Residual D i)
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  have hN := L.residualEvenPolar_nondegenerate D (K := K) i he
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hdim.symm ▸ hp)
  obtain ⟨r,hr⟩ := Quadratic.exists_normalized_quadratic_vector Q hN x hx
  exact ⟨r,Quadratic.nonsingularGeometry Q r hN hr⟩

/-- Every even full matrix is a word in residual
symmetries. Zero receiving space is retained. No generation certificate. -/
theorem residualEvenSymmetry_generation (i : ℕ) (he : Even (L.residualDimension D i)) :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    QuadraticOrthogonal.symmetryPointSubgroup (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (K := K) = ⊤ := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  let e := QuadraticOrthogonal.pointsOrthogonalEquiv
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) K
  have hgen := Quadratic.quadraticSymmetrySubgroup_eq_top_of_nondegenerate Q
    (L.residualEvenPolar_nondegenerate D (K := K) i he)
  apply top_unique
  intro p _
  have hp : e p ∈ Quadratic.quadraticSymmetrySubgroup Q := by rw [hgen]; trivial
  have hn := QuadraticOrthogonal.symmetrySubgroup_le
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) hp
  change e.symm (e p) ∈ QuadraticOrthogonal.symmetryPointSubgroup
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) (K := K) at hn
  rwa [e.symm_apply_apply] at hn

end LocalDensityMass.BasedLattice
