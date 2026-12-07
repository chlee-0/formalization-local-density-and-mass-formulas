import LocalDensityMass.Foundations.OrthogonalGroups.EvenPolarNondegeneracyBasic
import LocalDensityMass.Foundations.GroupSchemes.OddFixedGroup

/-! The same residual quadratic form has zero geometric quadratic radical. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [Field K] [Algebra κ K] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Zero QUADRATIC radical survives every field extension of the residue
field. The odd polar radical remains a line. It is not set to zero. -/
theorem residualScalarQuadratic_radical_eq_bot (i : ℕ) :
    letI := L.residualModule D i
    Quadratic.radical (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) = ⊥ := by
  classical
  letI := L.residualModule D i
  apply le_antisymm ?_ bot_le
  intro z hz
  change z = 0
  change ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) z = 0 ∧
    ∀ y, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) z y = 0 at hz
  rcases Nat.even_or_odd (L.residualDimension D i) with he | ho
  · exact (L.residualEvenPolar_nondegenerate D (K := K) i he).1 z hz.2
  · let r₀ := L.residualOddRadicalVector D i ho
    obtain ⟨hQr,hker⟩ := L.residualOddRadicalVector_properties D i ho
    have hzker : z ∈ LinearMap.ker
        (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin :=
      LinearMap.mem_ker.mpr (LinearMap.ext hz.2)
    have hbound := ScalarExtension.polar_kernel_le_scalar_span
      (Module.Free.chooseBasis κ K) (L.residualQuadratic D i) (K := K) r₀ (le_of_eq hker)
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hbound hzker)
    have hq0 : algebraMap κ K (L.residualQuadratic D i r₀) ≠ 0 := by
      intro h
      exact hQr ((algebraMap κ K).injective (by simpa only [map_zero] using h))
    have hz0 : a * (a * algebraMap κ K (L.residualQuadratic D i r₀)) = 0 := by
      have h := hz.1
      rw [← ha] at h
      simpa only [QuadraticMap.map_smul, ScalarExtension.quadratic_tmul,
        mul_one, one_mul, smul_eq_mul, mul_assoc] using h
    have ha0 : a = 0 := by
      by_contra h
      exact (mul_ne_zero h (mul_ne_zero h hq0)) hz0
    simpa only [ha0, zero_smul] using ha.symm

end LocalDensityMass.BasedLattice
