import LocalDensityMass.Geometry.Smoothening.SmoothIntegralPointDivisibility
import LocalDensityMass.Geometry.Smoothening.SmootheningGroup

/-! Terminal source coefficient and unsaturated matrix-image detection.
The residue finiteness and terminal Smooth are derived from L and D.
Selecting full-rank bases of B_j/Z_j and deriving their point image conditions
are still required before claiming universal canonical lattice preservation. -/
noncomputable section
open scoped TensorProduct Matrix
namespace LocalDensityMass.BasedLattice
open IsLocalRing
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Every uniformizer power in the same terminal coordinate algebra is detected
by its local finite étale integral points. All instances are constructed. -/
theorem geometricDilatationStage_pow_dvd_iff_integralPoints (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (a : ℕ)
    (f : (L.geometricDilatationStage D m).carrier) :
    (algebraMap A (L.geometricDilatationStage D m).carrier D.uniformizer) ^ a ∣ f ↔
      ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
        [Algebra.Etale A O] [IsLocalRing O]
        (g : (L.geometricDilatationStage D m).carrier →ₐ[A] O),
          (algebraMap A O D.uniformizer) ^ a ∣ g f := by
  letI := D.residueField_finite
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  exact SmoothIntegralPointDivisibility.pow_dvd_iff_points
    D.uniformizer D.uniformizer_irreducible a f

/-- Exact unsaturated full-rank matrix images over the same terminal
source are detected by its full integral evaluations. This ordinary matrix
criterion is not yet a choice of canonical B_j/Z_j bases or their preservation. -/
theorem geometricDilatationStage_matrix_range_iff_integralPoints (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (W : Matrix (Fin n) (Fin n) A) (hW : W.det ≠ 0)
    (v : Fin n → (L.geometricDilatationStage D m).carrier) :
    (∃ w : Fin n → (L.geometricDilatationStage D m).carrier,
      (W.map (algebraMap A (L.geometricDilatationStage D m).carrier)) *ᵥ w = v) ↔
      ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
        [Algebra.Etale A O] [IsLocalRing O]
        (g : (L.geometricDilatationStage D m).carrier →ₐ[A] O),
          ∃ w : Fin n → O, (W.map (algebraMap A O)) *ᵥ w = fun k => g (v k) := by
  letI := D.residueField_finite
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  exact SmoothIntegralPointDivisibility.matrix_range_iff_points W hW v

end LocalDensityMass.BasedLattice
