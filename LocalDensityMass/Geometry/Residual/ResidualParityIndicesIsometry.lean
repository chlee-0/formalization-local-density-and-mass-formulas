import LocalDensityMass.Foundations.OrthogonalGroups.IntegralIsometry

/-! Integral Q-isometry invariance of the odd and positive even residual
index sets and the count of the positive even indices. Zero residuals are
excluded. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n m : ℕ}
variable (D : DyadicBase A κ) {L : BasedLattice A F n} {M : BasedLattice A F m}

/-- The positive-even residual indices agree under isometry. -/
theorem evenResidualIndices_of_integralIsometry
    (f : L.IntegralIsometry M) :
    L.evenResidualIndices D = M.evenResidualIndices D := by
  ext i
  simp only [L.mem_evenResidualIndices D i, M.mem_evenResidualIndices D i,
    f.residualDimension D i]

/-- The positive-odd residual indices agree under isometry. -/
theorem oddResidualIndices_of_integralIsometry
    (f : L.IntegralIsometry M) :
    L.oddResidualIndices D = M.oddResidualIndices D := by
  ext i
  simp only [L.mem_oddResidualIndices D i, M.mem_oddResidualIndices D i,
    f.residualDimension D i]

/-- The source c counts the same positive-even indices under isometry. -/
theorem evenResidualCount_of_integralIsometry
    (f : L.IntegralIsometry M) :
    L.evenResidualCount D = M.evenResidualCount D := by
  exact congrArg Finset.card (evenResidualIndices_of_integralIsometry D f)

end LocalDensityMass.BasedLattice
