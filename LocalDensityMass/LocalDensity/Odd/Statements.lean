import LocalDensityMass.LocalDensity.Odd.GanYuDensityFormula
import LocalDensityMass.LocalDensity.Odd.PadicFiniteExtension
import LocalDensityMass.LocalDensity.Odd.ResidualForm
import LocalDensityMass.MassFormula.FinitePlaceOddFormula

/-! # Gan–Yu's formula -/

-- `Gan–Yu Theorem 7.3 (odd)`
#check @LocalDensity.Odd.exists_hasLocalDensity_eq_ganYu
#print axioms LocalDensity.Odd.exists_hasLocalDensity_eq_ganYu

-- `Gan–Yu Theorem 7.3 (finite extensions of Q_p, p odd)`
#check @LocalDensityMass.PadicFiniteExtension.exists_hasLocalDensity_eq_ganYu
#print axioms LocalDensityMass.PadicFiniteExtension.exists_hasLocalDensity_eq_ganYu

-- `Gan–Yu Theorem 7.3 (residual form)`
#check @LocalDensity.Odd.hasLocalDensity_ganYu_residualForm
#print axioms LocalDensity.Odd.hasLocalDensity_ganYu_residualForm

-- `Gan–Yu Theorem 7.3 (residual form)`
#check @LocalDensityMass.QuadraticLattice.exists_localDensity_eq_ganYuResidualForm
#print axioms LocalDensityMass.QuadraticLattice.exists_localDensity_eq_ganYuResidualForm

-- `Gan–Yu Theorem 7.3 (residual form)`
#check @LocalDensityMass.QuadraticLattice.localDensity_eq_ganYuResidualForm
#print axioms LocalDensityMass.QuadraticLattice.localDensity_eq_ganYuResidualForm
