import LocalDensityMass.MassFormula.CompletedMassFormula
import LocalDensityMass.MassFormula.GanYuMassFormula
import LocalDensityMass.MassFormula.LocalDensityBridge

/-! # Gan–Yu's formula -/

-- `Gan–Yu Theorem 10.20 (basis-free mass)`
#check @LocalDensityMass.MassFormula.mass_eq_ganYu_localDensityProduct
#print axioms LocalDensityMass.MassFormula.mass_eq_ganYu_localDensityProduct

-- `Gan–Yu Theorem 10.20 (basis-free mass)`
#check @LocalDensityMass.QuadraticLattice.mass_eq_localDensity
#print axioms LocalDensityMass.QuadraticLattice.mass_eq_localDensity

-- `Gan–Yu Theorem 10.20 (basis-free mass)`
#check @LocalDensityMass.QuadraticLattice.mass_eq_completedEulerFactors
#print axioms LocalDensityMass.QuadraticLattice.mass_eq_completedEulerFactors
