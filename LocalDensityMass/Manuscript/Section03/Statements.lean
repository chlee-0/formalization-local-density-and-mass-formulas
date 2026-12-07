import LocalDensityMass.Geometry.WallForm.WallMinimumBlock
import LocalDensityMass.Manuscript.Section03.IntegralFactorization
import LocalDensityMass.Manuscript.Section03.WallMinimumAlternatives
import LocalDensityMass.Manuscript.Section03.WallReconstruction

/-! # Statements of §3 -/

-- `lem3c`
#check @LocalDensityMass.BasedLattice.exists_wallMinimumData
#print axioms LocalDensityMass.BasedLattice.exists_wallMinimumData

-- `lem3c`
#check @LocalDensityMass.BasedLattice.wallMinimum_line_norm
#print axioms LocalDensityMass.BasedLattice.wallMinimum_line_norm

-- `lem3c`
#check @LocalDensityMass.BasedLattice.wallMinimum_line_or_binary_block
#print axioms LocalDensityMass.BasedLattice.wallMinimum_line_or_binary_block

-- `lem3b`
#check @LocalDensityMass.BasedLattice.wallReconstruction_integral
#print axioms LocalDensityMass.BasedLattice.wallReconstruction_integral

-- `prop:integral-factorization`
#check @LocalDensityMass.BasedLattice.integralWallFactorization
#print axioms LocalDensityMass.BasedLattice.integralWallFactorization
