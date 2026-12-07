import LocalDensityMass.Invariants.BetaSumNormGroups
import LocalDensityMass.Invariants.GaussBinarySign
import LocalDensityMass.Invariants.GaussNonvanishing
import LocalDensityMass.Manuscript.Section05.ComponentGroupStructure
import LocalDensityMass.Manuscript.Section07.OddResidualQuotients
import LocalDensityMass.Manuscript.Section07.OneHeadPrincipalMinor
import LocalDensityMass.Manuscript.Section07.TwoHeadPrincipalMinor

/-! # Statements of §7 -/

-- `lem:beta-sum-norm-groups`
#check @LocalDensityMass.BasedLattice.BetaSum.betaSumNormGroups_chosen
#print axioms LocalDensityMass.BasedLattice.BetaSum.betaSumNormGroups_chosen

-- `lem:beta-intrinsic-radical`
#check @LocalDensityMass.QuadraticDefect.one_head_principal_minor_defect_iff
#print axioms LocalDensityMass.QuadraticDefect.one_head_principal_minor_defect_iff

-- `lem:beta-intrinsic-radical`
#check @LocalDensityMass.QuadraticDefect.two_head_principal_minor_defect_iff
#print axioms LocalDensityMass.QuadraticDefect.two_head_principal_minor_defect_iff

-- `prop:beta-odd-quotients`
#check @LocalDensityMass.BasedLattice.odd_quotient_principalMinors
#print axioms LocalDensityMass.BasedLattice.odd_quotient_principalMinors

-- `prop:beta-odd-quotients`
#check @LocalDensityMass.FiniteExtension.odd_quotient_principalMinors
#print axioms LocalDensityMass.FiniteExtension.odd_quotient_principalMinors

-- `lem:beta-hyperbolic-extension`
#check @LocalDensityMass.BasedLattice.in_characteristic_two_hyperbolicOddComponentLabel
#print axioms LocalDensityMass.BasedLattice.in_characteristic_two_hyperbolicOddComponentLabel

-- `lem:auxiliary-plane-twist`
#check @LocalDensityMass.BasedLattice.twistIntegralIsometry_exists_charTwo
#print axioms LocalDensityMass.BasedLattice.twistIntegralIsometry_exists_charTwo

-- `lem:beta-rescaling-relations`
#check @LocalDensityMass.BasedLattice.oddUComponentLabel_rescaling
#print axioms LocalDensityMass.BasedLattice.oddUComponentLabel_rescaling

-- `lem:gauss-nonvanishing`
#check @LocalDensityMass.BasedLattice.gauss_sum_ne_zero
#print axioms LocalDensityMass.BasedLattice.gauss_sum_ne_zero

-- `lem:gauss-binary-sign`
#check @LocalDensityMass.BasedLattice.gaussSum_hyperbolicPlane
#print axioms LocalDensityMass.BasedLattice.gaussSum_hyperbolicPlane

-- `lem:gauss-binary-sign`
#check @LocalDensityMass.BasedLattice.gaussSum_twistedPlane
#print axioms LocalDensityMass.BasedLattice.gaussSum_twistedPlane

-- `lem:gauss-binary-sign`
#check @LocalDensityMass.BasedLattice.gaussSum_hyperbolicPlane_of_lt
#print axioms LocalDensityMass.BasedLattice.gaussSum_hyperbolicPlane_of_lt

-- `lem:gauss-binary-sign`
#check @LocalDensityMass.BasedLattice.gaussSum_twistedPlane_of_lt
#print axioms LocalDensityMass.BasedLattice.gaussSum_twistedPlane_of_lt

-- `prop:beta-all-relations`
#check @LocalDensityMass.BasedLattice.relationEvaluation_ker_eq
#print axioms LocalDensityMass.BasedLattice.relationEvaluation_ker_eq

-- `thm:exact-component-order`
#check @LocalDensityMass.BasedLattice.componentBeta_eq_indicator_sum
#print axioms LocalDensityMass.BasedLattice.componentBeta_eq_indicator_sum
