import LocalDensityMass.Geometry.Kernel.Unipotence.ExteriorFiltrationKernel
import LocalDensityMass.Invariants.NormCongruenceIndex
import LocalDensityMass.Invariants.NormIndexGapMinimum
import LocalDensityMass.Lattice.ExteriorFiltrationInjective
import LocalDensityMass.Lattice.NormLatticeAdaptedBasisExists
import LocalDensityMass.LocalDensity.Dyadic.PhysicalIntersection
import LocalDensityMass.Manuscript.Section06.ExteriorCotangentEquivalence
import LocalDensityMass.Manuscript.Section06.ExteriorLatticeBasis
import LocalDensityMass.Manuscript.Section06.IntegralLieLattice
import LocalDensityMass.Manuscript.Section06.NormLinearization
import LocalDensityMass.Manuscript.Section06.PhysicalLatticeLength
import LocalDensityMass.Manuscript.Section06.VolumeComparison
import LocalDensityMass.Manuscript.Section06.VolumeExponent
import LocalDensityMass.Manuscript.Section06.VolumeExponentOverFiniteExtensions

/-! # Statements of §6 -/

-- `lem:norm-linearization`
#check @LocalDensityMass.BasedLattice.localizedSmooth_pairingRange_iff
#print axioms LocalDensityMass.BasedLattice.localizedSmooth_pairingRange_iff

-- `lem:norm-linearization`
#check @LocalDensityMass.BasedLattice.localizedSmooth_normRange_iff
#print axioms LocalDensityMass.BasedLattice.localizedSmooth_normRange_iff

-- `lem:norm-linearization`
#check @LocalDensityMass.BasedLattice.exists_ordered_normLattice_basis_cases
#print axioms LocalDensityMass.BasedLattice.exists_ordered_normLattice_basis_cases

-- `prop:integral-lie-lattice`
#check @LocalDensityMass.BasedLattice.physicalLieImage_eq_integralExteriorLieImage
#print axioms LocalDensityMass.BasedLattice.physicalLieImage_eq_integralExteriorLieImage

-- `prop:integral-lie-lattice`
#check @LocalDensityMass.BasedLattice.integralExteriorCotangentEquiv
#print axioms LocalDensityMass.BasedLattice.integralExteriorCotangentEquiv

-- `prop:integral-lie-lattice`
#check @LocalDensityMass.BasedLattice.integralExteriorCotangentEquiv_matrix
#print axioms LocalDensityMass.BasedLattice.integralExteriorCotangentEquiv_matrix

-- `prop:integral-lie-lattice`
#check @LocalDensityMass.BasedLattice.integralExteriorLattice_finite_free
#print axioms LocalDensityMass.BasedLattice.integralExteriorLattice_finite_free

-- `prop:integral-lie-lattice`
#check @LocalDensityMass.BasedLattice.integralExteriorLattice_full
#print axioms LocalDensityMass.BasedLattice.integralExteriorLattice_full

-- `cor:N-volume-comparison`
#check @LocalDensityMass.BasedLattice.physicalIndex_n_value
#print axioms LocalDensityMass.BasedLattice.physicalIndex_n_value

-- `cor:N-volume-comparison`
#check @LocalDensityMass.BasedLattice.physicalIndex_card_ratio
#print axioms LocalDensityMass.BasedLattice.physicalIndex_card_ratio

-- `cor:N-volume-comparison`
#check @LocalDensityMass.BasedLattice.physicalLatticeExponent_value
#print axioms LocalDensityMass.BasedLattice.physicalLatticeExponent_value

-- `cor:N-volume-comparison`
#check @LocalDensityMass.BasedLattice.physicalQuotient_exact
#print axioms LocalDensityMass.BasedLattice.physicalQuotient_exact

-- `lem:N-exterior-filtration`
#check @LocalDensityMass.BasedLattice.exteriorFiltration_eq_of_modularScaleBound_le
#print axioms LocalDensityMass.BasedLattice.exteriorFiltration_eq_of_modularScaleBound_le

-- `lem:N-exterior-filtration`
#check @LocalDensityMass.BasedLattice.exteriorStepEquiv
#print axioms LocalDensityMass.BasedLattice.exteriorStepEquiv

-- `lem:N-exterior-filtration`
#check @LocalDensityMass.BasedLattice.exteriorStepEquiv_apply
#print axioms LocalDensityMass.BasedLattice.exteriorStepEquiv_apply

-- `lem:N-variation`
#check @LocalDensityMass.BasedLattice.normCongruenceIndex_toNat_variation
#print axioms LocalDensityMass.BasedLattice.normCongruenceIndex_toNat_variation

-- `lem:N-gap`
#check @LocalDensityMass.BasedLattice.norm_index_eq_weighted_gap_minimum
#print axioms LocalDensityMass.BasedLattice.norm_index_eq_weighted_gap_minimum

-- `thm:volume-exponent`
#check @LocalDensityMass.BasedLattice.physicalLatticeExponent_weighted_gap_minimum
#print axioms LocalDensityMass.BasedLattice.physicalLatticeExponent_weighted_gap_minimum

-- `thm:volume-exponent`
#check @LocalDensityMass.FiniteExtension.physicalN_weighted_gap_minimum
#print axioms LocalDensityMass.FiniteExtension.physicalN_weighted_gap_minimum
