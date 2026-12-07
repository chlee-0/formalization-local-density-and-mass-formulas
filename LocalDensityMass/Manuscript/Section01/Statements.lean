import LocalDensityMass.Manuscript.Section05.ComponentGroupStructure
import LocalDensityMass.Manuscript.Section05.ReducedKernelUnipotence
import LocalDensityMass.Manuscript.Section05.ResidualProductMap
import LocalDensityMass.Manuscript.Section08.ClosedDensityFormula

/-! # Statements of §1 -/

-- `thm:intro-structure`
#check @LocalDensityMass.BasedLattice.residual_product_map_smooth_surjective
#print axioms LocalDensityMass.BasedLattice.residual_product_map_smooth_surjective

-- `thm:intro-structure`
#check @LocalDensityMass.Manuscript.Section05.reduced_kernel_smooth_unipotent
#print axioms LocalDensityMass.Manuscript.Section05.reduced_kernel_smooth_unipotent

-- `thm:intro-structure`
#check @LocalDensityMass.BasedLattice.special_fibre_component_group_structure
#print axioms LocalDensityMass.BasedLattice.special_fibre_component_group_structure

-- `thm:intro-density`
#check @LocalDensityMass.Manuscript.Section08.hasLocalDensity_dyadic_closedFormula
#print axioms LocalDensityMass.Manuscript.Section08.hasLocalDensity_dyadic_closedFormula
