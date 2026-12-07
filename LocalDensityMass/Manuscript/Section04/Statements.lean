import LocalDensityMass.Foundations.GroupSchemes.ConnectedFamilies
import LocalDensityMass.Foundations.Representations.ScalarGroupAction
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroup
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionComponents
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpen
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpenBaseChange
import LocalDensityMass.Geometry.WallForm.WallBinaryFamily
import LocalDensityMass.Manuscript.Section04.BinaryFamilySmoothness
import LocalDensityMass.Manuscript.Section04.ConstantComponentScheme
import LocalDensityMass.Manuscript.Section04.ReflectionCentrality
import LocalDensityMass.Manuscript.Section04.ReflectionFamilySmoothness
import LocalDensityMass.Manuscript.Section04.ReflectionGeneration

/-! # Statements of §4 -/

-- `lem3d`
#check @LocalDensityMass.WallBinaryFamily.projection_smooth
#print axioms LocalDensityMass.WallBinaryFamily.projection_smooth

-- `lem3d`
#check @LocalDensityMass.BasedLattice.WallMinimumData.binaryResidueIso
#print axioms LocalDensityMass.BasedLattice.WallMinimumData.binaryResidueIso

-- `lem3d`
#check @LocalDensityMass.BasedLattice.WallMinimumData.binaryFamilyAlgebraMap
#print axioms LocalDensityMass.BasedLattice.WallMinimumData.binaryFamilyAlgebraMap

-- `lem3d`
#check @LocalDensityMass.BasedLattice.WallMinimumData.binary_identity_component
#print axioms LocalDensityMass.BasedLattice.WallMinimumData.binary_identity_component

-- `lem3d`
#check @LocalDensityMass.BasedLattice.WallMinimumData.binaryFamilyAlgebraMap_zero
#print axioms LocalDensityMass.BasedLattice.WallMinimumData.binaryFamilyAlgebraMap_zero

-- `lem3d`
#check @LocalDensityMass.BasedLattice.WallMinimumData.binaryFamilyAlgebraMap_one
#print axioms LocalDensityMass.BasedLattice.WallMinimumData.binaryFamilyAlgebraMap_one

-- `lem3d`
#check @LocalDensityMass.BasedLattice.WallMinimumData.binaryGeometricFiber_integral
#print axioms LocalDensityMass.BasedLattice.WallMinimumData.binaryGeometricFiber_integral

-- `lem3d`
#check @LocalDensityMass.BasedLattice.uniformizerWallMinimumPoint_binary_identity_component
#print axioms LocalDensityMass.BasedLattice.uniformizerWallMinimumPoint_binary_identity_component

-- `prop3a`
#check @LocalDensityMass.BasedLattice.component_product
#print axioms LocalDensityMass.BasedLattice.component_product

-- `prop3a`
#check @LocalDensityMass.BasedLattice.reflectionGeneratedSubgroup_eq_top
#print axioms LocalDensityMass.BasedLattice.reflectionGeneratedSubgroup_eq_top

-- `prop3a`
#check @LocalDensityMass.BasedLattice.integralComponent_surjective
#print axioms LocalDensityMass.BasedLattice.integralComponent_surjective

-- `prop3a`
#check @LocalDensityMass.BasedLattice.galoisComponent_fixed
#print axioms LocalDensityMass.BasedLattice.galoisComponent_fixed

-- `prop4a`
#check @LocalDensityMass.BasedLattice.reflectionOpenProjection_smooth
#print axioms LocalDensityMass.BasedLattice.reflectionOpenProjection_smooth

-- `prop4a`
#check @LocalDensityMass.BasedLattice.reflectionOpenProjection_geometricallyIntegral
#print axioms LocalDensityMass.BasedLattice.reflectionOpenProjection_geometricallyIntegral

-- `prop4a`
#check @LocalDensityMass.BasedLattice.reflectionOpen_A_point
#print axioms LocalDensityMass.BasedLattice.reflectionOpen_A_point

-- `prop4a`
#check @LocalDensityMass.BasedLattice.reflectionFamilyAlgebraMap
#print axioms LocalDensityMass.BasedLattice.reflectionFamilyAlgebraMap

-- `prop4a`
#check @LocalDensityMass.BasedLattice.reflectionFamilyAlgebraMap_evaluation
#print axioms LocalDensityMass.BasedLattice.reflectionFamilyAlgebraMap_evaluation

-- `prop4a`
#check @LocalDensityMass.BasedLattice.reflectionFamily_component_constant
#print axioms LocalDensityMass.BasedLattice.reflectionFamily_component_constant

-- `prop4a`
#check @LocalDensityMass.BasedLattice.reflectionComponentElement_commute
#print axioms LocalDensityMass.BasedLattice.reflectionComponentElement_commute

-- `prop4a`
#check @LocalDensityMass.BasedLattice.reflectionComponentElement_mul_self
#print axioms LocalDensityMass.BasedLattice.reflectionComponentElement_mul_self

-- `prop4a`
#check @LocalDensityMass.BasedLattice.frobeniusComponentMulEquiv_reflection
#print axioms LocalDensityMass.BasedLattice.frobeniusComponentMulEquiv_reflection

-- `thm4a`
#check @LocalDensityMass.BasedLattice.reflectionGeneratedSubgroup_eq_top
#print axioms LocalDensityMass.BasedLattice.reflectionGeneratedSubgroup_eq_top

-- `thm4a`
#check @LocalDensityMass.BasedLattice.component_mul_comm
#print axioms LocalDensityMass.BasedLattice.component_mul_comm

-- `thm4a`
#check @LocalDensityMass.BasedLattice.component_mul_self
#print axioms LocalDensityMass.BasedLattice.component_mul_self

-- `thm4a`
#check @LocalDensityMass.BasedLattice.constantComponentSchemeIso
#print axioms LocalDensityMass.BasedLattice.constantComponentSchemeIso

-- `thm4a`
#check @LocalDensityMass.BasedLattice.galoisComponent_fixed
#print axioms LocalDensityMass.BasedLattice.galoisComponent_fixed

-- `thm4a`
#check @LocalDensityMass.BasedLattice.constantComponentSchemeIso_isMonHom
#print axioms LocalDensityMass.BasedLattice.constantComponentSchemeIso_isMonHom

-- `thm4a`
#check @LocalDensityMass.BasedLattice.constantComponentSchemeIso_inv_isMonHom
#print axioms LocalDensityMass.BasedLattice.constantComponentSchemeIso_inv_isMonHom
