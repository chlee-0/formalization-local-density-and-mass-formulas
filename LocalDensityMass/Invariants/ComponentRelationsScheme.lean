import LocalDensityMass.Invariants.ComponentRelations
import LocalDensityMass.Invariants.AuxiliaryPlaneTwistClass
import LocalDensityMass.Geometry.Components.OddComponents.TwistIsometryRestricted

/-! `prop:beta-all-relations`. Discharge the ordered component
input to the restricted-torsor and Gauss independence arguments. -/

namespace LocalDensityMass.Manuscript.Section07

universe u

theorem twistIntegralIsometry_exists_of_restrictedTorsor :
    type_of% @BasedLattice.twistIntegralIsometry_exists_of_restrictedTorsor.{u} :=
  @of_inputs_twistIntegralIsometry_exists_of_restrictedTorsor.{u}
    (@twistInvolution_component_eq_one_of_relation.{u})

theorem topProduct_ne_one_of_smoothness_and_centre :
    type_of% @BasedLattice.topProduct_ne_one_of_smoothness_and_centre.{u} :=
  @scheme_topProduct_ne_one_of_smoothness_and_centre.{u}
    (@twistInvolution_component_eq_one_of_relation.{u})

theorem topLabels_linearIndependent_of_smoothness_and_centre :
    type_of% @BasedLattice.topLabels_linearIndependent_of_smoothness_and_centre.{u} :=
  @scheme_topLabels_linearIndependent_of_smoothness_and_centre.{u}
    (@twistInvolution_component_eq_one_of_relation.{u})

theorem relationEvaluation_ker_eq_of_smoothness_and_centre :
    type_of% @BasedLattice.relationEvaluation_ker_eq_of_smoothness_and_centre.{u} :=
  @scheme_relationEvaluation_ker_eq_of_smoothness_and_centre.{u}
    (@twistInvolution_component_eq_one_of_relation.{u})

end LocalDensityMass.Manuscript.Section07
