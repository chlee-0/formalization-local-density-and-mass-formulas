import LocalDensityMass.Geometry.Components.ComponentSchemes.FiniteFunctionComponentGroupCore

noncomputable section
namespace LocalDensityMass.ComponentSplitField
universe u
variable {K C C' : Type u} [Field K]
  [TopologicalSpace C] [DiscreteTopology C]
  [TopologicalSpace C'] [DiscreteTopology C'] (e : C' ≃ C)

/-- Reindexing preserves every function value and all scalar-algebra laws. -/
def reindex : (C → K) ≃ₐ[K] (C' → K) where
  toFun f c := f (e c)
  invFun f c := f (e.symm c)
  left_inv f := by ext c; exact congrArg f (e.apply_symm_apply c)
  right_inv f := by ext c; exact congrArg f (e.symm_apply_apply c)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

end LocalDensityMass.ComponentSplitField
