import LocalDensityMass.Foundations.Representations.SchemeLinearRepresentation
import LocalDensityMass.Geometry.Kernel.Unipotence.KernelUnipotenceBasic
import LocalDensityMass.Geometry.Residual.ResidualKappaUnitriangular

noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u


namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance residualUnipotenceInvariantSourceGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance residualUnipotenceInvariantSourceAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance residualUnipotenceInvariantSourceFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1




/-- U retains both the universal representation theorem and its
closed unitriangular group embedding. No generic equivalence axiom. -/
theorem residualReducedKernel_smooth_unipotent :
    Smooth (L.residualReducedKernelObject D m hm).hom ∧
      SchemeLinear.IsUnipotent (L.residualReducedKernelObject D m hm) ∧
      Unitriangular.HasClosedGroupEmbedding (L.residualReducedKernelObject D m hm) :=
  ⟨L.residualReducedKernelProjection_smooth D m hm,
    L.residualReducedKernel_unipotent D m hm,L.reducedKernel_unitriangular D m hm⟩
end LocalDensityMass.BasedLattice
