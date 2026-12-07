import LocalDensityMass.Foundations.Representations.FaithfulCoordinateRationalRepresentation
import LocalDensityMass.Geometry.Kernel.Unipotence.KernelUnipotenceBasic

/-! Residue field coaction flag/basis gives a CLOSED group
embedding of same U into the represented unitriangular group. -/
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
local instance kappaUnitriangularSourceGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance kappaUnitriangularSourceAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance kappaUnitriangularSourceFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance kappaUnitriangularCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm))) :=
  AffineCoordinateModel.coordinateGroup κ _
local instance kappaUnitriangularCoordinateFinite : Algebra.FiniteType κ
    (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) :=
  AffineCoordinateModel.coordinateFinite κ _
/-- Same residue field carrier has its adapted ordered basis with all
whole-coaction prefix equations. No basis/flag certificate is an input. -/
theorem reducedKernelCoordinateCoaction_adapted_basis :
    ∃ N : ℕ, ∃ b : Basis (Fin N) κ (L.reducedKernelCoordinateSpace D m hm),
      ∀ j : Fin N, TensorProduct.map
        (Submodule.span κ {x | ∃ i : Fin N, i.val < j.val ∧ b i = x}).mkQ LinearMap.id
        (CoactionInvariants.defect (L.reducedKernelCoordinateCoaction D m hm) (b j)) = 0 := by
  exact SchemeLinear.unipotent_coordinate_adapted_basis κ
    (L.residualReducedKernelObject D m hm)
    (L.residualReducedKernel_unipotent D m hm)
end LocalDensityMass.BasedLattice
