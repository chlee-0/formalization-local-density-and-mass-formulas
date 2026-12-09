import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisMorphismCore
import LocalDensityMass.Geometry.Residual.ResidualProductGeometry

/-! Same residual target component group and projection.
These declarations do not require source-kernel component comparisons. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance sequenceHGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance sequenceHAffine : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
local instance sequenceHFT : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2

/-- Residue field invariant component algebra of same full residual H. -/
abbrev residualComponentAlgebra := ComponentGalois.invariantAlgebra (K := AlgebraicClosure κ) (L.residualProductTarget D)
abbrev residualComponentObject := ComponentGalois.invariantScheme (K := AlgebraicClosure κ) (L.residualProductTarget D)
def residualComponentGroup : GrpObj (L.residualComponentObject D) := ComponentGalois.targetGroup _
local instance sequenceHTargetGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D

theorem residualComponentAlgebra_finiteEtale :
    Module.Finite κ (L.residualComponentAlgebra D) ∧ Algebra.Etale κ (L.residualComponentAlgebra D) :=
  ComponentGalois.invariantAlgebra_finiteEtale _
theorem residualComponentObject_geometry :
    IsFinite (L.residualComponentObject D).hom ∧ Smooth (L.residualComponentObject D).hom :=
  ⟨ComponentGalois.invariantScheme_finite _,ComponentGalois.invariantScheme_smooth _⟩

/-- H projection, not a supplied component model. -/
def residualComponentProjection : L.residualProductTarget D ⟶ L.residualComponentObject D :=
  ComponentGalois.componentProjection _
theorem residualComponentProjection_isMonHom : IsMonHom (L.residualComponentProjection D) :=
  ComponentGalois.componentProjection_isMonHom _
theorem residualComponentProjection_surjective : Surjective (L.residualComponentProjection D).left :=
  ComponentGalois.componentProjection_surjective _

/-- Entire true geometric projection fibres are the H components. -/
theorem residualComponentProjection_geometric_fibres
    (x y : (ComponentGalois.fibre (K := AlgebraicClosure κ) (L.residualProductTarget D)).left) :
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
      (L.residualComponentProjection D)).left x =
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
        (L.residualComponentProjection D)).left y ↔ ConnectedComponents.mk x = ConnectedComponents.mk y :=
  ComponentGalois.componentProjection_geometric_fibres _ x y

end LocalDensityMass.BasedLattice
