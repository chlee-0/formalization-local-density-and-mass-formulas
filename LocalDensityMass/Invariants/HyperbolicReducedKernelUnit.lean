import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticMapBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticPointsBasic

/-! The identity criterion on the full quadratic residue points. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (i : ℕ)

local notation "XBase" => Over (NaiveOrthogonal.Base (A := κ))
local notation "QTarget" => Over.mk (L.residualQuadraticProjection D i)
local instance kernelUnitResidualModule : Module κ (L.Residual D i) :=
  L.residualModule D i
local instance kernelUnitQuadraticGroup : GrpObj QTarget := L.residualQuadraticGroup D i

/-- The linear action represented by a point of the full quadratic target. -/
def residueQuadraticSchemeAction (X : XBase) (q : X ⟶ QTarget) :=
  let E := (L.residualQuadraticSchemePointsMulEquiv D i X).trans
    (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (NaiveOrthogonal.globalRing X))
  (E q).val

set_option maxRecDepth 1024 in
/-- The whole linear action detects the unit on every quadratic scheme test. -/
theorem residueQuadraticSchemeAction_eq_refl_iff (X : XBase) (q : X ⟶ QTarget) :
    let T := NaiveOrthogonal.globalRing X
    residueQuadraticSchemeAction D L i X q = LinearEquiv.refl T (T ⊗[κ] L.Residual D i) ↔
      q = 1 := by
  let T := NaiveOrthogonal.globalRing X
  let E := (L.residualQuadraticSchemePointsMulEquiv D i X).trans
    (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) T)
  have hOne : (E 1).val = LinearEquiv.refl T (T ⊗[κ] L.Residual D i) :=
    congrArg Subtype.val E.map_one
  change (E q).val = LinearEquiv.refl T (T ⊗[κ] L.Residual D i) ↔ q = 1
  constructor
  · intro h
    exact E.injective (Subtype.ext (h.trans hOne.symm))
  · intro h
    exact (congrArg (fun z => (E z).val) h).trans hOne

variable [IsAdicComplete (maximalIdeal A) A]

attribute [local instance] originalResidualTower

set_option maxHeartbeats 500000 in
/-- Specialization to the residue arrow at a terminal stage. -/
theorem residueQuadraticSourceAction_eq_refl_iff (j : ℕ)
    (hj : L.geometricDilatationStage_identityDefect D 0 ≤ j)
    (X : XBase) (p : X ⟶ Over.mk (L.componentResidueProjection D j)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    let T := NaiveOrthogonal.globalRing X
    let f : Over.mk (L.componentResidueProjection D j) ⟶ QTarget :=
      L.residueQuadraticMap D j hj i
    residueQuadraticSchemeAction D L i X (p ≫ f) =
      LinearEquiv.refl T (T ⊗[κ] L.Residual D i) ↔ p ≫ f = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let f : Over.mk (L.componentResidueProjection D j) ⟶ QTarget :=
    L.residueQuadraticMap D j hj i
  exact residueQuadraticSchemeAction_eq_refl_iff D L i X (p ≫ f)

end LocalDensityMass.Manuscript.Section07
