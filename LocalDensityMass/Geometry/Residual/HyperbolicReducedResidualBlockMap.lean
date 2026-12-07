import LocalDensityMass.Geometry.Residual.HyperbolicResidualBlockMap
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ReducedCoordinatesBasic

/-! The block map of Lemma H on the reduced residual factors. -/

noncomputable section

open CategoryTheory

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s : ℕ)

local notation "M" => multiHyperbolicSum D L (fun _ : Fin 1 => s)

/-- Descend the full coordinate pullback through the literal nilradical quotients. -/
def hyperbolicReducedResidualBlockCoordinates (i : ℕ) :
    residualReducedQuadraticRing M D i →ₐ[κ] L.residualReducedQuadraticRing D i := by
  letI := L.residualReducedQuadraticRing_reduced D i
  exact ReducedCoordinates.factor
    ((L.residualReducedQuadraticQuotient D i).comp (L.hyperbolicResidualBlockCoordinates D s i))

/-- Both full coordinate maps agree after quotienting by the nilradicals. -/
theorem hyperbolicReducedResidualBlockCoordinates_comp (i : ℕ) :
    (L.hyperbolicReducedResidualBlockCoordinates D s i).comp
      (residualReducedQuadraticQuotient M D i) =
    (L.residualReducedQuadraticQuotient D i).comp
      (L.hyperbolicResidualBlockCoordinates D s i) := by
  letI := L.residualReducedQuadraticRing_reduced D i
  exact ReducedCoordinates.factor_comp _

/-- The block extension between the reduced residual factors. -/
def hyperbolicReducedResidualBlockMap (i : ℕ) :
    Over.mk (L.residualReducedQuadraticProjection D i) ⟶
      Over.mk (residualReducedQuadraticProjection M D i) :=
  AffineEtaleReduction.affineMap (L.hyperbolicReducedResidualBlockCoordinates D s i)

/-- The block extension on reduced factors commutes with the inclusions. -/
theorem hyperbolicReducedResidualBlockMap_inclusion (i : ℕ) :
    L.hyperbolicReducedResidualBlockMap D s i ≫ residualReducedQuadraticInclusionOver M D i =
    L.residualReducedQuadraticInclusionOver D i ≫ L.hyperbolicResidualBlockMap D s i := by
  let qL := L.residualReducedQuadraticQuotient D i
  let qM := residualReducedQuadraticQuotient M D i
  let f := L.hyperbolicResidualBlockCoordinates D s i
  let fRed := L.hyperbolicReducedResidualBlockCoordinates D s i
  change AffineEtaleReduction.affineMap fRed ≫ AffineEtaleReduction.affineMap qM =
    AffineEtaleReduction.affineMap qL ≫ AffineEtaleReduction.affineMap f
  calc
    _ = AffineEtaleReduction.affineMap (fRed.comp qM) :=
      (AffineEtaleReduction.affineMap_comp qM fRed).symm
    _ = AffineEtaleReduction.affineMap (qL.comp f) :=
      congrArg (fun θ => AffineEtaleReduction.affineMap θ)
        (L.hyperbolicReducedResidualBlockCoordinates_comp D s i)
    _ = _ := AffineEtaleReduction.affineMap_comp f qL

end LocalDensityMass.BasedLattice
