import LocalDensityMass.Lattice.HyperbolicResidueTestAction
import LocalDensityMass.Geometry.Residual.HyperbolicReducedResidualBlockMap
import LocalDensityMass.Geometry.Residual.ResidualProduct
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateCompositionBasic

/-! The square of the residual-product maps in Lemma H. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Module
open LocalDensityMass.AffineEtaleReduction
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s : ℕ)

attribute [local instance] originalResidualModule originalResidualTower

local notation "M" => multiHyperbolicSum (k := 1) D L (fun _ : Fin 1 => s)

variable (mL mM : ℕ)
variable (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)
local notation "terminalM" => geometricDilatationStage_identityDefect M D 0 ≤ mM

local notation "Gₗ" => Over.mk (L.componentResidueProjection D mL)
local notation "Gₘ" => Over.mk (componentResidueProjection M D mM)
local notation "C" => Over (NaiveOrthogonal.Base (A := κ))
local notation "Qₗ" i:max => Over.mk (L.residualQuadraticProjection D i)
local notation "Qₘ" i:max => Over.mk (residualQuadraticProjection M D i)
local notation "Rₗ" i:max => Over.mk (L.residualReducedQuadraticProjection D i)
local notation "Rₘ" i:max => Over.mk (residualReducedQuadraticProjection M D i)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The special-fibre extension commutes with the full residual map at each index. -/
theorem hyperbolicResidueQuadraticMap_square (hmM : terminalM) (i : ℕ) :
    @CategoryStruct.comp C _ Gₗ Gₘ (Qₘ i)
        (L.hyperbolicResidueExtension D s mL mM hmL)
        (residueQuadraticMap (A := A) (F := F) (κ := κ) (n := n + 2 * 1)
          M D mM (by exact hmM) i) =
      @CategoryStruct.comp C _ Gₗ (Qₗ i) (Qₘ i)
        (L.residueQuadraticMap D mL hmL i) (L.hyperbolicResidualBlockMap D s i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D mL
  letI := (M).componentResidueRingAlgebra D mM
  letI : Algebra (L.geometricDilatationStage D mL).carrier (L.componentResidueRing D mL) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra ((M).geometricDilatationStage D mM).carrier ((M).componentResidueRing D mM) :=
    Algebra.TensorProduct.rightAlgebra
  let X := L.componentResidueObject D mL
  let T := NaiveOrthogonal.globalRing X
  let e := L.hyperbolicResidueExtension D s mL mM hmL
  let cL := L.residueQuadraticCoordinates D mL hmL i
  let cM := (M).residueQuadraticCoordinates D mM hmM i
  let b := L.hyperbolicResidualBlockCoordinates D s i
  let pL := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D mL) X (𝟙 X)
  let pM := NaiveOrthogonal.affineOverHomEquiv ((M).componentResidueRing D mM) X (𝟙 X ≫ e)
  let reprM := QuadraticOrthogonal.represented ((M).residualQuadraticBasis D i)
    ((M).residualQuadratic D i) (T := T)
  have h := L.hyperbolicResidueTestAction D s mL mM hmL hmM X (𝟙 X)
  have hPoint := L.hyperbolicResidualBlockPoint_eq D s i
    (L.residueQuadraticTestIsometry D mL hmL i pL)
    ((M).residueQuadraticTestIsometry D mM hmM i pM)
    (fun hi => h.1 i hi) (fun hi => by subst i; exact h.2)
  have hCoord : pM.comp cM = (pL.comp cL).comp b := by
    apply reprM.injective
    calc
      _ = (M).residueQuadraticTestPoint D mM hmM i pM :=
        (M).residueQuadraticCoordinates_test D mM hmM i pM
      _ = L.hyperbolicResidualBlockPoint D s i
          (L.residueQuadraticTestPoint D mL hmL i pL) := hPoint.symm
      _ = L.hyperbolicResidualBlockPoint D s i
          (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
            (L.residualQuadratic D i) (pL.comp cL)) :=
        congrArg (L.hyperbolicResidualBlockPoint D s i)
          (L.residueQuadraticCoordinates_test D mL hmL i pL).symm
      _ = _ := (L.hyperbolicResidualBlockCoordinates_represented D s i (pL.comp cL)).symm
  change e ≫ affineMap cM = affineMap cL ≫ affineMap b
  apply (NaiveOrthogonal.affineOverHomEquiv ((M).residualQuadraticRing D i) X).injective
  have hpM := congrArg
    (NaiveOrthogonal.affineOverHomEquiv ((M).componentResidueRing D mM) X)
    (Category.id_comp e)
  have hpL : NaiveOrthogonal.affineOverHomEquiv (L.residualQuadraticRing D i) X (affineMap cL) =
      pL.comp cL :=
    (congrArg (NaiveOrthogonal.affineOverHomEquiv (L.residualQuadraticRing D i) X)
      (Category.id_comp (affineMap cL))).symm.trans
      (ComponentAffine.coordinates_spec_comp _ _ X (𝟙 X) cL)
  calc
    _ = pM.comp cM :=
      (ComponentAffine.coordinates_spec_comp _ _ X e cM).trans
        (congrArg (fun f => f.comp cM) hpM.symm)
    _ = (pL.comp cL).comp b := hCoord
    _ = _ := (congrArg (fun f => f.comp b) hpL.symm).trans
      (ComponentAffine.coordinates_spec_comp _ _ X (affineMap cL) b).symm

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The square descends through the monic inclusions of the reduced factors. -/
theorem hyperbolicResidueReducedQuadraticMap_square (hmM : terminalM) (i : ℕ) :
    @CategoryStruct.comp C _ Gₗ Gₘ (Rₘ i)
        (L.hyperbolicResidueExtension D s mL mM hmL)
        (residueReducedQuadraticMap (A := A) (F := F) (κ := κ) (n := n + 2 * 1)
          M D mM (by exact hmM) i) =
      @CategoryStruct.comp C _ Gₗ (Rₗ i) (Rₘ i)
        (L.residueReducedQuadraticMap D mL hmL i)
        (L.hyperbolicReducedResidualBlockMap D s i) := by
  letI := (M).residualReducedQuadraticInclusion_mono D i
  apply (cancel_mono ((M).residualReducedQuadraticInclusionOver D i)).mp
  simp only [Category.assoc, L.hyperbolicReducedResidualBlockMap_inclusion D s i,
    (M).residueReducedQuadraticMap_comp D mM hmM i]
  rw [← Category.assoc, L.residueReducedQuadraticMap_comp D mL hmL i]
  exact L.hyperbolicResidueQuadraticMap_square D s mL mM hmL hmM i

/-- Combine the reduced block maps using the all-index product. -/
def hyperbolicResidualProductBlockMap :
    L.residualProductTarget D ⟶ (M).residualProductTarget D :=
  ((M).residualProductIsLimit D).lift (Fan.mk (L.residualProductTarget D)
    fun i => L.residualProductProjection D i ≫ L.hyperbolicReducedResidualBlockMap D s i)

omit [IsAdicComplete (maximalIdeal A) A] in
theorem hyperbolicResidualProductBlockMap_projection (i : ℕ) :
    L.hyperbolicResidualProductBlockMap D s ≫ (M).residualProductProjection D i =
      L.residualProductProjection D i ≫ L.hyperbolicReducedResidualBlockMap D s i :=
  ((M).residualProductIsLimit D).fac _ ⟨i⟩

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The residual-product maps commute with extension by the identity on the new plane. -/
theorem hyperbolicResidualProductMap_square (hmM : terminalM) :
    @CategoryStruct.comp C _ Gₗ Gₘ (residualProductTarget M D)
        (L.hyperbolicResidueExtension D s mL mM hmL)
        (residualProductMap (A := A) (F := F) (κ := κ) (n := n + 2 * 1)
          M D mM (by exact hmM)) =
      @CategoryStruct.comp C _ Gₗ (L.residualProductTarget D) (residualProductTarget M D)
        (L.residualProductMap D mL hmL) (L.hyperbolicResidualProductBlockMap D s) := by
  apply ((M).residualProductIsLimit D).hom_ext
  intro ⟨i⟩
  change (_ ≫ _) ≫ (M).residualProductProjection D i =
    (_ ≫ _) ≫ (M).residualProductProjection D i
  simp only [Category.assoc, (M).residualProductMap_projection D mM hmM i,
    L.hyperbolicResidualProductBlockMap_projection D s i]
  rw [← Category.assoc, L.residualProductMap_projection D mL hmL i]
  exact L.hyperbolicResidueReducedQuadraticMap_square D s mL mM hmL hmM i

end LocalDensityMass.BasedLattice
