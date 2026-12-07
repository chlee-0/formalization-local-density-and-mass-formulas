import LocalDensityMass.Foundations.GroupSchemes.WholeRhoModelMap
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentFunctoriality

/-! Compatibility of the whole Cho coordinate map with every stage. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local notation "B" => fun m => GroupAlgebra.carrier (geometricDilatationStage L D m)
local notation "C" => L.wholeRhoFibreRing D

/-- Compatibility with the entire naive coordinate map determines the
composite into the smooth Cho algebra. -/
theorem wholeRhoToSourceCoordinateMap_comp (i j : ℕ) (f : B i →ₐ[A] B j)
    (hf : f.comp (L.geometricDilatationSourceCoordinateMap D i) =
      L.geometricDilatationSourceCoordinateMap D j) :
    (L.wholeRhoToSourceCoordinateMap D j).comp f =
      L.wholeRhoToSourceCoordinateMap D i := by
  letI := L.wholeRhoFibre_smooth D
  apply (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D i C).injective
  simp only [L.geometricDilatationSource_smoothAlgebraIsometryEquiv_apply D i,
    AlgHom.comp_assoc, hf, L.wholeRhoToSourceCoordinateMap_comparison]

/-- The literal successor preserves the whole Cho coordinates at every stage. -/
theorem wholeRhoToSourceCoordinateMap_succ (m : ℕ) :
    (L.wholeRhoToSourceCoordinateMap D (m + 1)).comp
        (L.geometricDilatationStage_successorMap D m) =
      L.wholeRhoToSourceCoordinateMap D m := by
  apply L.wholeRhoToSourceCoordinateMap_comp D m (m + 1)
  exact AlgHom.ext fun _ => rfl

/-- The composed chain from any stage to stage zero preserves the
same whole Cho coordinates. -/
theorem wholeRhoToSourceCoordinateMap_chain (m : ℕ) :
    (L.wholeRhoToSourceCoordinateMap D m).comp (L.chainCoordinateMap D m) =
      L.wholeRhoToSourceCoordinateMap D 0 :=
  L.wholeRhoToSourceCoordinateMap_comp D 0 m _
    (L.chainCoordinateMap_source D m)

/-- The successor and the chain give commuting diagrams on every
receiving algebra, including the finite quotients. -/
theorem wholeRhoToSourcePoint_comparisons (m : ℕ) {T : Type u}
    [CommRing T] [Algebra A T] (p : C →ₐ[A] T) :
    ((p.comp (L.wholeRhoToSourceCoordinateMap D (m + 1))).comp
        (L.geometricDilatationStage_successorMap D m) =
      p.comp (L.wholeRhoToSourceCoordinateMap D m)) ∧
    ((p.comp (L.wholeRhoToSourceCoordinateMap D m)).comp
        (L.chainCoordinateMap D m) =
      p.comp (L.wholeRhoToSourceCoordinateMap D 0)) := by
  constructor
  · rw [AlgHom.comp_assoc, L.wholeRhoToSourceCoordinateMap_succ D m]
  · rw [AlgHom.comp_assoc, L.wholeRhoToSourceCoordinateMap_chain D m]

/-- The same diagrams commute as morphisms over the base. -/
theorem wholeRhoToSourceOverMap_comparisons (m : ℕ) :
    (L.wholeRhoToSourceOverMap D (m + 1) ≫ L.successorComparison D m =
      L.wholeRhoToSourceOverMap D m) ∧
    (L.wholeRhoToSourceOverMap D m ≫ L.geometricDilatationChainComparisonOver D m =
      L.wholeRhoToSourceOverMap D 0) := by
  constructor
  · simp only [wholeRhoToSourceOverMap, successorComparison,
      ← affineMap_comp, L.wholeRhoToSourceCoordinateMap_succ D m]
  · simp only [wholeRhoToSourceOverMap, ← L.chainCoordinateMap_comparison D m,
      ← affineMap_comp, L.wholeRhoToSourceCoordinateMap_chain D m]

end LocalDensityMass.BasedLattice
