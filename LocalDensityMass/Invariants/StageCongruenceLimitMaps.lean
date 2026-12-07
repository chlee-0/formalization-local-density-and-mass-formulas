import LocalDensityMass.LocalDensity.Dyadic.DensitySmoothPointLimit
import LocalDensityMass.Invariants.WholeStageCoordinates

/-! Restriction on the compatible families and integral stage points. -/

noncomputable section

namespace LocalDensityMass

open IsLocalRing Manuscript.Section07

universe u

variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

namespace DyadicBase

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- Restrict a compatible family along a map of its coordinate rings. -/
def congruencePointLimitPrecomp (f : B →ₐ[A] C) (w : D.CongruencePointLimit C) :
    D.CongruencePointLimit B :=
  ⟨fun n => (w.val n).comp f, fun m n h => by
    rw [← AlgHom.comp_assoc, w.property m n h]⟩

/-- Literal reduction of integral points commutes with coordinate restriction. -/
theorem integralPointCongruenceLimit_precomp [IsAdicComplete (maximalIdeal A) A]
    (f : B →ₐ[A] C) (x : C →ₐ[A] A) :
    D.congruencePointLimitPrecomp f (D.integralPointCongruenceLimit x) =
      D.integralPointCongruenceLimit (x.comp f) := by
  apply Subtype.ext
  funext n
  change ((D.integralPointCongruenceLimit x).val n).comp f =
    (D.integralPointCongruenceLimit (x.comp f)).val n
  simp only [D.integralPointCongruenceLimit_apply, AlgHom.comp_assoc]

/-- Coordinate restriction is continuous on the compatible families with
their subspace topology from the discrete finite-level point sets. -/
theorem continuous_congruencePointLimitPrecomp (f : B →ₐ[A] C) :
    letI (n : ℕ) : TopologicalSpace (B →ₐ[A] CongruenceRing D.uniformizer (n + 1)) := ⊥
    letI (n : ℕ) : TopologicalSpace (C →ₐ[A] CongruenceRing D.uniformizer (n + 1)) := ⊥
    Continuous (D.congruencePointLimitPrecomp f) := by
  let (n : ℕ) : TopologicalSpace (B →ₐ[A] CongruenceRing D.uniformizer (n + 1)) := ⊥
  let (n : ℕ) : TopologicalSpace (C →ₐ[A] CongruenceRing D.uniformizer (n + 1)) := ⊥
  let (n : ℕ) : DiscreteTopology (C →ₐ[A] CongruenceRing D.uniformizer (n + 1)) :=
    discreteTopology_bot _
  have hc : Continuous (fun w : D.CongruencePointLimit C =>
      (D.congruencePointLimitPrecomp f w).val) := by
    apply continuous_pi
    intro n
    exact (continuous_of_discreteTopology
      (f := fun x : C →ₐ[A] CongruenceRing D.uniformizer (n + 1) => x.comp f)).comp
        ((continuous_apply n).comp continuous_subtype_val)
  exact hc.subtype_mk (fun w => (D.congruencePointLimitPrecomp f w).property)

include D in
/-- Under the adic point homeomorphisms, restriction of integral
points is the continuous coordinatewise restriction of compatible families. -/
theorem continuous_integralPointPrecomp [IsAdicComplete (maximalIdeal A) A]
    [TopologicalSpace A] [IsTopologicalRing A] [Algebra.FiniteType A B] [Algebra.FiniteType A C]
    (hA : IsAdic (maximalIdeal A)) (f : B →ₐ[A] C) :
    letI : TopologicalSpace (B →ₐ[A] A) := affineIntegralPointTopology
    letI : TopologicalSpace (C →ₐ[A] A) := affineIntegralPointTopology
    Continuous (fun x : C →ₐ[A] A => x.comp f) := by
  let : TopologicalSpace (B →ₐ[A] A) := affineIntegralPointTopology
  let : TopologicalSpace (C →ₐ[A] A) := affineIntegralPointTopology
  let (n : ℕ) : TopologicalSpace (B →ₐ[A] CongruenceRing D.uniformizer (n + 1)) := ⊥
  let (n : ℕ) : TopologicalSpace (C →ₐ[A] CongruenceRing D.uniformizer (n + 1)) := ⊥
  let eB := D.integralPointCongruenceHomeomorph (B := B) hA
  let eC := D.integralPointCongruenceHomeomorph (B := C) hA
  have hFun : (fun x : C →ₐ[A] A => x.comp f) =
      fun x => eB.symm (D.congruencePointLimitPrecomp f (eC x)) := by
    funext x
    apply eB.injective
    rw [eB.apply_symm_apply]
    exact (D.integralPointCongruenceLimit_precomp f x).symm
  rw [hFun]
  exact eB.symm.continuous.comp ((D.continuous_congruencePointLimitPrecomp f).comp eC.continuous)

end DyadicBase

namespace BasedLattice

variable {F : Type u} [Field F] [Algebra A F] [IsFractionRing A F]
  [IsAdicComplete (maximalIdeal A) A] {n : ℕ} (L : BasedLattice A F n)

local notation "B" => fun m => AffineEtaleReduction.GroupAlgebra.carrier (geometricDilatationStage L D m)
local notation "C" => L.wholeRhoFibreRing D

/-- The whole Cho compatible families commute with the successor
and the finite chain, including stages below the terminal bound. -/
theorem wholeRhoToSourceCongruenceLimit_comparisons (m : ℕ)
    (w : D.CongruencePointLimit C) :
    D.congruencePointLimitPrecomp (L.geometricDilatationStage_successorMap D m)
        (D.congruencePointLimitPrecomp (L.wholeRhoToSourceCoordinateMap D (m + 1)) w) =
      D.congruencePointLimitPrecomp (L.wholeRhoToSourceCoordinateMap D m) w ∧
    D.congruencePointLimitPrecomp (L.chainCoordinateMap D m)
        (D.congruencePointLimitPrecomp (L.wholeRhoToSourceCoordinateMap D m) w) =
      D.congruencePointLimitPrecomp (L.wholeRhoToSourceCoordinateMap D 0) w := by
  constructor
  · apply Subtype.ext
    funext j
    exact (L.wholeRhoToSourcePoint_comparisons D m (w.val j)).1
  · apply Subtype.ext
    funext j
    exact (L.wholeRhoToSourcePoint_comparisons D m (w.val j)).2

/-- The successor and the finite chain to stage zero induce
continuous restriction on the affine integral points. -/
theorem density_continuous_stagePointRestrictions
    [TopologicalSpace A] [IsTopologicalRing A] (m : ℕ) (hA : IsAdic (maximalIdeal A)) :
    letI (j : ℕ) : TopologicalSpace (B j →ₐ[A] A) := affineIntegralPointTopology
    Continuous (fun x : B (m + 1) →ₐ[A] A => x.comp (L.geometricDilatationStage_successorMap D m)) ∧
    Continuous (fun x : B m →ₐ[A] A => x.comp (L.chainCoordinateMap D m)) :=
  ⟨DyadicBase.continuous_integralPointPrecomp D hA (L.geometricDilatationStage_successorMap D m),
    DyadicBase.continuous_integralPointPrecomp D hA (L.chainCoordinateMap D m)⟩

end BasedLattice

end LocalDensityMass
