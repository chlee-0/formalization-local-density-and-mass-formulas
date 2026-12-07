import LocalDensityMass.Foundations.AffineGeometry.Morphisms.MatrixFibreCount
import LocalDensityMass.Manuscript.Section06.VolumeComparison
import LocalDensityMass.LocalDensity.Dyadic.DensityResidueCount
import Mathlib.Data.Rat.Cast.CharZero

noncomputable section
open Filter Topology
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- The all-matrix count has the signed physical index correction. -/
theorem density_congruenceCount_eventually :
    ∀ᶠ r : ℕ in atTop,
      (congruenceCount D L r : ℝ) =
        (Nat.card κ : ℝ) ^ (L.physicalLatticeExponent D) *
          (Nat.card (L.wholeRhoFibreRing D →ₐ[A]
            CongruenceRing D.uniformizer r) : ℝ) := by
  let QT := (Matrix (Fin n) (Fin n) A) ⧸
    LinearMap.range (L.physicalStableMatrixMap D)
  let QH := (VolumeMatrices.symmetricLattice A n) ⧸
    LinearMap.range (L.stableFormsMatrixMap D)
  letI : Finite QT := L.stableQuotient_finite D
  have ha : (Nat.card QT : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hratio : (Nat.card QH : ℝ) / (Nat.card QT : ℝ) =
      (Nat.card κ : ℝ) ^ (L.physicalLatticeExponent D) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (L.physicalIndex_card_ratio D)
    simpa only [Rat.cast_div,Rat.cast_zpow,Rat.cast_natCast] using h
  filter_upwards [L.density_Count_finite_identity_eventually D] with r hc
  have hc' : (congruenceCount D L r : ℝ) * (Nat.card QT : ℝ) =
      (Nat.card (L.wholeRhoFibreRing D →ₐ[A]
        CongruenceRing D.uniformizer r) : ℝ) * (Nat.card QH : ℝ) := by
    exact_mod_cast hc
  apply (mul_right_cancel₀ ha)
  rw [←hratio]
  calc
    _ = _ := hc'
    _ = _ := by field_simp [ha]

/-- The density sequence agrees eventually with the normalized whole-rho count. -/
theorem density_sequence_eventually :
    (densitySequence D L) =ᶠ[atTop]
      (fun r : ℕ => (1/2 : ℝ) * (Nat.card κ : ℝ) ^
        (L.physicalLatticeExponent D-((r*orthogonalDimension n : ℕ) : ℤ)) *
        (Nat.card (L.wholeRhoFibreRing D →ₐ[A]
          CongruenceRing D.uniformizer r) : ℝ)) := by
  have hq : (Nat.card κ : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  filter_upwards [L.density_congruenceCount_eventually D] with r hc
  unfold densitySequence unhalvedDensitySequence
  rw [hc]
  rw [←Nat.card_eq_fintype_card]
  rw [sub_eq_add_neg,zpow_add₀ hq]
  ring

/-- The same congruence density has the source value, by finite counts.
This finite-count comparison does not supply an invariant-measure/BLR comparison. -/
theorem density_hasLocalDensity :
    letI : Algebra A κ := D.reduction.toAlgebra
    HasLocalDensity D L
      ((1/2 : ℝ) * (Nat.card κ : ℝ) ^
        (L.physicalLatticeExponent D-(orthogonalDimension n : ℤ)) *
        (Nat.card (L.wholeRhoFibreRing D →ₐ[A] κ) : ℝ)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact (L.density_Point_normalized_tendsto D).congr'
    (L.density_sequence_eventually D).symm
end LocalDensityMass.BasedLattice
