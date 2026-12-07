import LocalDensityMass.Geometry.Smoothening.CotangentSplitFrame
import Mathlib.LinearAlgebra.Determinant

/-! Determinant comparison for the same integral cotangent/kernel and Htilde
sequence. The normalized alternating form uses the accepted split basis.
This does not identify an invariant measure or a physical volume scalar. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance choRelativeDeterminantStableEndAddGroup : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance choRelativeDeterminantStableFormsAddGroup : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local notation "B" => GroupAlgebra.carrier (L.geometricDilatationStage D m)
local instance choRelativeDeterminantSourceGroup : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group
local notation "M₀" => identityDifferential (A := A) B
local notation "d" => n * (n - 1) / 2
local notation "h" => Module.finrank A (VolumeMatrices.symmetricLattice A n)

/-- The split frame defines a normalized determinant form on same Ttilde. -/
def relativeDeterminant :
    L.stableEnd D [⋀^Fin d ⊕ Fin h]→ₗ[A] A :=
  (L.cotangentSplitBasis D m hm).det

/-- The stage basis, reindexed only to the same split-frame index. -/
def relativeStageBasis :
    Module.Basis (Fin d ⊕ Fin h) A (L.stableEnd D) := by
  let b := L.smoothStageBasis (L.stabilizationIndex D)
  exact b.reindex (b.indexEquiv (L.cotangentSplitBasis D m hm))

/-- Arbitrary quotient columns retain the psi images. No chosen-lift witness is supplied. -/
theorem relativeDeterminant_factor
    (ell : Fin d → (M₀ →ₗ[A] A)) (X : Fin h → L.stableEnd D) :
    L.relativeDeterminant D m hm
        (Sum.elim (fun i => L.cotangentSplitEquiv D m hm (ell i, 0)) X) =
      Matrix.det (fun i j => ell j
        (L.geometricDilatationSource_integralIdentityBasis D m hm i)) *
        (L.stableFormsBasis D).det (fun j => L.stablePsi D (X j)) := by
  classical
  let b := L.cotangentSplitBasis D m hm
  let cols := Sum.elim (fun i => L.cotangentSplitEquiv D m hm (ell i, 0)) X
  have hmat : b.toMatrix cols =
      Matrix.fromBlocks
        (fun i j => ell j (L.geometricDilatationSource_integralIdentityBasis D m hm i))
        (fun i j => b.repr (X j) (Sum.inl i))
        0 ((L.stableFormsBasis D).toMatrix
          (fun j => L.stablePsi D (X j))) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change b.repr (L.cotangentSplitEquiv D m hm (ell j, 0)) (Sum.inl i) = _
      exact L.cotangentSplitBasis_repr_inl D m hm (ell j) 0 i
    · rfl
    · change b.repr (L.cotangentSplitEquiv D m hm (ell j, 0)) (Sum.inr i) = 0
      rw [L.cotangentSplitBasis_repr_inr D m hm,
        L.cotangentSplitEquiv_psi D m hm]
      simp only [map_zero, Finsupp.zero_apply]
    · change b.repr (X j) (Sum.inr i) =
        (L.stableFormsBasis D).repr (L.stablePsi D (X j)) i
      exact L.cotangentSplitBasis_repr_inr D m hm (X j) i
  change (b.toMatrix cols).det = _ *
    ((L.stableFormsBasis D).toMatrix (fun j => L.stablePsi D (X j))).det
  rw [hmat]
  exact Matrix.det_fromBlocks_zero₂₁
    (fun (i j : Fin d) => ell j
      (L.geometricDilatationSource_integralIdentityBasis D m hm i))
    (fun (i : Fin d) (j : Fin h) => b.repr (X j) (Sum.inl i))
    ((L.stableFormsBasis D).toMatrix (fun j => L.stablePsi D (X j)))

/-- The determinant comparison with the stage basis is an internally proved unit. -/
theorem relativeDeterminant_stage_unit :
    IsUnit (L.relativeDeterminant D m hm (L.relativeStageBasis D m hm)) :=
  (L.cotangentSplitBasis D m hm).isUnit_det (L.relativeStageBasis D m hm)

/-- The two integral determinant forms differ by that same unit coefficient. -/
theorem relativeDeterminant_stage_comparison :
    L.relativeDeterminant D m hm =
      L.relativeDeterminant D m hm (L.relativeStageBasis D m hm) •
        (L.relativeStageBasis D m hm).det :=
  (L.relativeDeterminant D m hm).eq_smul_basis_det
    (L.relativeStageBasis D m hm)

end LocalDensityMass.BasedLattice
