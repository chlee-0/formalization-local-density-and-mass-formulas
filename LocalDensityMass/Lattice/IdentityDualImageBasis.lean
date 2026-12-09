import LocalDensityMass.Foundations.LinearAlgebra.IdentityDualMatrix
import LocalDensityMass.Foundations.LatticeTheory.IntegralFixedCoefficients
import Mathlib.Algebra.Module.Submodule.Equiv

/-! The fixed matrices as a basis of the integral source dual image.
The range is the range of the comparison evaluation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- Terminal dual basis mapped into the integral comparison IMAGE. -/
def identityDualImageBasis :
    Module.Basis (Fin (n * (n - 1) / 2)) A
      (LinearMap.range (L.identityDualMatrix D m)) :=
  (L.geometricDilatationSource_integralIdentityBasis D m hm).dualBasis.map
    (LinearEquiv.ofInjective (L.identityDualMatrix D m)
      (L.identityDualMatrix_injective D m))

/-- The entire image basis matrix is the same comparison evaluation. -/
theorem identityDualImageBasis_val (a : Fin (n * (n - 1) / 2)) :
    (L.identityDualImageBasis D m hm a).val =
      L.identityDualMatrix D m
        ((L.geometricDilatationSource_integralIdentityBasis D m hm).dualBasis a) := by
  rfl

/-- Every entry is the fixed integral dual coefficient already used in u^-1du. -/
theorem identityDualImageBasis_entry (a : Fin (n * (n - 1) / 2)) (i j : Fin n) :
    (L.identityDualImageBasis D m hm a).val i j =
      ((L.geometricDilatationSource_integralIdentityBasis D m hm).dualBasis a)
        (IdentityDifferential.d (L.geometricDilatationStage D m).carrier
          (counit (A := A) (L.geometricDilatationStage D m).carrier)
          ((L.universalPoint D m).matrix i j)) := by
  rfl

/-- Coordinates of every range element use its canonical source preimage. -/
theorem identityDualImageBasis_repr
    (y : LinearMap.range (L.identityDualMatrix D m))
    (a : Fin (n * (n - 1) / 2)) :
    (L.identityDualImageBasis D m hm).repr y a =
      ((LinearEquiv.ofInjective (L.identityDualMatrix D m)
        (L.identityDualMatrix_injective D m)).symm y)
        (L.geometricDilatationSource_integralIdentityBasis D m hm a) := by
  let b := L.geometricDilatationSource_integralIdentityBasis D m hm
  let e := LinearEquiv.ofInjective (L.identityDualMatrix D m)
    (L.identityDualMatrix_injective D m)
  change b.dualBasis.repr (e.symm y) a = _
  exact b.dualBasis_repr (e.symm y) a

/-- Canonical range restriction retains every coefficient of the dual. -/
theorem identityDualImageBasis_repr_source
    (ell : identityDifferential (A := A) (L.geometricDilatationStage D m).carrier →ₗ[A] A)
    (a : Fin (n * (n - 1) / 2)) :
    (L.identityDualImageBasis D m hm).repr
      ⟨L.identityDualMatrix D m ell, LinearMap.mem_range_self _ _⟩ a =
      ell (L.geometricDilatationSource_integralIdentityBasis D m hm a) := by
  let e := LinearEquiv.ofInjective (L.identityDualMatrix D m)
    (L.identityDualMatrix_injective D m)
  change (L.identityDualImageBasis D m hm).repr (e ell) a = _
  rw [L.identityDualImageBasis_repr D m hm, e.symm_apply_apply]

/-- The whole comparison matrix is reconstructed in its integral image basis. -/
theorem identityDualImageBasis_expansion
    (ell : identityDifferential (A := A) (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    L.identityDualMatrix D m ell =
      ∑ a, ell (L.geometricDilatationSource_integralIdentityBasis D m hm a) •
        (L.identityDualImageBasis D m hm a).val := by
  let b := L.geometricDilatationSource_integralIdentityBasis D m hm
  have h := congrArg (L.identityDualMatrix D m) (b.dualBasis.sum_repr ell)
  simpa only [map_sum, map_smul, Module.Basis.dualBasis_repr,
    L.identityDualImageBasis_val D m hm] using h.symm

/-- The same identity cotangent basis is dual to the image basis. -/
theorem identityDualImageBasis_pairing (a k : Fin (n * (n - 1) / 2)) :
    ((LinearEquiv.ofInjective (L.identityDualMatrix D m)
      (L.identityDualMatrix_injective D m)).symm
      (L.identityDualImageBasis D m hm a))
        (L.geometricDilatationSource_integralIdentityBasis D m hm k) =
      if a = k then 1 else 0 := by
  let b := L.geometricDilatationSource_integralIdentityBasis D m hm
  let e := LinearEquiv.ofInjective (L.identityDualMatrix D m)
    (L.identityDualMatrix_injective D m)
  change (e.symm (e (b.dualBasis a))) (b k) = _
  rw [e.symm_apply_apply]
  simpa only [eq_comm] using b.dualBasis_apply_self a k

/-- The logarithmic coefficients are entries of the image basis. -/
theorem integralMatrix_imageCoefficient (i j : Fin n)
    (a : Fin (n * (n - 1) / 2)) :
    let B := (L.geometricDilatationStage D m).carrier
    letI := (L.geometricDilatationStage D m).group
    (L.integralInvariantBasis D m hm).repr
      (∑ k, (L.universalPoint D m).inverse i k •
        KaehlerDifferential.D A B ((L.universalPoint D m).matrix k j)) a =
      algebraMap A B ((L.identityDualImageBasis D m hm a).val i j) := by
  rw [L.identityDualImageBasis_entry D m hm]
  exact L.integralMatrix_fixedCoefficient D m hm i j a

/-- Whole u^-1du has the fixed matrices from the integral comparison image. -/
theorem integralMatrix_imageExpansion (i j : Fin n) :
    let B := (L.geometricDilatationStage D m).carrier
    letI := (L.geometricDilatationStage D m).group
    (∑ k, (L.universalPoint D m).inverse i k •
      KaehlerDifferential.D A B ((L.universalPoint D m).matrix k j)) =
      ∑ a, algebraMap A B ((L.identityDualImageBasis D m hm a).val i j) •
        L.integralInvariantBasis D m hm a := by
  simp only [L.identityDualImageBasis_entry D m hm]
  exact L.integralMatrix_fixedExpansion D m hm i j
end LocalDensityMass.BasedLattice
