import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GenericDimension
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueGroup
import Mathlib.RingTheory.LocalRing.Module

/-! Specialization of the smooth relative rank at the identity.
Pulling the locally free smooth cotangent along the identity section gives a
finite free module over the local DVR. Its generic and special fibres
have the same basis count; group translations retain all other points.
This is not a completion-dimension or smooth-phi argument. -/
noncomputable section
open scoped TensorProduct CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
universe u
variable {A R : Type u} [CommRing A] [IsLocalRing A] [CommRing R] [Algebra A R]
  [Algebra.Smooth A R] (ε : R →ₐ[A] A)

/-- Smoothness supplies projectivity of the counit-pulled Kähler module. -/
theorem smooth_moduleProjective : _root_.Module.Projective A (Module R ε) := by
  letI : Algebra R A := ε.toAlgebra
  change _root_.Module.Projective A (A ⊗[R] Ω[R⁄A])
  infer_instance

/-- Over the local base, smooth finite cotangent is free. -/
theorem smooth_moduleFree : _root_.Module.Free A (Module R ε) := by
  letI := smooth_moduleProjective ε
  exact _root_.Module.free_of_flat_of_isLocalRing

/-- The generic and receiving-field fibres share ONE integral
basis. No constant-rank or dimension certificate is assumed. -/
theorem smooth_scalar_finrank_eq (K F : Type u) [Field K] [Algebra A K]
    [Field F] [Algebra A F] :
    _root_.Module.finrank K (K ⊗[A] Module R ε) =
      _root_.Module.finrank F (F ⊗[A] Module R ε) := by
  letI := smooth_moduleFree ε
  let b := _root_.Module.Free.chooseBasis A (Module R ε)
  exact (_root_.Module.finrank_eq_card_basis (b.baseChange K)).trans
    (_root_.Module.finrank_eq_card_basis (b.baseChange F)).symm
end LocalDensityMass.AffineEtaleReduction.IdentityDifferential

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Same terminal source: the integral identity module has a basis of
exactly d elements, counted using generic comparison and smoothness. -/
def geometricDilatationSource_integralIdentityBasis (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Module.Basis (Fin (n * (n - 1) / 2)) A
      (identityDifferential (A := A) (L.geometricDilatationStage D m).carrier) := by
  let B := (L.geometricDilatationStage D m).carrier
  letI : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group
  letI : Algebra.Smooth A B := L.geometricDilatationStage_smooth_of_initial_le D m hm
  let M := identityDifferential (A := A) B
  letI : Module.Free A M := IdentityDifferential.smooth_moduleFree (counit (A := A) B)
  let b := Module.Free.chooseBasis A M
  have hc : Fintype.card (Module.Free.ChooseBasisIndex A M) = n * (n - 1) / 2 :=
    (Module.finrank_eq_card_basis (b.baseChange F)).symm.trans
      (L.geometricDilatationSource_genericIdentityDifferential_finrank D m)
  exact b.reindex (Fintype.equivFinOfCardEq hc)

/-- Every base-receiving field, including residual characteristic two,
has rank d at the same identity. No field-degree/closedness or rank input. -/
theorem geometricDilatationSource_smoothFieldIdentity_finrank (K : Type u)
    [Field K] [Algebra A K] (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Module.finrank K (K ⊗[A] identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier) = n * (n - 1) / 2 := by
  let b := L.geometricDilatationSource_integralIdentityBasis D m hm
  simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis (b.baseChange K)

/-- Group translation transports the residual/generic rank to
every receiving-field point, using its entire evaluation. -/
theorem geometricDilatationSource_smoothFieldPointCotangent_finrank (K : Type u)
    [Field K] [Algebra A K] (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (x : affine (A := A) K ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    Module.finrank K (IdentityDifferential.Module
      (K ⊗[A] (L.geometricDilatationStage D m).carrier)
      (pointEvaluation (L.geometricDilatationStage D m).carrier x)) =
        n * (n - 1) / 2 :=
  (pointIdentityEquiv (L.geometricDilatationStage D m).carrier x).finrank_eq.trans
    (L.geometricDilatationSource_smoothFieldIdentity_finrank D K m hm)

/-- Base-smoothness supplies scalar smoothness, including the
special fibre. No replacement model or receiving smoothness premise. -/
theorem geometricDilatationSource_smoothFieldAlgebra_smooth (K : Type u)
    [Field K] [Algebra A K] (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Algebra.Smooth K (K ⊗[A] (L.geometricDilatationStage D m).carrier) := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  infer_instance

/-- The same terminal paper’s receiving-field counit-point local Krull
 dimension is d. This uses smoothness and the scalar count. -/
theorem geometricDilatationSource_smoothFieldPoint_localKrullDim (K : Type u)
    [Field K] [Algebra A K] (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (x : affine (A := A) K ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    ringKrullDim (RationalIdentity.PointRing
      (pointEvaluation (L.geometricDilatationStage D m).carrier x)) =
        ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  letI := L.geometricDilatationSource_smoothFieldAlgebra_smooth D K m hm
  rw [SmoothPointPolynomialChart.point_krullDim_eq_identityRank,
    L.geometricDilatationSource_smoothFieldPointCotangent_finrank D K m hm x]

/-- Every maximal-ideal quotient field bounds its height. These
are base-field points, including the residual field case. -/
theorem geometricDilatationSource_smoothField_krullDim_le (K : Type u)
    [Field K] [Algebra A K] (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    ringKrullDim (K ⊗[A] (L.geometricDilatationStage D m).carrier) ≤
      ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  let B := (L.geometricDilatationStage D m).carrier
  let R := K ⊗[A] B
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro M hM
  letI : M.IsMaximal := hM
  let T := R ⧸ M
  letI : Field T := Ideal.Quotient.field M
  let Q : R →ₐ[K] T := IsScalarTower.toAlgHom K R T
  have h := GenericResiduePoint.kernel_height_le (A := A) (K := K) (S := B) Q
  have hk : RingHom.ker Q.toRingHom = M := Ideal.mk_ker
  rw [hk, L.geometricDilatationSource_smoothFieldPoint_localKrullDim D T m hm
    (GenericResiduePoint.point Q)] at h
  exact h

/-- The terminal source has dimension d over every base
receiving field. The identity supplies its lower bound. -/
theorem geometricDilatationSource_smoothField_krullDim (K : Type u)
    [Field K] [Algebra A K] (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    ringKrullDim (K ⊗[A] (L.geometricDilatationStage D m).carrier) =
      ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  let B := (L.geometricDilatationStage D m).carrier
  letI : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group
  let ε := pointEvaluation B (1 : affine (A := A) K ⟶ affine (A := A) B)
  have h := L.geometricDilatationSource_smoothFieldPoint_localKrullDim D K m hm
    (1 : affine (A := A) K ⟶ affine (A := A) B)
  have hp := Ideal.height_le_ringKrullDim_of_isPrime (I := RationalIdentity.pointIdeal ε)
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height (RationalIdentity.pointIdeal ε)
    (RationalIdentity.PointRing ε), h] at hp
  exact le_antisymm (L.geometricDilatationSource_smoothField_krullDim_le D K m hm) hp

/-- Krull dimension of the full residue coordinate algebra, including its nilpotents. -/
theorem componentResidueRing_krullDim (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    ringKrullDim (L.componentResidueRing D m) =
      ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact L.geometricDilatationSource_smoothField_krullDim D κ m hm

/-- Krull dimension of the residue scheme. -/
theorem componentResidueObject_dimension (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    topologicalKrullDim (L.componentResidueObject D m).left =
      ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  change topologicalKrullDim (Spec (CommRingCat.of (L.componentResidueRing D m))) = _
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (L.componentResidueRing_krullDim D m hm)
end LocalDensityMass.BasedLattice
