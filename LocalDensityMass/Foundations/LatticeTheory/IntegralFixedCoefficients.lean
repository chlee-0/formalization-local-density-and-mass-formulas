import LocalDensityMass.Foundations.LatticeTheory.IntegralLogarithmicFrame
import LocalDensityMass.Geometry.Smoothening.SmoothCotangentRank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module

/-! Fixed integral dual coefficients and their prime-localized
differentials. These laws do not identify the image Lie lattice or a generic DVR. -/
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

/-- Every identity functional evaluates the comparison differential
on the forward coordinate. No matrix tangent map is supplied. -/
theorem integralMatrix_comparison_dualEvaluation
    (ℓ : identityDifferential (A := A) (L.geometricDilatationStage D m).carrier →ₗ[A] A)
    (i j : Fin n) :
    let B := (L.geometricDilatationStage D m).carrier
    letI := (L.geometricDilatationStage D m).group
    letI : GrpObj (affine (A := A) (NaiveOrthogonal.Ring L.gram)) :=
      NaiveOrthogonal.groupObject L.gram
    letI : IsMonHom (affineMap (L.geometricDilatationSourceCoordinateMap D m)) :=
      L.geometricDilatationSourceComparison_isMonHom D m
    ℓ (identityDifferentialMap (NaiveOrthogonal.Ring L.gram)
      (L.geometricDilatationSourceCoordinateMap D m)
      (IdentityDifferential.d (NaiveOrthogonal.Ring L.gram)
        (counit (A := A) (NaiveOrthogonal.Ring L.gram))
        (Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j))))) =
      ℓ (IdentityDifferential.d B (counit (A := A) B)
        ((L.universalPoint D m).matrix i j)) := by
  letI := (L.geometricDilatationStage D m).group
  letI : GrpObj (affine (A := A) (NaiveOrthogonal.Ring L.gram)) :=
      NaiveOrthogonal.groupObject L.gram
  letI : IsMonHom (affineMap (L.geometricDilatationSourceCoordinateMap D m)) :=
      L.geometricDilatationSourceComparison_isMonHom D m
  exact congrArg ℓ (identityDifferentialMap_d (NaiveOrthogonal.Ring L.gram)
    (L.geometricDilatationSourceCoordinateMap D m)
    (Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j))))

variable (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- Transport the integral identity basis through the frame. -/
def integralInvariantBasis :
    let B := (L.geometricDilatationStage D m).carrier
    Module.Basis (Fin (n * (n - 1) / 2)) B Ω[B⁄A] := by
  let B := (L.geometricDilatationStage D m).carrier
  letI := (L.geometricDilatationStage D m).group
  exact ((L.geometricDilatationSource_integralIdentityBasis D m hm).baseChange B).map
    (invariantDifferentialEquiv B).symm

/-- All logarithmic coefficients are evaluations of the same fixed integral dual basis. -/
theorem integralMatrix_fixedCoefficient (i j : Fin n)
    (a : Fin (n * (n - 1) / 2)) :
    let B := (L.geometricDilatationStage D m).carrier
    letI := (L.geometricDilatationStage D m).group
    let b := L.geometricDilatationSource_integralIdentityBasis D m hm
    (L.integralInvariantBasis D m hm).repr
      (∑ k, (L.universalPoint D m).inverse i k •
        KaehlerDifferential.D A B ((L.universalPoint D m).matrix k j)) a =
      algebraMap A B ((b.dualBasis a)
        (IdentityDifferential.d B (counit (A := A) B)
          ((L.universalPoint D m).matrix i j))) := by
  let B := (L.geometricDilatationStage D m).carrier
  letI := (L.geometricDilatationStage D m).group
  let b := L.geometricDilatationSource_integralIdentityBasis D m hm
  change (b.baseChange B).repr ((invariantDifferentialEquiv B)
    (∑ k, (L.universalPoint D m).inverse i k •
      KaehlerDifferential.D A B ((L.universalPoint D m).matrix k j))) a = _
  rw [← L.integralMatrix_logarithmicDifferential D m i j,
    LinearEquiv.apply_symm_apply, Module.Basis.baseChange_repr_tmul,
    Module.Basis.dualBasis_apply, Algebra.smul_def, mul_one]

/-- The entire inverse-times-differential matrix has these fixed A coefficients. -/
theorem integralMatrix_fixedExpansion (i j : Fin n) :
    let B := (L.geometricDilatationStage D m).carrier
    letI := (L.geometricDilatationStage D m).group
    let b := L.geometricDilatationSource_integralIdentityBasis D m hm
    (∑ k, (L.universalPoint D m).inverse i k •
      KaehlerDifferential.D A B ((L.universalPoint D m).matrix k j)) =
      ∑ a, algebraMap A B ((b.dualBasis a)
        (IdentityDifferential.d B (counit (A := A) B)
          ((L.universalPoint D m).matrix i j))) •
        L.integralInvariantBasis D m hm a := by
  let B := (L.geometricDilatationStage D m).carrier
  letI := (L.geometricDilatationStage D m).group
  let θ := L.integralInvariantBasis D m hm
  let ω := ∑ k, (L.universalPoint D m).inverse i k •
    KaehlerDifferential.D A B ((L.universalPoint D m).matrix k j)
  calc
    ω = ∑ a, θ.repr ω a • θ a := (θ.sum_repr ω).symm
    _ = _ := Finset.sum_congr rfl fun a _ =>
      congrArg (fun z : B => z • θ a) (L.integralMatrix_fixedCoefficient D m hm i j a)

variable (P : Ideal (L.geometricDilatationStage D m).carrier) [P.IsPrime]

/-- The basis in the localization of the same carrier and differential map. -/
def primeDifferentialBasis :
    Module.Basis (Fin (n * (n - 1) / 2)) (Localization.AtPrime P)
      Ω[Localization.AtPrime P⁄A] :=
  (L.integralInvariantBasis D m hm).ofIsLocalizedModule (Localization.AtPrime P)
    P.primeCompl (KaehlerDifferential.map A A
      (L.geometricDilatationStage D m).carrier (Localization.AtPrime P))

/-- This localized basis is the literal image of every integral invariant form. -/
theorem primeDifferentialBasis_apply (a : Fin (n * (n - 1) / 2)) :
    L.primeDifferentialBasis D m hm P a =
      KaehlerDifferential.map A A (L.geometricDilatationStage D m).carrier
        (Localization.AtPrime P) (L.integralInvariantBasis D m hm a) :=
  Module.Basis.ofIsLocalizedModule_apply _ _ _ _ _

/-- Localization retains both stored universal matrix arrays and their inverse. -/
theorem primeMatrix_inverse :
    ((L.universalPoint D m).inverse.map
      (algebraMap (L.geometricDilatationStage D m).carrier (Localization.AtPrime P))) *
      ((L.universalPoint D m).matrix.map
        (algebraMap (L.geometricDilatationStage D m).carrier (Localization.AtPrime P))) = 1 ∧
    ((L.universalPoint D m).matrix.map
      (algebraMap (L.geometricDilatationStage D m).carrier (Localization.AtPrime P))) *
      ((L.universalPoint D m).inverse.map
        (algebraMap (L.geometricDilatationStage D m).carrier (Localization.AtPrime P))) = 1 := by
  let u := (L.universalPoint D m).map L.gram
    (IsScalarTower.toAlgHom A (L.geometricDilatationStage D m).carrier (Localization.AtPrime P))
  exact ⟨u.inverse_mul, u.mul_inverse⟩

/-- The whole fixed-coefficient identity uses the canonical differential specialization. -/
theorem primeMatrix_fixedExpansion (i j : Fin n) :
    let B := (L.geometricDilatationStage D m).carrier
    let R := Localization.AtPrime P
    letI := (L.geometricDilatationStage D m).group
    let b := L.geometricDilatationSource_integralIdentityBasis D m hm
    (∑ k, algebraMap B R ((L.universalPoint D m).inverse i k) •
      KaehlerDifferential.D A R
        (algebraMap B R ((L.universalPoint D m).matrix k j))) =
      ∑ a, algebraMap A R ((b.dualBasis a)
        (IdentityDifferential.d B (counit (A := A) B)
          ((L.universalPoint D m).matrix i j))) •
        L.primeDifferentialBasis D m hm P a := by
  let B := (L.geometricDilatationStage D m).carrier
  let R := Localization.AtPrime P
  letI := (L.geometricDilatationStage D m).group
  let g : Fin n → Fin n → B := (L.universalPoint D m).matrix
  let v : Fin n → Fin n → B := (L.universalPoint D m).inverse
  let b := L.geometricDilatationSource_integralIdentityBasis D m hm
  let θ := L.integralInvariantBasis D m hm
  have hf : (∑ k, v i k • KaehlerDifferential.D A B (g k j)) =
      ∑ a, algebraMap A B ((b.dualBasis a)
        (IdentityDifferential.d B (counit (A := A) B) (g i j))) • θ a :=
    L.integralMatrix_fixedExpansion D m hm i j
  have h := congrArg (KaehlerDifferential.map A A B R) hf
  simp only [map_sum, map_smul, KaehlerDifferential.map_D] at h
  simpa only [primeDifferentialBasis_apply, algebraMap_smul] using h
end LocalDensityMass.BasedLattice
