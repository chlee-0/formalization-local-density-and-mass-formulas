import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroupFactor
import LocalDensityMass.Geometry.Components.KernelComparison.ComponentClosureComparison

/-! Unique finite-etale algebra factors over every field K/kappa,
through same component comparison. Common-closure factors and linear retraction derive all preimages, without perfectness/Galois certificates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] Over.cartesianMonoidalCategory
local instance fieldQuotientResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance fieldQuotientTargetCommRing : CommRing (L.componentFieldAlgebra D m K) :=
  L.componentFieldCommRing D m K
local instance fieldQuotientSourceCommRing : CommRing (L.residueFieldAlgebra D m K) :=
  L.residueFieldCommRing D m K
local instance fieldQuotientTargetAlgebra : Algebra K (L.componentFieldAlgebra D m K) :=
  L.componentFieldAlgebraAlgebra D m K
local instance fieldQuotientSourceAlgebra : Algebra K (L.residueFieldAlgebra D m K) :=
  L.residueFieldAlgebraAlgebra D m K

/-- Same K comparison is injective on every coordinate, by field flatness. -/
theorem fieldComponentCoordinateMap_injective :
    Function.Injective (L.fieldComponentCoordinateMap D m K) :=
  ComponentClosureScalar.rightFieldMap_injective (K := K)
    (L.residueComponentCoordinateMap D m) (L.residueComponentCoordinateMap_injective D m)

/-- Every finite-etale K coefficient has a real component preimage. -/
theorem fieldFiniteEtale_coefficient_preimage (T : Type u)
    [CommRing T] [Algebra K T] [Module.Finite K T] [Algebra.Etale K T]
    (φ : T →ₐ[K] L.residueFieldAlgebra D m K) (t : T) :
    ∃ b : L.componentFieldAlgebra D m K, L.fieldComponentCoordinateMap D m K b = φ t := by
  letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
  letI : Module K (AlgebraicClosure K) := Algebra.toModule
  letI : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
  letI : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
  letI : CommRing (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.instCommRing
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K) := Algebra.TensorProduct.leftAlgebra
  let Φ : AlgebraicClosure K ⊗[K] T →ₐ[AlgebraicClosure K]
      AlgebraicClosure K ⊗[K] L.residueFieldAlgebra D m K :=
    ComponentSplitField.scalarMap (k := K) (K := AlgebraicClosure K)
      (B := T) (R := L.residueFieldAlgebra D m K) φ
  obtain ⟨ψ, hψ, _⟩ := L.fieldClosureFiniteEtale_existsUnique D m K
    (AlgebraicClosure K ⊗[K] T) Φ
  have hz : ComponentSplitField.scalarMap (k := K) (K := AlgebraicClosure K)
      (B := L.componentFieldAlgebra D m K) (R := L.residueFieldAlgebra D m K)
      (L.fieldComponentCoordinateMap D m K) (ψ (1 ⊗ₜ[K] t)) = 1 ⊗ₜ[K] φ t := by
    exact AlgHom.congr_fun hψ (1 ⊗ₜ[K] t)
  exact ComponentClosureScalar.preimage_of_tensor (k := K) (E := AlgebraicClosure K)
    (L.fieldComponentCoordinateMap D m K) (φ t) (ψ (1 ⊗ₜ[K] t)) hz

/-- K-algebra factor derives all algebra laws through the injection. -/
def fieldFiniteEtaleFactor (T : Type u)
    [CommRing T] [Algebra K T] [Module.Finite K T] [Algebra.Etale K T]
    (φ : T →ₐ[K] L.residueFieldAlgebra D m K) :
    T →ₐ[K] L.componentFieldAlgebra D m K :=
  ComponentProductScalar.liftThrough (k := K) (R := T)
    (S := L.componentFieldAlgebra D m K) (T := L.residueFieldAlgebra D m K)
    (L.fieldComponentCoordinateMap D m K)
    (L.fieldComponentCoordinateMap_injective D m K) φ
    (L.fieldFiniteEtale_coefficient_preimage D m K T φ)

/-- Entire comparison factors on every target coordinate. -/
theorem fieldFiniteEtaleFactor_comp (T : Type u)
    [CommRing T] [Algebra K T] [Module.Finite K T] [Algebra.Etale K T]
    (φ : T →ₐ[K] L.residueFieldAlgebra D m K) :
    (L.fieldComponentCoordinateMap D m K).comp (L.fieldFiniteEtaleFactor D m K T φ) = φ := by
  apply AlgHom.ext
  intro t
  exact Classical.choose_spec (L.fieldFiniteEtale_coefficient_preimage D m K T φ t)

/-- Formation of same algebra component quotient is universal after every field change.
Only target finite-etaleness is supplied. No field-change/factor model input. -/
theorem fieldFiniteEtale_existsUnique (T : Type u)
    [CommRing T] [Algebra K T] [Module.Finite K T] [Algebra.Etale K T]
    (φ : T →ₐ[K] L.residueFieldAlgebra D m K) :
    ∃! χ : T →ₐ[K] L.componentFieldAlgebra D m K,
      (L.fieldComponentCoordinateMap D m K).comp χ = φ := by
  refine ⟨L.fieldFiniteEtaleFactor D m K T φ, L.fieldFiniteEtaleFactor_comp D m K T φ, ?_⟩
  intro χ hχ
  apply AlgHom.ext
  intro t
  apply L.fieldComponentCoordinateMap_injective D m K
  exact (AlgHom.congr_fun hχ t).trans
    (AlgHom.congr_fun (L.fieldFiniteEtaleFactor_comp D m K T φ) t).symm

/-- Finite-etale affine group morphisms have group factors
through same pulled-back comparison. All factor laws are derived. -/
def fieldFiniteEtaleFactorIsMonHom (T : Type u)
    [CommRing T] [Algebra K T] [Module.Finite K T] [Algebra.Etale K T]
    [GrpObj (AffineEtaleReduction.affine (A := K) T)]
    (φ : T →ₐ[K] L.residueFieldAlgebra D m K)
    (hφ : letI := L.residueFieldGroup D m K
      IsMonHom (AffineEtaleReduction.affineMap (A := K) (T := T) (U := L.residueFieldAlgebra D m K) φ)) :=
  letI := L.residueFieldGroup D m K
  letI := L.componentFieldGroup D m K
  letI : IsMonHom (AffineEtaleReduction.affineMap (A := K) (T := L.componentFieldAlgebra D m K) (U := L.residueFieldAlgebra D m K) (L.fieldComponentCoordinateMap D m K)) :=
    L.fieldComponentMap_isMonHom D m K
  letI : IsMonHom (AffineEtaleReduction.affineMap (A := K) (T := T) (U := L.residueFieldAlgebra D m K) φ) := hφ
  let θ : L.componentFieldAlgebra D m K →ₐ[K] L.residueFieldAlgebra D m K :=
    L.fieldComponentCoordinateMap D m K
  let hi : Function.Injective θ := L.fieldComponentCoordinateMap_injective D m K
  ComponentAffine.factor_isMonHom (k := K) (B := L.componentFieldAlgebra D m K)
    (S := L.residueFieldAlgebra D m K) (T := T) θ hi
    (L.fieldFiniteEtaleFactor D m K T φ) φ
    (L.fieldFiniteEtaleFactor_comp D m K T φ)

/-- Every field K/kappa has unique finite-etale affine group factors;
no perfection/algebraicity/closedness or factor-group hypothesis is an input. -/
theorem fieldFiniteEtale_group_existsUnique (T : Type u)
    [CommRing T] [Algebra K T] [Module.Finite K T] [Algebra.Etale K T]
    [GrpObj (AffineEtaleReduction.affine (A := K) T)]
    (φ : T →ₐ[K] L.residueFieldAlgebra D m K)
    (hφ : letI := L.residueFieldGroup D m K
      IsMonHom (AffineEtaleReduction.affineMap (A := K) (T := T) (U := L.residueFieldAlgebra D m K) φ)) :
    letI := L.componentFieldGroup D m K
    ∃! χ : T →ₐ[K] L.componentFieldAlgebra D m K,
      (L.fieldComponentCoordinateMap D m K).comp χ = φ ∧
        IsMonHom (AffineEtaleReduction.affineMap (A := K) (T := T) (U := L.componentFieldAlgebra D m K) χ) := by
  letI := L.componentFieldGroup D m K
  refine ⟨L.fieldFiniteEtaleFactor D m K T φ,
    ⟨L.fieldFiniteEtaleFactor_comp D m K T φ,
      L.fieldFiniteEtaleFactorIsMonHom D m K T φ hφ⟩, ?_⟩
  intro χ hχ
  exact (L.fieldFiniteEtale_existsUnique D m K T φ).unique hχ.1
    (L.fieldFiniteEtaleFactor_comp D m K T φ)

end LocalDensityMass.BasedLattice
