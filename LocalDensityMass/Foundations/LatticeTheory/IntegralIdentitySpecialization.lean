import LocalDensityMass.Foundations.LatticeTheory.IntegralFixedCoefficients

/-! The counit pullback of the invariant differential frame. The target is
the balanced identity tensor module, not relative differentials of A/A.
Top-exterior specialization and determinant/measure comparisons are separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]

/-- Contract only the first tensor factor through the same group's counit. -/
def counitTensor (M : Type u) [AddCommGroup M] [_root_.Module A M] :
    R ⊗[A] M →ₗ[A] M :=
  (TensorProduct.lid A M).toLinearMap.comp
    (TensorProduct.map (counit (A := A) R).toLinearMap LinearMap.id)

@[simp] theorem counitTensor_tmul (M : Type u) [AddCommGroup M] [_root_.Module A M]
    (r : R) (v : M) :
    counitTensor R M (r ⊗ₜ[A] v) = counit (A := A) R r • v := by
  simp [counitTensor]

private theorem counitTensor_smul (M : Type u) [AddCommGroup M] [_root_.Module A M]
    (r : R) (z : R ⊗[A] M) :
    counitTensor R M (r • z) = counit (A := A) R r • counitTensor R M z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [smul_add, map_add, hz, hw]
  | tmul a v =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, counitTensor_tmul,
      map_mul, mul_smul]

/-- The canonical one-tensor pullback along the identity section. -/
def identityPullback : Ω[R⁄A] →ₗ[A] identityDifferential (A := A) R := by
  letI := (counit (A := A) R).toAlgebra
  letI : IsScalarTower A R A := IsScalarTower.of_algHom (counit (A := A) R)
  change Ω[R⁄A] →ₗ[A] A ⊗[R] Ω[R⁄A]
  exact (TensorProduct.mk R A Ω[R⁄A] (1 : A)).restrictScalars A

@[simp] theorem identityPullback_D (r : R) :
    identityPullback R (KaehlerDifferential.D A R r) =
      IdentityDifferential.d R (counit (A := A) R) r := rfl

private theorem identityPullback_smul (r : R) (ω : Ω[R⁄A]) :
    identityPullback R (r • ω) = counit (A := A) R r • identityPullback R ω := by
  letI := (counit (A := A) R).toAlgebra
  letI : IsScalarTower A R A := IsScalarTower.of_algHom (counit (A := A) R)
  change (1 : A) ⊗ₜ[R] (r • ω) =
    counit (A := A) R r • ((1 : A) ⊗ₜ[R] ω)
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  rfl

private def counitFirst : R ⊗[A] R →ₐ[A] R :=
  Algebra.TensorProduct.productMap
    ((Algebra.ofId A R).comp (counit (A := A) R)) (AlgHom.id A R)

private theorem counitFirst_tmul (a r : R) :
    counitFirst R (a ⊗ₜ[A] r) = counit (A := A) R a • r := by
  simp [counitFirst, Algebra.smul_def]

private theorem counitFirst_translation (r : R) :
    counitFirst R (translation R (𝟙 (affine (A := A) R)) ((1 : R) ⊗ₜ[A] r)) = r := by
  have ha : affineMap ((Algebra.ofId A R).comp (counit (A := A) R)) =
      (1 : affine (A := A) R ⟶ affine (A := A) R) := by
    rw [← coordinates_one R, affineMap_coordinates]
  have h := translation_coordinates R (𝟙 (affine (A := A) R))
    ((Algebra.ofId A R).comp (counit (A := A) R)) (𝟙 (affine (A := A) R))
  simp only [ha, Category.comp_id, one_mul, coordinates_identity] at h
  have hr := DFunLike.congr_fun h r
  change counitFirst R
    (translation R (𝟙 (affine (A := A) R)) ((1 : R) ⊗ₜ[A] r)) = r at hr
  exact hr

private theorem counitTensor_tensorD (z : R ⊗[A] R) :
    counitTensor R (identityDifferential (A := A) R)
      (IdentityDifferential.tensorD R (counit (A := A) R) R z) =
    IdentityDifferential.dLinear R (counit (A := A) R) (counitFirst R z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a r =>
    rw [IdentityDifferential.tensorD_tmul, counitTensor_tmul, counitFirst_tmul, map_smul]
    rfl

private theorem invariantDifferential_counit_D (r : R) :
    counitTensor R (identityDifferential (A := A) R)
      (invariantDifferentialEquiv R (KaehlerDifferential.D A R r)) =
    IdentityDifferential.d R (counit (A := A) R) r := by
  rw [invariantDifferentialEquiv_D, counitTensor_tensorD, counitFirst_translation]
  rfl

private theorem invariantDifferential_counit (ω : Ω[R⁄A]) :
    counitTensor R (identityDifferential (A := A) R) (invariantDifferentialEquiv R ω) =
      identityPullback R ω := by
  have hω : ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D A R)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hω using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨r, rfl⟩ := hω
    exact (invariantDifferential_counit_D R r).trans (identityPullback_D R r).symm
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r ω _ hω =>
    rw [map_smul, counitTensor_smul, hω, identityPullback_smul]

end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local notation "B" => GroupAlgebra.carrier (L.geometricDilatationStage D m)
local instance : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group

/-- The same stage's identity-section pullback. -/
def integralIdentityPullback : Ω[B⁄A] →ₗ[A] identityDifferential (A := A) B :=
  identityPullback B

/-- Evaluate the invariant trivialization through the counit. -/
theorem integralInvariantIdentity_pullback (ω : Ω[B⁄A]) :
    L.integralIdentityPullback D m ω =
      counitTensor B (identityDifferential (A := A) B) (invariantDifferentialEquiv B ω) :=
  (invariantDifferential_counit B ω).symm

/-- The invariant columns specialize to the integral identity basis. -/
theorem integralInvariantIdentity_basis
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (a : Fin (n * (n - 1) / 2)) :
    L.integralIdentityPullback D m (L.integralInvariantBasis D m hm a) =
      L.geometricDilatationSource_integralIdentityBasis D m hm a := by
  rw [L.integralInvariantIdentity_pullback D m]
  have hcol : invariantDifferentialEquiv B (L.integralInvariantBasis D m hm a) =
      (1 : B) ⊗ₜ[A] L.geometricDilatationSource_integralIdentityBasis D m hm a := by
    simp [integralInvariantBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply]
  rw [hcol, counitTensor_tmul, map_one, one_smul]

end LocalDensityMass.BasedLattice
