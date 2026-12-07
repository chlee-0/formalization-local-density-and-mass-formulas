import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupTranslation

/-! Invariant differential trivialization for the affine group. Translation
of the universal point identifies ambient differentials with the scalar
extension of the same identity module. No freeness or smoothness is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R]

@[simp] theorem coordinates_identity :
    coordinates R (𝟙 (affine (A := A) R)) = AlgHom.id A R := by
  have hi : affineMap (AlgHom.id A R) = 𝟙 (affine (A := A) R) := by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  rw [← hi, coordinates_affineMap]

/-- Cotangent module at the universal point, relative to the first R scalar. -/
abbrev universalPointDifferential :=
  IdentityDifferential.Module (R ⊗[A] R) (pointEvaluation R (𝟙 (affine (A := A) R)))

instance universalPointModuleA : _root_.Module A (universalPointDifferential (A := A) R) :=
  _root_.Module.compHom _ (algebraMap A R)

instance universalPointScalarTower : IsScalarTower A R (universalPointDifferential (A := A) R) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- Differentiate only the second coordinate, evaluating both coordinates diagonally. -/
def diagonalD : R ⊗[A] R →ₗ[R] Ω[R⁄A] :=
  (KaehlerDifferential.D A R).toLinearMap.liftBaseChange R

@[simp] theorem diagonalD_tmul (a r : R) :
    diagonalD R (a ⊗ₜ[A] r) = a • KaehlerDifferential.D A R r := rfl

theorem diagonalD_mul (x y : R ⊗[A] R) :
    diagonalD R (x * y) =
      pointEvaluation R (𝟙 (affine (A := A) R)) x • diagonalD R y +
        pointEvaluation R (𝟙 (affine (A := A) R)) y • diagonalD R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [add_mul, map_add, hx, hz, add_smul, smul_add]; abel
  | tmul a r =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [mul_add, map_add, hy, hz, add_smul, smul_add]; abel
    | tmul b s =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, diagonalD_tmul,
        pointEvaluation_tmul, coordinates_identity, AlgHom.id_apply,
        Derivation.leibniz, smul_add, smul_smul]
      congr 1 <;> congr 1 <;> ring

/-- Universal derivations recover ambient differentials from the diagonal cotangent. -/
def fromUniversalPoint : universalPointDifferential (A := A) R →ₗ[R] Ω[R⁄A] :=
  IdentityDifferential.lift (R ⊗[A] R) (pointEvaluation R (𝟙 (affine (A := A) R)))
    (diagonalD R) (by rw [Algebra.TensorProduct.one_def, diagonalD_tmul]; simp)
    (diagonalD_mul R)

@[simp] theorem fromUniversalPoint_d (z : R ⊗[A] R) :
    fromUniversalPoint R (IdentityDifferential.d (R ⊗[A] R)
      (pointEvaluation R (𝟙 (affine (A := A) R))) z) = diagonalD R z :=
  IdentityDifferential.lift_d _ _ _ _ _ _

/-- Differentiating second coordinates at the universal point. -/
def universalPointDerivation : Derivation A R (universalPointDifferential (A := A) R) where
  toLinearMap := ((IdentityDifferential.dLinear (R ⊗[A] R)
    (pointEvaluation R (𝟙 (affine (A := A) R)))).restrictScalars A).comp
      (Algebra.TensorProduct.includeRight : R →ₐ[A] R ⊗[A] R).toLinearMap
  map_one_eq_zero' := by
    change IdentityDifferential.d _ _ (1 : R ⊗[A] R) = 0
    simp [IdentityDifferential.d] <;> rfl
  leibniz' r s := by
    change IdentityDifferential.d _ _
      ((Algebra.TensorProduct.includeRight : R →ₐ[A] R ⊗[A] R) (r * s)) = _
    rw [map_mul, IdentityDifferential.d_mul]
    simp only [Algebra.TensorProduct.includeRight_apply, pointEvaluation_tmul,
      coordinates_identity, AlgHom.id_apply, one_mul]
    rfl

/-- The inverse is the Kähler universal map, with no identification witness. -/
def toUniversalPoint : Ω[R⁄A] →ₗ[R] universalPointDifferential (A := A) R :=
  (universalPointDerivation R).liftKaehlerDifferential

@[simp] theorem toUniversalPoint_D (r : R) :
    toUniversalPoint R (KaehlerDifferential.D A R r) =
      IdentityDifferential.d (R ⊗[A] R) (pointEvaluation R (𝟙 (affine (A := A) R)))
        ((1 : R) ⊗ₜ[A] r) := by
  rw [toUniversalPoint, Derivation.liftKaehlerDifferential_comp_D]
  rfl

/-- The diagonal cotangent is the same ambient differential module, on all relations. -/
def universalPointEquiv : Ω[R⁄A] ≃ₗ[R] universalPointDifferential (A := A) R :=
  LinearEquiv.ofLinear (toUniversalPoint R) (fromUniversalPoint R) (by
    apply IdentityDifferential.linearMap_ext (R ⊗[A] R)
      (pointEvaluation R (𝟙 (affine (A := A) R)))
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      change toUniversalPoint R (fromUniversalPoint R
        (IdentityDifferential.d (R ⊗[A] R)
          (pointEvaluation R (𝟙 (affine (A := A) R))) 0)) =
        IdentityDifferential.d (R ⊗[A] R)
          (pointEvaluation R (𝟙 (affine (A := A) R))) 0
      have hd : IdentityDifferential.d (R ⊗[A] R)
          (pointEvaluation R (𝟙 (affine (A := A) R))) 0 = 0 :=
        (IdentityDifferential.dLinear (R ⊗[A] R)
          (pointEvaluation R (𝟙 (affine (A := A) R)))).map_zero
      exact (congrArg (fun z : universalPointDifferential (A := A) R =>
        toUniversalPoint R (fromUniversalPoint R z)) hd).trans
        (((congrArg (toUniversalPoint R) (fromUniversalPoint R).map_zero).trans
          (toUniversalPoint R).map_zero).trans hd.symm)
    | add z w hz hw => simp only [IdentityDifferential.d_add, map_add, hz, hw]
    | tmul a r =>
      simp only [LinearMap.comp_apply, fromUniversalPoint_d, diagonalD_tmul,
        map_smul, toUniversalPoint_D, LinearMap.id_apply]
      have h := IdentityDifferential.d_smul (R ⊗[A] R)
        (pointEvaluation R (𝟙 (affine (A := A) R))) a ((1 : R) ⊗ₜ[A] r)
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h.symm) (by
    apply Derivation.liftKaehlerDifferential_unique
    ext r
    simp)

variable [GrpObj (affine (A := A) R)]

/-- Invariant differentials trivialize the ambient module, without a freeness premise. -/
def invariantDifferentialEquiv : Ω[R⁄A] ≃ₗ[R] R ⊗[A] identityDifferential (A := A) R :=
  (universalPointEquiv R).trans (pointIdentityEquiv R (𝟙 (affine (A := A) R)))

/-- The frame is evaluated on the literal translation of the universal coordinate. -/
theorem invariantDifferentialEquiv_D (r : R) :
    invariantDifferentialEquiv R (KaehlerDifferential.D A R r) =
      IdentityDifferential.tensorD R (counit R) R
        (translation R (𝟙 (affine (A := A) R)) ((1 : R) ⊗ₜ[A] r)) := by
  change pointIdentityEquiv R _ (toUniversalPoint R (KaehlerDifferential.D A R r)) = _
  rw [toUniversalPoint_D, pointIdentityEquiv_d]

variable (k C : Type u) [Field k] [Algebra A k]
    [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower A R C]
    [Algebra k C] [IsScalarTower A k C]

/-- The residue restriction is a scalar extension of the identity residue vector space. -/
def residueDifferentialEquiv : C ⊗[R] Ω[R⁄A] ≃ₗ[C]
    C ⊗[k] (k ⊗[A] identityDifferential (A := A) R) :=
  ((invariantDifferentialEquiv R).baseChange R C _ _).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A R C C
      (identityDifferential (A := A) R)).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A k C C
        (identityDifferential (A := A) R)).symm)

include k in
/-- Restriction to every residue algebra is free. No center-freeness witness is supplied. -/
theorem residueDifferential_free : _root_.Module.Free C (C ⊗[R] Ω[R⁄A]) :=
  _root_.Module.Free.of_equiv (residueDifferentialEquiv R k C).symm

variable (K : Type u) [Field K] [Algebra A K] [Algebra k K] [IsScalarTower A k K]
local instance invariantDescendedCommRing :
    CommRing (DescendedCenterRing (A := A) R k K) := Ideal.Quotient.commRing _

/-- Ambient differentials restricted along the same contracted quotient's map. -/
def descendedDifferentialModule : Type u :=
  letI := (coordinates R (Descended.universalPoint (A := A) R k K)).toAlgebra
  DescendedCenterRing (A := A) R k K ⊗[R] Ω[R⁄A]

instance descendedDifferentialModuleAddCommGroup : AddCommGroup
    (descendedDifferentialModule (A := A) R k K) := by
  unfold descendedDifferentialModule
  infer_instance

instance descendedDifferentialModuleModule : _root_.Module
    (DescendedCenterRing (A := A) R k K) (descendedDifferentialModule (A := A) R k K) := by
  letI := (coordinates R (Descended.universalPoint (A := A) R k K)).toAlgebra
  dsimp only [descendedDifferentialModule]
  exact TensorProduct.leftModule (R := R)
    (R'' := DescendedCenterRing (A := A) R k K)
    (M := DescendedCenterRing (A := A) R k K) (N := Ω[R⁄A])

/-- Center restriction is free, derived from the group's invariant frame and residue scalars. -/
theorem descendedDifferential_free : _root_.Module.Free
    (DescendedCenterRing (A := A) R k K) (descendedDifferentialModule (A := A) R k K) := by
  let f := coordinates R (Descended.universalPoint (A := A) R k K)
  letI := f.toAlgebra
  letI : IsScalarTower A R (DescendedCenterRing (A := A) R k K) :=
    IsScalarTower.of_algHom f
  change _root_.Module.Free (DescendedCenterRing (A := A) R k K)
    (DescendedCenterRing (A := A) R k K ⊗[R] Ω[R⁄A])
  exact residueDifferential_free (A := A) R k (DescendedCenterRing (A := A) R k K)

/-- Finite type makes the free center restriction finitely generated. -/
theorem descendedDifferential_finite [Algebra.FiniteType A R] : _root_.Module.Finite
    (DescendedCenterRing (A := A) R k K) (descendedDifferentialModule (A := A) R k K) := by
  letI := (coordinates R (Descended.universalPoint (A := A) R k K)).toAlgebra
  dsimp only [descendedDifferentialModule]
  exact _root_.Module.Finite.base_change (R := R)
    (A := DescendedCenterRing (A := A) R k K) (M := Ω[R⁄A])

end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A : Type u} [CommRing A]

/-- The bundled affine group supplies its invariant differential frame. -/
def GroupAlgebra.invariantDifferentialEquiv (G : GroupAlgebra A) :
    Ω[G.carrier⁄A] ≃ₗ[G.carrier]
      G.carrier ⊗[A] identityDifferential (A := A) G.carrier :=
  AffineEtaleReduction.invariantDifferentialEquiv G.carrier

variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
    [Algebra k K] [IsScalarTower A k K]
local instance bundledDescendedCommRing (G : GroupAlgebra A) :
    CommRing (DescendedCenterRing (A := A) G.carrier k K) := Ideal.Quotient.commRing _

/-- The same bundled group's contracted center restriction is finite and free. -/
theorem GroupAlgebra.descendedDifferential_facts (G : GroupAlgebra A) :
    _root_.Module.Free (DescendedCenterRing (A := A) G.carrier k K)
      (descendedDifferentialModule (A := A) G.carrier k K) ∧
    _root_.Module.Finite (DescendedCenterRing (A := A) G.carrier k K)
      (descendedDifferentialModule (A := A) G.carrier k K) :=
  ⟨descendedDifferential_free G.carrier k K, descendedDifferential_finite G.carrier k K⟩

end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- Every same stage has the ambient-to-identity differential trivialization. -/
def geometricDilatationStage_invariantDifferentialEquiv (L : BasedLattice A F n)
    (D : DyadicBase A κ) (m : ℕ) :
    Ω[(L.geometricDilatationStage D m).carrier⁄A] ≃ₗ[(L.geometricDilatationStage D m).carrier]
      (L.geometricDilatationStage D m).carrier ⊗[A]
        AffineEtaleReduction.identityDifferential (A := A)
          (L.geometricDilatationStage D m).carrier :=
  (L.geometricDilatationStage D m).invariantDifferentialEquiv

/-- Scalars and stage groups derive finite free center restrictions at every stage. -/
theorem geometricDilatationStage_descendedDifferential_facts (L : BasedLattice A F n)
    (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    let C := AffineEtaleReduction.DescendedCenterRing (A := A) G.carrier κ (AlgebraicClosure κ)
    _root_.Module.Free C
      (AffineEtaleReduction.descendedDifferentialModule (A := A) G.carrier κ (AlgebraicClosure κ)) ∧
    _root_.Module.Finite C
      (AffineEtaleReduction.descendedDifferentialModule (A := A) G.carrier κ (AlgebraicClosure κ)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact (L.geometricDilatationStage D m).descendedDifferential_facts κ (AlgebraicClosure κ)

end LocalDensityMass.BasedLattice
