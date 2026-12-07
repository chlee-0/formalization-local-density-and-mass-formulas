import LocalDensityMass.Geometry.Smoothening.OrthogonalTangentDerivations
import Mathlib.Algebra.DualNumber

/-! The identity cotangent dual and the Gram derivative kernel.
The dual-number ideal and every counit-induced scalar action are constructed.
No numerical rank, Krull dimension or alternate orthogonal model is supplied. -/
noncomputable section
open scoped TensorProduct
open TrivSqZeroExt
namespace LocalDensityMass.DualNumberTangent
/-- Scalar associativity for the existing algebra action and dual-number
multiplication. The componentwise tower instance cannot infer its self action. -/
instance algebraSelfTower (R K : Type*) [CommRing R] [CommRing K]
    [Algebra R (DualNumber K)] : IsScalarTower R (DualNumber K) (DualNumber K) :=
  ⟨fun r x y => by
    change (r • x) * y = r • (x * y)
    simp only [Algebra.smul_def]
    exact mul_assoc _ _ _⟩

variable (K : Type*) [CommRing K]

def ideal : Ideal (DualNumber K) := RingHom.ker (fstHom K K K).toRingHom

@[simp] theorem mem_ideal (x : DualNumber K) : x ∈ ideal K ↔ x.fst = 0 := Iff.rfl

/-- The kernel is actually square-zero, not merely nilpotent. -/
theorem ideal_square : ideal K ^ 2 = ⊥ := by
  apply le_antisymm _ bot_le
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro x hx y hy
  rw [Ideal.mem_bot]
  apply TrivSqZeroExt.ext
  · simp only [fst_mul, (mem_ideal K x).mp hx, zero_mul, fst_zero]
  · simp [DualNumber.snd_mul, (mem_ideal K x).mp hx, (mem_ideal K y).mp hy]

/-- The epsilon ideal is the scalar module via snd/inr. -/
def idealLinearEquiv : ideal K ≃ₗ[K] K where
  toFun x := x.val.snd
  invFun a := ⟨inr a, by simp⟩
  left_inv x := by
    apply Subtype.ext
    apply TrivSqZeroExt.ext
    · exact ((mem_ideal K x.val).mp x.property).symm
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end LocalDensityMass.DualNumberTangent

namespace LocalDensityMass.NaiveOrthogonal
variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)

/-- The whole identity map is natural in the receiving algebra. -/
theorem identityCoordinateMap_natural {B C : Type*} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (f : B →ₐ[A] C) :
    f.comp (identityCoordinateMap H B) = identityCoordinateMap H C := by
  change f.comp (lift H (1 : Point H B)) = lift H (1 : Point H C)
  rw [lift_natural]
  exact congrArg (lift H) ((Point.mapHom H f).map_one)

/-- The dual-number counit is the pure scalar inclusion of the same
K-valued counit. -/
theorem identityCoordinateMap_dual (r : Ring H) :
    identityCoordinateMap H (DualNumber K) r = inl (identityCoordinateMap H K r) :=
  (AlgHom.congr_fun (identityCoordinateMap_natural H (inlAlgHom A K K)) r).symm

/-- Snd intertwines the coordinate-ring actions on the ideal and K. -/
def dualIdealCounitEquiv :
    letI := identityPointAlgebra H K
    letI := identityPointAlgebra H (DualNumber K)
    letI : SMul (Ring H) (DualNumber K) := Algebra.toSMul
    letI : Module (Ring H) (DualNumber K) := Algebra.toModule
    DualNumberTangent.ideal K ≃ₗ[Ring H] K := by
  letI := identityPointAlgebra H K
  letI := identityPointAlgebra H (DualNumber K)
  letI : SMul (Ring H) (DualNumber K) := Algebra.toSMul
  letI : Module (Ring H) (DualNumber K) := Algebra.toModule
  refine { (DualNumberTangent.idealLinearEquiv K).toEquiv with
    map_add' := fun _ _ => rfl
    map_smul' := ?_ }
  intro r x
  change (identityCoordinateMap H (DualNumber K) r * x.val).snd =
    identityCoordinateMap H K r * x.val.snd
  rw [identityCoordinateMap_dual]
  simp [DualNumber.snd_mul]

/-- Transport of derivations uses the proved counit-module equivalence.
The resulting map is K-linear, in addition to its Ring H linearity. -/
def dualDerivationIdealEquiv :
    letI := identityPointAlgebra H K
    letI := identityPointTower H K
    letI := identityPointAlgebra H (DualNumber K)
    letI : SMul (Ring H) (DualNumber K) := Algebra.toSMul
    letI : Module (Ring H) (DualNumber K) := Algebra.toModule
    letI := identityPointTower H (DualNumber K)
    letI : IsScalarTower (Ring H) K (DualNumber K) :=
      ⟨fun r c x => by
      change (identityCoordinateMap H K r * c) • x =
        identityCoordinateMap H (DualNumber K) r * (c • x)
      rw [identityCoordinateMap_dual, TrivSqZeroExt.inl_mul_eq_smul]
      exact mul_smul _ _ _⟩
    Derivation A (Ring H) K ≃ₗ[K] Derivation A (Ring H) (DualNumberTangent.ideal K) := by
  letI := identityPointAlgebra H K
  letI := identityPointTower H K
  letI := identityPointAlgebra H (DualNumber K)
  letI : SMul (Ring H) (DualNumber K) := Algebra.toSMul
  letI : Module (Ring H) (DualNumber K) := Algebra.toModule
  letI := identityPointTower H (DualNumber K)
  letI : IsScalarTower (Ring H) K (DualNumber K) :=
    ⟨fun r c x => by
      change (identityCoordinateMap H K r * c) • x =
        identityCoordinateMap H (DualNumber K) r * (c • x)
      rw [identityCoordinateMap_dual, TrivSqZeroExt.inl_mul_eq_smul]
      exact mul_smul _ _ _⟩
  let e := (dualIdealCounitEquiv (K := K) H).symm.compDer (R := A)
  refine { e.toEquiv with map_add' := e.map_add, map_smul' := ?_ }
  intro c d
  apply Derivation.ext
  intro r
  change (DualNumberTangent.idealLinearEquiv K).symm (c • d r) =
    c • (DualNumberTangent.idealLinearEquiv K).symm (d r)
  exact (DualNumberTangent.idealLinearEquiv K).symm.map_smul c (d r)

/-- Taking epsilon coefficients commutes with the same full Gram derivative. -/
theorem dualGramDerivative_snd (N : Matrix (Fin n) (Fin n) (DualNumber K)) :
    (identityGramDerivative (H.map (algebraMap A (DualNumber K))) N).map snd =
      identityGramDerivative (H.map (algebraMap A K)) (N.map snd) := by
  ext i j
  simp [identityGramDerivative, Matrix.mul_apply, TrivSqZeroExt.snd_sum,
    DualNumber.snd_mul, TrivSqZeroExt.algebraMap_eq_inl']

/-- The epsilon inclusion commutes with the full derivative as well. -/
theorem dualGramDerivative_inr (N : Matrix (Fin n) (Fin n) K) :
    identityGramDerivative (H.map (algebraMap A (DualNumber K))) (N.map inr) =
      (identityGramDerivative (H.map (algebraMap A K)) N).map inr := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · simp [identityGramDerivative, Matrix.mul_apply, TrivSqZeroExt.fst_sum,
      TrivSqZeroExt.algebraMap_eq_inl']
  · have h := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j)
      (dualGramDerivative_snd H (N.map inr))
    have he : (N.map (inr : K → DualNumber K)).map snd = N := by
      ext i j
      simp
    rw [he] at h
    simpa only [Matrix.map_apply, snd_inr] using h

/-- The ideal-valued tangent module over dual numbers is the ordinary
kernel over K. All matrix entries and Gram coefficients are retained. -/
def dualTangentKernelEquiv :
    (squareZeroIdentityTangentSubmodule H (DualNumberTangent.ideal K)).restrictScalars K ≃ₗ[K]
      LinearMap.ker (identityGramDerivativeLinear (H.map (algebraMap A K))) where
  toFun N := ⟨N.val.map snd, by
    change identityGramDerivative (H.map (algebraMap A K)) (N.val.map snd) = 0
    rw [← dualGramDerivative_snd H N.val, N.property.2]
    rfl⟩
  invFun N := ⟨N.val.map inr, by
    refine ⟨fun i j => ?_, ?_⟩
    · exact (DualNumberTangent.mem_ideal K _).mpr rfl
    · rw [dualGramDerivative_inr]
      change (identityGramDerivativeLinear (H.map (algebraMap A K)) N.val).map inr = 0
      rw [N.property]
      apply Matrix.ext
      intro i j
      change (inr (0 : K) : DualNumber K) = 0
      exact inr_zero K⟩
  left_inv N := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · exact ((DualNumberTangent.mem_ideal K _).mp (N.property.1 i j)).symm
    · rfl
  right_inv N := by
    apply Subtype.ext
    ext i j
    simp
  map_add' N M := by apply Subtype.ext; rfl
  map_smul' c N := by apply Subtype.ext; rfl

/-- Field/scalar-valued derivations of the coordinate algebra are
linearly the kernel of its full Gram derivative. -/
def identityDerivationKernelLinearEquiv :
    letI := identityPointAlgebra H K
    letI := identityPointTower H K
    Derivation A (Ring H) K ≃ₗ[K]
      LinearMap.ker (identityGramDerivativeLinear (H.map (algebraMap A K))) := by
  letI := identityPointAlgebra H K
  letI := identityPointTower H K
  letI := identityPointAlgebra H (DualNumber K)
  letI : SMul (Ring H) (DualNumber K) := Algebra.toSMul
  letI : Module (Ring H) (DualNumber K) := Algebra.toModule
  letI := identityPointTower H (DualNumber K)
  letI : IsScalarTower (Ring H) K (DualNumber K) :=
    ⟨fun r c x => by
      change (identityCoordinateMap H K r * c) • x =
        identityCoordinateMap H (DualNumber K) r * (c • x)
      rw [identityCoordinateMap_dual, TrivSqZeroExt.inl_mul_eq_smul]
      exact mul_smul _ _ _⟩
  exact (dualDerivationIdealEquiv H).trans
    ((squareZeroIdentityDerivationLinearEquiv H (DualNumberTangent.ideal K)
      (DualNumberTangent.ideal_square K)).restrictScalars K) |>.trans (dualTangentKernelEquiv H)

/-- The generic identity cotangent dual, built from the integral-coordinate algebra, is the Gram kernel. No dimension equality is assumed. -/
def identityCotangentDualKernelEquiv :
    letI := identityPointAlgebra H K
    letI := identityPointTower H K
    ((K ⊗[Ring H] Ω[Ring H⁄A]) →ₗ[K] K) ≃ₗ[K]
      LinearMap.ker (identityGramDerivativeLinear (H.map (algebraMap A K))) := by
  letI := identityPointAlgebra H K
  letI := identityPointTower H K
  let u : Ω[Ring H⁄A] →ₗ[Ring H] K ⊗[Ring H] Ω[Ring H⁄A] :=
    TensorProduct.mk (Ring H) K Ω[Ring H⁄A] 1
  let hbc := TensorProduct.isBaseChange (Ring H) Ω[Ring H⁄A] K
  let e : ((K ⊗[Ring H] Ω[Ring H⁄A]) →ₗ[K] K) ≃ₗ[K]
      (Ω[Ring H⁄A] →ₗ[Ring H] K) :=
    { toFun := fun f => (f.restrictScalars (Ring H)).comp u
      invFun := hbc.lift
      left_inv := fun f => hbc.algHom_ext _ _ (fun ω => hbc.lift_eq _ ω)
      right_inv := hbc.lift_comp
      map_add' := fun _ _ => by ext ω; rfl
      map_smul' := fun _ _ => by ext ω; rfl }
  let v : (Ω[Ring H⁄A] →ₗ[Ring H] K) ≃ₗ[K] Derivation A (Ring H) K :=
    { (KaehlerDifferential.linearMapEquivDerivation (M := K) A (Ring H)).toEquiv with
      map_add' := fun _ _ => by ext r; rfl
      map_smul' := fun _ _ => by ext r; rfl }
  exact (e.trans v).trans (identityDerivationKernelLinearEquiv H)
end LocalDensityMass.NaiveOrthogonal
