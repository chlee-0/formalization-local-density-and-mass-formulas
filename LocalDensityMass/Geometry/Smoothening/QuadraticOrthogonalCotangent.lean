import LocalDensityMass.Geometry.Smoothening.QuadraticOrthogonalTangent
import LocalDensityMass.Geometry.Smoothening.OrthogonalDualNumberTangent

/-! The full quadratic cotangent dual as the epsilon-ideal
quadratic tangent module. All coordinate actions come from the counit.
This is not a reduced-target rank or dimension theorem. -/
noncomputable section
open scoped TensorProduct
open Module TrivSqZeroExt
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
  {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M)

/-- Forward polynomial coordinate, typed in the same full quotient. -/
def forwardCoordinate (j k : Fin r) : Ring b Q :=
  Ideal.Quotient.mk _ (MvPolynomial.X (false,j,k))

/-- Only the represented identity supplies the coordinate-ring action. -/
def identityPointAlgebra (B : Type u) [CommRing B] [Algebra A B] : Algebra (Ring b Q) B :=
  (identityCoordinateMap (B := B) b Q).toRingHom.toAlgebra

def identityPointTower (B : Type u) [CommRing B] [Algebra A B] :
    letI := identityPointAlgebra b Q B
    IsScalarTower A (Ring b Q) B := by
  letI := identityPointAlgebra b Q B
  exact IsScalarTower.of_algebraMap_eq fun a => (identityCoordinateMap b Q).commutes a |>.symm

variable {B : Type u} [CommRing B] [Algebra A B]

/-- Derivations of the same full quotient algebra are quadratic tangent vectors. -/
def squareZeroIdentityDerivationEquiv (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := identityPointAlgebra b Q B
    letI := identityPointTower b Q B
    Derivation A (Ring b Q) I ≃ SquareZeroIdentityTangent b Q I := by
  letI := identityPointAlgebra b Q B
  letI := identityPointTower b Q B
  have hc : IsScalarTower.toAlgHom A (Ring b Q) (B ⧸ I) =
      (Ideal.Quotient.mkₐ A I).comp (identityCoordinateMap b Q) := by ext x; rfl
  let e : {f : Ring b Q →ₐ[A] B //
      (Ideal.Quotient.mkₐ A I).comp f = IsScalarTower.toAlgHom A (Ring b Q) (B ⧸ I)} ≃
      {f : Ring b Q →ₐ[A] B // (Ideal.Quotient.mkₐ A I).comp f =
        (Ideal.Quotient.mkₐ A I).comp (identityCoordinateMap b Q)} :=
    { toFun := fun f => ⟨f.val, f.property.trans hc⟩
      invFun := fun f => ⟨f.val, f.property.trans hc.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ((derivationToSquareZeroEquivLift I hI).trans e).trans
    (squareZeroIdentityCounitEquiv b Q I hI).symm

/-- The entire represented identity has the forward coordinate. -/
theorem identityCoordinateMap_forward (j k : Fin r) :
    identityCoordinateMap (B := B) b Q
      (forwardCoordinate b Q j k) =
        (1 : Matrix (Fin r) (Fin r) B) j k := by
  exact congrArg (fun g : pointGroup b Q B => g.val.matrix j k)
    ((represented b Q).apply_symm_apply 1)

/-- The matrix coefficient is the derivation of the full-ring coordinate. -/
theorem squareZeroIdentityDerivationEquiv_apply (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := identityPointAlgebra b Q B
    letI := identityPointTower b Q B
    ∀ (d : Derivation A (Ring b Q) I) (j k : Fin r),
      (squareZeroIdentityDerivationEquiv b Q I hI d).val j k =
        (d (forwardCoordinate b Q j k) : B) := by
  letI := identityPointAlgebra b Q B
  letI := identityPointTower b Q B
  intro d j k
  change (liftOfDerivationToSquareZero I hI d)
    (forwardCoordinate b Q j k) -
      (1 : Matrix (Fin r) (Fin r) B) j k = _
  rw [liftOfDerivationToSquareZero_apply]
  change (d (forwardCoordinate b Q j k) : B) +
    identityCoordinateMap b Q (forwardCoordinate b Q j k) -
      (1 : Matrix (Fin r) (Fin r) B) j k = _
  rw [identityCoordinateMap_forward, add_sub_cancel_right]

/-- The same ideal-valued full quadratic conditions form a B-submodule. -/
def squareZeroIdentityTangentSubmodule (I : Ideal B) :
    Submodule B (Matrix (Fin r) (Fin r) B) where
  carrier := {N | (∀ j k, N j k ∈ I) ∧
    ∀ x : B ⊗[A] M, (ScalarExtension.quadratic (T := B) Q).polarBilin x
      (Matrix.toLin (b.baseChange B) (b.baseChange B) N x) = 0}
  zero_mem' := ⟨fun _ _ => I.zero_mem, by simp⟩
  add_mem' := by
    intro N P hN hP
    refine ⟨fun j k => I.add_mem (hN.1 j k) (hP.1 j k), ?_⟩
    intro x
    simpa only [map_add, LinearMap.add_apply, Pi.add_apply, hN.2 x, hP.2 x, add_zero]
      using congrFun ((identityQuadraticDerivativeLinear (b.baseChange B)
        (ScalarExtension.quadratic (T := B) Q)).map_add N P) x
  smul_mem' := by
    intro c N hN
    refine ⟨fun j k => I.mul_mem_left c (hN.1 j k), ?_⟩
    intro x
    simp only [map_smul, LinearMap.smul_apply, hN.2 x, smul_zero]

/-- Linearity follows from coordinate differentiation, not a supplied certificate. -/
def squareZeroIdentityDerivationLinearEquiv (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := identityPointAlgebra b Q B
    letI := identityPointTower b Q B
    Derivation A (Ring b Q) I ≃ₗ[B] squareZeroIdentityTangentSubmodule b Q I := by
  letI := identityPointAlgebra b Q B
  letI := identityPointTower b Q B
  refine { squareZeroIdentityDerivationEquiv b Q I hI with map_add' := ?_, map_smul' := ?_ }
  · intro d e
    apply Subtype.ext
    ext j k
    change (squareZeroIdentityDerivationEquiv b Q I hI (d+e)).val j k =
      (squareZeroIdentityDerivationEquiv b Q I hI d).val j k +
      (squareZeroIdentityDerivationEquiv b Q I hI e).val j k
    simp only [squareZeroIdentityDerivationEquiv_apply, Derivation.add_apply, Submodule.coe_add]
  · intro c d
    apply Subtype.ext
    ext j k
    change (squareZeroIdentityDerivationEquiv b Q I hI (c • d)).val j k =
      c * (squareZeroIdentityDerivationEquiv b Q I hI d).val j k
    simp only [squareZeroIdentityDerivationEquiv_apply, Derivation.smul_apply,
      Submodule.coe_smul_of_tower, smul_eq_mul]

/-- The pulled-back Kähler dual to the square-zero ideal. -/
def squareZeroIdentityCotangentLinearEquiv (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := identityPointAlgebra b Q B
    letI := identityPointTower b Q B
    ((B ⊗[Ring b Q] Ω[Ring b Q⁄A]) →ₗ[B] I) ≃ₗ[B]
      squareZeroIdentityTangentSubmodule b Q I := by
  letI := identityPointAlgebra b Q B
  letI := identityPointTower b Q B
  let t : Ω[Ring b Q⁄A] →ₗ[Ring b Q] B ⊗[Ring b Q] Ω[Ring b Q⁄A] :=
    TensorProduct.mk (Ring b Q) B Ω[Ring b Q⁄A] 1
  let hbc := TensorProduct.isBaseChange (Ring b Q) Ω[Ring b Q⁄A] B
  let e : ((B ⊗[Ring b Q] Ω[Ring b Q⁄A]) →ₗ[B] I) ≃ₗ[B]
      (Ω[Ring b Q⁄A] →ₗ[Ring b Q] I) :=
    { toFun := fun f => (f.restrictScalars (Ring b Q)).comp t
      invFun := hbc.lift
      left_inv := fun f => hbc.algHom_ext _ _ (fun ω => hbc.lift_eq _ ω)
      right_inv := hbc.lift_comp
      map_add' := fun _ _ => by ext ω; rfl
      map_smul' := fun _ _ => by ext ω; rfl }
  let v : (Ω[Ring b Q⁄A] →ₗ[Ring b Q] I) ≃ₗ[B] Derivation A (Ring b Q) I :=
    { (KaehlerDifferential.linearMapEquivDerivation (M := I) A (Ring b Q)).toEquiv with
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  exact (e.trans v).trans (squareZeroIdentityDerivationLinearEquiv b Q I hI)

variable {K : Type u} [CommRing K] [Algebra A K]

/-- The same dual-number counit is the scalar inclusion of the K-counit. -/
theorem identityCoordinateMap_dual (x : Ring b Q) :
    identityCoordinateMap (B := DualNumber K) b Q x =
      inl (identityCoordinateMap (B := K) b Q x) :=
  by
  have h : (inlAlgHom A K K).comp (identityCoordinateMap (B := K) b Q) =
      identityCoordinateMap (B := DualNumber K) b Q :=
    identityCoordinateMap_natural (B := K) (C := DualNumber K) b Q (inlAlgHom A K K)
  exact (AlgHom.congr_fun h x).symm

/-- Epsilon coefficient extraction intertwines the counit actions. -/
def dualIdealCounitEquiv :
    letI := identityPointAlgebra b Q K
    letI := identityPointAlgebra b Q (DualNumber K)
    letI : SMul (Ring b Q) (DualNumber K) := Algebra.toSMul
    letI : Module (Ring b Q) (DualNumber K) := Algebra.toModule
    DualNumberTangent.ideal K ≃ₗ[Ring b Q] K := by
  letI := identityPointAlgebra b Q K
  letI := identityPointAlgebra b Q (DualNumber K)
  letI : SMul (Ring b Q) (DualNumber K) := Algebra.toSMul
  letI : Module (Ring b Q) (DualNumber K) := Algebra.toModule
  refine { (DualNumberTangent.idealLinearEquiv K).toEquiv with
    map_add' := fun _ _ => rfl
    map_smul' := ?_ }
  intro x y
  change (identityCoordinateMap b Q x * y.val).snd = identityCoordinateMap b Q x * y.val.snd
  rw [identityCoordinateMap_dual]
  simp [DualNumber.snd_mul]

/-- Scalar-valued derivations transport through the counit-module isomorphism. -/
def dualDerivationIdealEquiv :
    letI := identityPointAlgebra b Q K
    letI := identityPointTower b Q K
    letI := identityPointAlgebra b Q (DualNumber K)
    letI : SMul (Ring b Q) (DualNumber K) := Algebra.toSMul
    letI : Module (Ring b Q) (DualNumber K) := Algebra.toModule
    letI := identityPointTower b Q (DualNumber K)
    letI : IsScalarTower (Ring b Q) K (DualNumber K) :=
      ⟨fun x c y => by
      change (identityCoordinateMap b Q x * c) • y = identityCoordinateMap b Q x * (c • y)
      rw [identityCoordinateMap_dual, TrivSqZeroExt.inl_mul_eq_smul]
      exact mul_smul _ _ _⟩
    Derivation A (Ring b Q) K ≃ₗ[K] Derivation A (Ring b Q) (DualNumberTangent.ideal K) := by
  letI := identityPointAlgebra b Q K
  letI := identityPointTower b Q K
  letI := identityPointAlgebra b Q (DualNumber K)
  letI : SMul (Ring b Q) (DualNumber K) := Algebra.toSMul
  letI : Module (Ring b Q) (DualNumber K) := Algebra.toModule
  letI := identityPointTower b Q (DualNumber K)
  letI : IsScalarTower (Ring b Q) K (DualNumber K) :=
    ⟨fun x c y => by
      change (identityCoordinateMap b Q x * c) • y = identityCoordinateMap b Q x * (c • y)
      rw [identityCoordinateMap_dual, TrivSqZeroExt.inl_mul_eq_smul]
      exact mul_smul _ _ _⟩
  let e := (dualIdealCounitEquiv (K := K) b Q).symm.compDer (R := A)
  refine { e.toEquiv with map_add' := e.map_add, map_smul' := ?_ }
  intro c d
  apply Derivation.ext
  intro x
  change (DualNumberTangent.idealLinearEquiv K).symm (c • d x) =
    c • (DualNumberTangent.idealLinearEquiv K).symm (d x)
  exact (DualNumberTangent.idealLinearEquiv K).symm.map_smul c (d x)

/-- The scalar cotangent dual is the full quadratic epsilon tangent module.
All coefficient actions, tensor modules and every diagonal condition remain. -/
def identityCotangentDualEpsilonEquiv :
    letI := identityPointAlgebra b Q K
    letI := identityPointTower b Q K
    ((K ⊗[Ring b Q] Ω[Ring b Q⁄A]) →ₗ[K] K) ≃ₗ[K]
      (squareZeroIdentityTangentSubmodule b Q (DualNumberTangent.ideal K)).restrictScalars K := by
  letI := identityPointAlgebra b Q K
  letI := identityPointTower b Q K
  letI := identityPointAlgebra b Q (DualNumber K)
  letI : SMul (Ring b Q) (DualNumber K) := Algebra.toSMul
  letI : Module (Ring b Q) (DualNumber K) := Algebra.toModule
  letI := identityPointTower b Q (DualNumber K)
  letI : IsScalarTower (Ring b Q) K (DualNumber K) :=
      ⟨fun x c y => by
      change (identityCoordinateMap b Q x * c) • y = identityCoordinateMap b Q x * (c • y)
      rw [identityCoordinateMap_dual, TrivSqZeroExt.inl_mul_eq_smul]
      exact mul_smul _ _ _⟩
  let t : Ω[Ring b Q⁄A] →ₗ[Ring b Q] K ⊗[Ring b Q] Ω[Ring b Q⁄A] :=
    TensorProduct.mk (Ring b Q) K Ω[Ring b Q⁄A] 1
  let hbc := TensorProduct.isBaseChange (Ring b Q) Ω[Ring b Q⁄A] K
  let e : ((K ⊗[Ring b Q] Ω[Ring b Q⁄A]) →ₗ[K] K) ≃ₗ[K]
      (Ω[Ring b Q⁄A] →ₗ[Ring b Q] K) :=
    { toFun := fun f => (f.restrictScalars (Ring b Q)).comp t
      invFun := hbc.lift
      left_inv := fun f => hbc.algHom_ext _ _ (fun ω => hbc.lift_eq _ ω)
      right_inv := hbc.lift_comp
      map_add' := fun _ _ => by ext ω; rfl
      map_smul' := fun _ _ => by ext ω; rfl }
  let v : (Ω[Ring b Q⁄A] →ₗ[Ring b Q] K) ≃ₗ[K] Derivation A (Ring b Q) K :=
    { (KaehlerDifferential.linearMapEquivDerivation (M := K) A (Ring b Q)).toEquiv with
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  exact (e.trans v).trans ((dualDerivationIdealEquiv b Q).trans
    ((squareZeroIdentityDerivationLinearEquiv b Q (DualNumberTangent.ideal K)
      (DualNumberTangent.ideal_square K)).restrictScalars K))
end LocalDensityMass.QuadraticOrthogonal
