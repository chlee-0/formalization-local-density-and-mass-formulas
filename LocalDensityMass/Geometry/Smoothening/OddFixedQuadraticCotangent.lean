import LocalDensityMass.Geometry.Smoothening.OddFixedQuadraticTangent

noncomputable section
open scoped TensorProduct
open Module TrivSqZeroExt
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {A M : Type u} [Field A] [CharP A 2] [AddCommGroup M] [Module A M] [Module.Free A M]
  {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M) (r₀ : M)

/-- Full forward coordinate passed through the same fixed quotient. -/
def fixedForwardCoordinate (j k : Fin r) : FixedRadicalRing b Q r₀ :=
  fixedQuotient b Q r₀ (forwardCoordinate b Q j k)

/-- Only the fixed represented identity supplies the coordinate-ring action. -/
def fixedIdentityPointAlgebra (B : Type u) [CommRing B] [Algebra A B] : Algebra (FixedRadicalRing b Q r₀) B :=
  (fixedIdentityCoordinateMap (T := B) b Q r₀).toRingHom.toAlgebra

def fixedIdentityPointTower (B : Type u) [CommRing B] [Algebra A B] :
    letI := fixedIdentityPointAlgebra b Q r₀ B
    IsScalarTower A (FixedRadicalRing b Q r₀) B := by
  letI := fixedIdentityPointAlgebra b Q r₀ B
  exact IsScalarTower.of_algebraMap_eq fun a => (fixedIdentityCoordinateMap b Q r₀).commutes a |>.symm

variable {B : Type u} [CommRing B] [Algebra A B]

/-- Derivations of the same fixed quotient algebra retain all quadratic conditions AND N(r0)=0. -/
def fixedSquareZeroIdentityDerivationEquiv (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := fixedIdentityPointAlgebra b Q r₀ B
    letI := fixedIdentityPointTower b Q r₀ B
    Derivation A (FixedRadicalRing b Q r₀) I ≃ fixedSquareZeroTangent b Q r₀ I := by
  letI := fixedIdentityPointAlgebra b Q r₀ B
  letI := fixedIdentityPointTower b Q r₀ B
  have hc : IsScalarTower.toAlgHom A (FixedRadicalRing b Q r₀) (B ⧸ I) =
      (Ideal.Quotient.mkₐ A I).comp (fixedIdentityCoordinateMap b Q r₀) := by ext x; rfl
  let e : {f : FixedRadicalRing b Q r₀ →ₐ[A] B //
      (Ideal.Quotient.mkₐ A I).comp f = IsScalarTower.toAlgHom A (FixedRadicalRing b Q r₀) (B ⧸ I)} ≃
      {f : FixedRadicalRing b Q r₀ →ₐ[A] B // (Ideal.Quotient.mkₐ A I).comp f =
        (Ideal.Quotient.mkₐ A I).comp (fixedIdentityCoordinateMap b Q r₀)} :=
    { toFun := fun f => ⟨f.val, f.property.trans hc⟩
      invFun := fun f => ⟨f.val, f.property.trans hc.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ((derivationToSquareZeroEquivLift I hI).trans e).trans
    (fixedSquareZeroIdentityCounitEquiv b Q r₀ I hI).symm

/-- The entire represented identity has the forward coordinate. -/
theorem fixedIdentityCoordinateMap_forward (j k : Fin r) :
    fixedIdentityCoordinateMap (T := B) b Q r₀
      (fixedForwardCoordinate b Q r₀ j k) =
        (1 : Matrix (Fin r) (Fin r) B) j k := by
  have h := AlgHom.congr_fun (fixedIdentityCoordinateMap_comp (T := B) b Q r₀)
    (forwardCoordinate b Q j k)
  exact h.trans (identityCoordinateMap_forward b Q j k)

/-- The matrix coefficient is the derivation of the fixed-ring coordinate. -/
theorem fixedSquareZeroIdentityDerivationEquiv_apply (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := fixedIdentityPointAlgebra b Q r₀ B
    letI := fixedIdentityPointTower b Q r₀ B
    ∀ (d : Derivation A (FixedRadicalRing b Q r₀) I) (j k : Fin r),
      (fixedSquareZeroIdentityDerivationEquiv b Q r₀ I hI d).val j k =
        (d (fixedForwardCoordinate b Q r₀ j k) : B) := by
  letI := fixedIdentityPointAlgebra b Q r₀ B
  letI := fixedIdentityPointTower b Q r₀ B
  intro d j k
  change (liftOfDerivationToSquareZero I hI d)
    (fixedForwardCoordinate b Q r₀ j k) -
      (1 : Matrix (Fin r) (Fin r) B) j k = _
  rw [liftOfDerivationToSquareZero_apply]
  change (d (fixedForwardCoordinate b Q r₀ j k) : B) +
    fixedIdentityCoordinateMap b Q r₀ (fixedForwardCoordinate b Q r₀ j k) -
      (1 : Matrix (Fin r) (Fin r) B) j k = _
  rw [fixedIdentityCoordinateMap_forward, add_sub_cancel_right]

/-- Linearity follows from coordinate differentiation, not a supplied certificate. -/
def fixedSquareZeroIdentityDerivationLinearEquiv (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := fixedIdentityPointAlgebra b Q r₀ B
    letI := fixedIdentityPointTower b Q r₀ B
    Derivation A (FixedRadicalRing b Q r₀) I ≃ₗ[B] fixedSquareZeroTangent b Q r₀ I := by
  letI := fixedIdentityPointAlgebra b Q r₀ B
  letI := fixedIdentityPointTower b Q r₀ B
  refine { fixedSquareZeroIdentityDerivationEquiv b Q r₀ I hI with map_add' := ?_, map_smul' := ?_ }
  · intro d e
    apply Subtype.ext
    ext j k
    change (fixedSquareZeroIdentityDerivationEquiv b Q r₀ I hI (d+e)).val j k =
      (fixedSquareZeroIdentityDerivationEquiv b Q r₀ I hI d).val j k +
      (fixedSquareZeroIdentityDerivationEquiv b Q r₀ I hI e).val j k
    simp only [fixedSquareZeroIdentityDerivationEquiv_apply, Derivation.add_apply, Submodule.coe_add]
  · intro c d
    apply Subtype.ext
    ext j k
    change (fixedSquareZeroIdentityDerivationEquiv b Q r₀ I hI (c • d)).val j k =
      c * (fixedSquareZeroIdentityDerivationEquiv b Q r₀ I hI d).val j k
    simp only [fixedSquareZeroIdentityDerivationEquiv_apply, Derivation.smul_apply,
      Submodule.coe_smul_of_tower, smul_eq_mul]

/-- The pulled-back Kähler dual to the square-zero ideal. -/
def fixedSquareZeroIdentityCotangentLinearEquiv (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := fixedIdentityPointAlgebra b Q r₀ B
    letI := fixedIdentityPointTower b Q r₀ B
    ((B ⊗[FixedRadicalRing b Q r₀] Ω[FixedRadicalRing b Q r₀⁄A]) →ₗ[B] I) ≃ₗ[B]
      fixedSquareZeroTangent b Q r₀ I := by
  letI := fixedIdentityPointAlgebra b Q r₀ B
  letI := fixedIdentityPointTower b Q r₀ B
  let t : Ω[FixedRadicalRing b Q r₀⁄A] →ₗ[FixedRadicalRing b Q r₀] B ⊗[FixedRadicalRing b Q r₀] Ω[FixedRadicalRing b Q r₀⁄A] :=
    TensorProduct.mk (FixedRadicalRing b Q r₀) B Ω[FixedRadicalRing b Q r₀⁄A] 1
  let hbc := TensorProduct.isBaseChange (FixedRadicalRing b Q r₀) Ω[FixedRadicalRing b Q r₀⁄A] B
  let e : ((B ⊗[FixedRadicalRing b Q r₀] Ω[FixedRadicalRing b Q r₀⁄A]) →ₗ[B] I) ≃ₗ[B]
      (Ω[FixedRadicalRing b Q r₀⁄A] →ₗ[FixedRadicalRing b Q r₀] I) :=
    { toFun := fun f => (f.restrictScalars (FixedRadicalRing b Q r₀)).comp t
      invFun := hbc.lift
      left_inv := fun f => hbc.algHom_ext _ _ (fun ω => hbc.lift_eq _ ω)
      right_inv := hbc.lift_comp
      map_add' := fun _ _ => by ext ω; rfl
      map_smul' := fun _ _ => by ext ω; rfl }
  let v : (Ω[FixedRadicalRing b Q r₀⁄A] →ₗ[FixedRadicalRing b Q r₀] I) ≃ₗ[B] Derivation A (FixedRadicalRing b Q r₀) I :=
    { (KaehlerDifferential.linearMapEquivDerivation (M := I) A (FixedRadicalRing b Q r₀)).toEquiv with
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  exact (e.trans v).trans (fixedSquareZeroIdentityDerivationLinearEquiv b Q r₀ I hI)

variable {K : Type u} [CommRing K] [Algebra A K]

/-- The entire fixed quotient counit commutes with scalar maps. -/
theorem fixedIdentityCoordinateMap_natural {C : Type u} [CommRing C] [Algebra A C]
    (φ : B →ₐ[A] C) :
    φ.comp (fixedIdentityCoordinateMap (T := B) b Q r₀) =
      fixedIdentityCoordinateMap (T := C) b Q r₀ := by
  apply AlgHom.ext
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hB := AlgHom.congr_fun (fixedIdentityCoordinateMap_comp (T := B) b Q r₀) x
  have hC := AlgHom.congr_fun (fixedIdentityCoordinateMap_comp (T := C) b Q r₀) x
  simp only [AlgHom.comp_apply] at hB hC
  change φ (fixedIdentityCoordinateMap b Q r₀ (fixedQuotient b Q r₀ x)) =
    fixedIdentityCoordinateMap b Q r₀ (fixedQuotient b Q r₀ x)
  rw [hB,hC]
  exact AlgHom.congr_fun (identityCoordinateMap_natural b Q φ) x

/-- The same dual-number counit is the scalar inclusion of the K-counit. -/
theorem fixedIdentityCoordinateMap_dual (x : FixedRadicalRing b Q r₀) :
    fixedIdentityCoordinateMap (T := DualNumber K) b Q r₀ x =
      inl (fixedIdentityCoordinateMap (T := K) b Q r₀ x) :=
  by
  have h : (inlAlgHom A K K).comp (fixedIdentityCoordinateMap (T := K) b Q r₀) =
      fixedIdentityCoordinateMap (T := DualNumber K) b Q r₀ :=
    fixedIdentityCoordinateMap_natural (B := K) (C := DualNumber K) b Q r₀ (inlAlgHom A K K)
  exact (AlgHom.congr_fun h x).symm

/-- Epsilon coefficient extraction intertwines the counit actions. -/
def fixedDualIdealCounitEquiv :
    letI := fixedIdentityPointAlgebra b Q r₀ K
    letI := fixedIdentityPointAlgebra b Q r₀ (DualNumber K)
    letI : SMul (FixedRadicalRing b Q r₀) (DualNumber K) := Algebra.toSMul
    letI : Module (FixedRadicalRing b Q r₀) (DualNumber K) := Algebra.toModule
    DualNumberTangent.ideal K ≃ₗ[FixedRadicalRing b Q r₀] K := by
  letI := fixedIdentityPointAlgebra b Q r₀ K
  letI := fixedIdentityPointAlgebra b Q r₀ (DualNumber K)
  letI : SMul (FixedRadicalRing b Q r₀) (DualNumber K) := Algebra.toSMul
  letI : Module (FixedRadicalRing b Q r₀) (DualNumber K) := Algebra.toModule
  refine { (DualNumberTangent.idealLinearEquiv K).toEquiv with
    map_add' := fun _ _ => rfl
    map_smul' := ?_ }
  intro x y
  change (fixedIdentityCoordinateMap b Q r₀ x * y.val).snd = fixedIdentityCoordinateMap b Q r₀ x * y.val.snd
  rw [fixedIdentityCoordinateMap_dual]
  simp [DualNumber.snd_mul]

/-- Scalar-valued derivations transport through the counit-module isomorphism. -/
def fixedDualDerivationIdealEquiv :
    letI := fixedIdentityPointAlgebra b Q r₀ K
    letI := fixedIdentityPointTower b Q r₀ K
    letI := fixedIdentityPointAlgebra b Q r₀ (DualNumber K)
    letI : SMul (FixedRadicalRing b Q r₀) (DualNumber K) := Algebra.toSMul
    letI : Module (FixedRadicalRing b Q r₀) (DualNumber K) := Algebra.toModule
    letI := fixedIdentityPointTower b Q r₀ (DualNumber K)
    letI : IsScalarTower (FixedRadicalRing b Q r₀) K (DualNumber K) :=
      ⟨fun x c y => by
      change (fixedIdentityCoordinateMap b Q r₀ x * c) • y = fixedIdentityCoordinateMap b Q r₀ x * (c • y)
      rw [fixedIdentityCoordinateMap_dual, TrivSqZeroExt.inl_mul_eq_smul]
      exact mul_smul _ _ _⟩
    Derivation A (FixedRadicalRing b Q r₀) K ≃ₗ[K] Derivation A (FixedRadicalRing b Q r₀) (DualNumberTangent.ideal K) := by
  letI := fixedIdentityPointAlgebra b Q r₀ K
  letI := fixedIdentityPointTower b Q r₀ K
  letI := fixedIdentityPointAlgebra b Q r₀ (DualNumber K)
  letI : SMul (FixedRadicalRing b Q r₀) (DualNumber K) := Algebra.toSMul
  letI : Module (FixedRadicalRing b Q r₀) (DualNumber K) := Algebra.toModule
  letI := fixedIdentityPointTower b Q r₀ (DualNumber K)
  letI : IsScalarTower (FixedRadicalRing b Q r₀) K (DualNumber K) :=
    ⟨fun x c y => by
      change (fixedIdentityCoordinateMap b Q r₀ x * c) • y = fixedIdentityCoordinateMap b Q r₀ x * (c • y)
      rw [fixedIdentityCoordinateMap_dual, TrivSqZeroExt.inl_mul_eq_smul]
      exact mul_smul _ _ _⟩
  let e := (fixedDualIdealCounitEquiv (K := K) b Q r₀).symm.compDer (R := A)
  refine { e.toEquiv with map_add' := e.map_add, map_smul' := ?_ }
  intro c d
  apply Derivation.ext
  intro x
  change (DualNumberTangent.idealLinearEquiv K).symm (c • d x) =
    c • (DualNumberTangent.idealLinearEquiv K).symm (d x)
  exact (DualNumberTangent.idealLinearEquiv K).symm.map_smul c (d x)

/-- The scalar cotangent dual is the full quadratic epsilon tangent module.
All coefficient actions, tensor modules and every diagonal condition remain. -/
def fixedIdentityCotangentDualEpsilonEquiv :
    letI := fixedIdentityPointAlgebra b Q r₀ K
    letI := fixedIdentityPointTower b Q r₀ K
    ((K ⊗[FixedRadicalRing b Q r₀] Ω[FixedRadicalRing b Q r₀⁄A]) →ₗ[K] K) ≃ₗ[K]
      (fixedSquareZeroTangent b Q r₀ (DualNumberTangent.ideal K)).restrictScalars K := by
  letI := fixedIdentityPointAlgebra b Q r₀ K
  letI := fixedIdentityPointTower b Q r₀ K
  letI := fixedIdentityPointAlgebra b Q r₀ (DualNumber K)
  letI : SMul (FixedRadicalRing b Q r₀) (DualNumber K) := Algebra.toSMul
  letI : Module (FixedRadicalRing b Q r₀) (DualNumber K) := Algebra.toModule
  letI := fixedIdentityPointTower b Q r₀ (DualNumber K)
  letI : IsScalarTower (FixedRadicalRing b Q r₀) K (DualNumber K) :=
      ⟨fun x c y => by
      change (fixedIdentityCoordinateMap b Q r₀ x * c) • y = fixedIdentityCoordinateMap b Q r₀ x * (c • y)
      rw [fixedIdentityCoordinateMap_dual, TrivSqZeroExt.inl_mul_eq_smul]
      exact mul_smul _ _ _⟩
  let t : Ω[FixedRadicalRing b Q r₀⁄A] →ₗ[FixedRadicalRing b Q r₀] K ⊗[FixedRadicalRing b Q r₀] Ω[FixedRadicalRing b Q r₀⁄A] :=
    TensorProduct.mk (FixedRadicalRing b Q r₀) K Ω[FixedRadicalRing b Q r₀⁄A] 1
  let hbc := TensorProduct.isBaseChange (FixedRadicalRing b Q r₀) Ω[FixedRadicalRing b Q r₀⁄A] K
  let e : ((K ⊗[FixedRadicalRing b Q r₀] Ω[FixedRadicalRing b Q r₀⁄A]) →ₗ[K] K) ≃ₗ[K]
      (Ω[FixedRadicalRing b Q r₀⁄A] →ₗ[FixedRadicalRing b Q r₀] K) :=
    { toFun := fun f => (f.restrictScalars (FixedRadicalRing b Q r₀)).comp t
      invFun := hbc.lift
      left_inv := fun f => hbc.algHom_ext _ _ (fun ω => hbc.lift_eq _ ω)
      right_inv := hbc.lift_comp
      map_add' := fun _ _ => by ext ω; rfl
      map_smul' := fun _ _ => by ext ω; rfl }
  let v : (Ω[FixedRadicalRing b Q r₀⁄A] →ₗ[FixedRadicalRing b Q r₀] K) ≃ₗ[K] Derivation A (FixedRadicalRing b Q r₀) K :=
    { (KaehlerDifferential.linearMapEquivDerivation (M := K) A (FixedRadicalRing b Q r₀)).toEquiv with
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  exact (e.trans v).trans ((fixedDualDerivationIdealEquiv b Q r₀).trans
    ((fixedSquareZeroIdentityDerivationLinearEquiv b Q r₀ (DualNumberTangent.ideal K)
      (DualNumberTangent.ideal_square K)).restrictScalars K))
end LocalDensityMass.QuadraticOrthogonal
