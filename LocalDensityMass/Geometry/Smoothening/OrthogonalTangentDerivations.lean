import LocalDensityMass.Geometry.Smoothening.OrthogonalTangent
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import Mathlib.RingTheory.Kaehler.Basic

/-! For the generic dimension calculation, replace the forward-matrix reduction
criterion by the whole counit equation, then construct its derivations.
The coordinate action on the target is explicitly the identity point. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

/-- The represented identity point, with every coordinate retained. -/
def identityCoordinateMap (H : Matrix (Fin n) (Fin n) A) (B : Type*)
    [CommRing B] [Algebra A B] : Ring H →ₐ[A] B := lift H (1 : Point H B)

/-- This is the scalar extension of the identity counit. -/
theorem identityCoordinateMap_eq_counit (H : Matrix (Fin n) (Fin n) A) :
    identityCoordinateMap H B =
      (Algebra.ofId A B).comp (lift H (1 : Point H A)) := by
  rw [lift_natural]
  change lift H (1 : Point H B) = lift H ((Point.mapHom H (Algebra.ofId A B)) 1)
  rw [map_one]

/-- Reduction of the forward matrix forces the entire counit equation,
including the inverse coordinates. No square-zero assumption is needed. -/
theorem identityReduction_iff_counit (H : Matrix (Fin n) (Fin n) A)
    (I : Ideal B) (f : Ring H →ₐ[A] B) :
    (represented H f).matrix.map (Ideal.Quotient.mk I) = 1 ↔
      (Ideal.Quotient.mkₐ A I).comp f =
        (Ideal.Quotient.mkₐ A I).comp (identityCoordinateMap H B) := by
  have hu : represented H ((Ideal.Quotient.mkₐ A I).comp (identityCoordinateMap H B)) =
      (1 : Point H (B ⧸ I)) := by
    rw [represented_natural]
    change (Point.mapHom H (Ideal.Quotient.mkₐ A I))
      (represented H (lift H (1 : Point H B))) = 1
    rw [represented_lift, map_one]
  constructor
  · intro h
    apply (represented H).injective
    rw [hu, represented_natural]
    apply Point.ext
    · exact h
    · have hi := ((represented H f).map H (Ideal.Quotient.mkₐ A I)).inverse_mul
      change ((represented H f).map H (Ideal.Quotient.mkₐ A I)).matrix = 1 at h
      rw [h, Matrix.mul_one] at hi
      exact hi
  · intro h
    have hx := congrArg (represented H) h
    rw [hu, represented_natural] at hx
    exact congrArg Point.matrix hx

/-- The ONLY coordinate-algebra action used below is induced by the same
identity map, not a supplied scalar or tangent certificate. -/
def identityPointAlgebra (H : Matrix (Fin n) (Fin n) A) (B : Type*)
    [CommRing B] [Algebra A B] : Algebra (Ring H) B :=
  (identityCoordinateMap H B).toRingHom.toAlgebra

def identityPointTower (H : Matrix (Fin n) (Fin n) A) (B : Type*)
    [CommRing B] [Algebra A B] :
    letI := identityPointAlgebra H B
    IsScalarTower A (Ring H) B := by
  letI := identityPointAlgebra H B
  exact IsScalarTower.of_algebraMap_eq fun a => (identityCoordinateMap H B).commutes a |>.symm

/-- The whole counit lift/derivation correspondence for the quotient.
This equivalence is not used as a dimension or cotangent-rank certificate. -/
def squareZeroIdentityDerivationEquiv (H : Matrix (Fin n) (Fin n) A)
    (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := identityPointAlgebra H B
    letI := identityPointTower H B
    Derivation A (Ring H) I ≃ SquareZeroIdentityTangent H I := by
  letI := identityPointAlgebra H B
  letI := identityPointTower H B
  have hc : IsScalarTower.toAlgHom A (Ring H) (B ⧸ I) =
      (Ideal.Quotient.mkₐ A I).comp (identityCoordinateMap H B) := by
    ext r
    rfl
  let e : {f : Ring H →ₐ[A] B //
      (Ideal.Quotient.mkₐ A I).comp f = IsScalarTower.toAlgHom A (Ring H) (B ⧸ I)} ≃
      {f : Ring H →ₐ[A] B // (represented H f).matrix.map (Ideal.Quotient.mk I) = 1} :=
    { toFun := fun f => ⟨f.val, (identityReduction_iff_counit H I f.val).mpr (f.property.trans hc)⟩
      invFun := fun f => ⟨f.val, ((identityReduction_iff_counit H I f.val).mp f.property).trans hc.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ((derivationToSquareZeroEquivLift I hI).trans e).trans
    (squareZeroIdentityCoordinateEquiv H I hI).symm

/-- The tangent coefficient is the derivation of the literal forward
polynomial coordinate, not a separately supplied linearization map. -/
theorem squareZeroIdentityDerivationEquiv_apply (H : Matrix (Fin n) (Fin n) A)
    (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := identityPointAlgebra H B
    letI := identityPointTower H B
    ∀ (d : Derivation A (Ring H) I) (j k : Fin n),
      (squareZeroIdentityDerivationEquiv H I hI d).val j k =
        (d (Ideal.Quotient.mk _ (MvPolynomial.X (false,j,k))) : B) := by
  letI := identityPointAlgebra H B
  letI := identityPointTower H B
  intro d j k
  change ((liftOfDerivationToSquareZero I hI d)
    (Ideal.Quotient.mk _ (MvPolynomial.X (false,j,k)))) -
      (1 : Matrix (Fin n) (Fin n) B) j k = _
  rw [liftOfDerivationToSquareZero_apply]
  change (d (Ideal.Quotient.mk _ (MvPolynomial.X (false,j,k))) : B) +
    identityCoordinateMap H B (Ideal.Quotient.mk _ (MvPolynomial.X (false,j,k))) -
      (1 : Matrix (Fin n) (Fin n) B) j k = _
  simp only [identityCoordinateMap, lift_forward, Point.one_matrix, add_sub_cancel_right]

/-- The ideal-valued tangent conditions form a B-submodule. -/
def squareZeroIdentityTangentSubmodule (H : Matrix (Fin n) (Fin n) A) (I : Ideal B) :
    Submodule B (Matrix (Fin n) (Fin n) B) where
  carrier := {N | (∀ j k, N j k ∈ I) ∧ identityGramDerivative (H.map (algebraMap A B)) N = 0}
  zero_mem' := ⟨fun _ _ => I.zero_mem, by simp [identityGramDerivative]⟩
  add_mem' := by
    intro N M hN hM
    refine ⟨fun j k => I.add_mem (hN.1 j k) (hM.1 j k), ?_⟩
    exact (identityGramDerivativeLinear (H.map (algebraMap A B))).map_add N M |>.trans
      (by
        change identityGramDerivative (H.map (algebraMap A B)) N +
          identityGramDerivative (H.map (algebraMap A B)) M = 0
        rw [hN.2, hM.2, add_zero])
  smul_mem' := by
    intro c N hN
    refine ⟨fun j k => I.mul_mem_left c (hN.1 j k), ?_⟩
    exact (identityGramDerivativeLinear (H.map (algebraMap A B))).map_smul c N |>.trans
      (by
        change c • identityGramDerivative (H.map (algebraMap A B)) N = 0
        rw [hN.2, smul_zero])

/-- The derivation/tangent equivalence is B-linear for the counit-induced action. No linearity or dimension hypothesis is supplied. -/
def squareZeroIdentityDerivationLinearEquiv (H : Matrix (Fin n) (Fin n) A)
    (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := identityPointAlgebra H B
    letI := identityPointTower H B
    Derivation A (Ring H) I ≃ₗ[B] squareZeroIdentityTangentSubmodule H I := by
  letI := identityPointAlgebra H B
  letI := identityPointTower H B
  refine { squareZeroIdentityDerivationEquiv H I hI with map_add' := ?_, map_smul' := ?_ }
  · intro d e
    apply Subtype.ext
    ext j k
    change (squareZeroIdentityDerivationEquiv H I hI (d+e)).val j k =
      (squareZeroIdentityDerivationEquiv H I hI d).val j k +
      (squareZeroIdentityDerivationEquiv H I hI e).val j k
    simp only [squareZeroIdentityDerivationEquiv_apply, Derivation.add_apply, Submodule.coe_add]
  · intro c d
    apply Subtype.ext
    ext j k
    change (squareZeroIdentityDerivationEquiv H I hI (c • d)).val j k =
      c * (squareZeroIdentityDerivationEquiv H I hI d).val j k
    simp only [squareZeroIdentityDerivationEquiv_apply, Derivation.smul_apply,
      Submodule.coe_smul_of_tower, smul_eq_mul]

/-- The pulled-back Kähler module has the same ideal-valued linear
functionals as the Gram tangent submodule. The tensor uses the counit
map; numerical rank and the dual-number specialization remain separate steps. -/
def squareZeroIdentityCotangentLinearEquiv (H : Matrix (Fin n) (Fin n) A)
    (I : Ideal B) (hI : I ^ 2 = ⊥) :
    letI := identityPointAlgebra H B
    letI := identityPointTower H B
    ((B ⊗[Ring H] Ω[Ring H⁄A]) →ₗ[B] I) ≃ₗ[B]
      squareZeroIdentityTangentSubmodule H I := by
  letI := identityPointAlgebra H B
  letI := identityPointTower H B
  let u : Ω[Ring H⁄A] →ₗ[Ring H] B ⊗[Ring H] Ω[Ring H⁄A] :=
    TensorProduct.mk (Ring H) B Ω[Ring H⁄A] 1
  let hbc := TensorProduct.isBaseChange (Ring H) Ω[Ring H⁄A] B
  let e : ((B ⊗[Ring H] Ω[Ring H⁄A]) →ₗ[B] I) ≃ₗ[B]
      (Ω[Ring H⁄A] →ₗ[Ring H] I) :=
    { toFun := fun f => (f.restrictScalars (Ring H)).comp u
      invFun := hbc.lift
      left_inv := fun f => hbc.algHom_ext _ _ (fun ω => hbc.lift_eq _ ω)
      right_inv := hbc.lift_comp
      map_add' := fun _ _ => by ext ω; rfl
      map_smul' := fun _ _ => by ext ω; rfl }
  let v : (Ω[Ring H⁄A] →ₗ[Ring H] I) ≃ₗ[B] Derivation A (Ring H) I :=
    { (KaehlerDifferential.linearMapEquivDerivation (M := I) A (Ring H)).toEquiv with
      map_add' := fun _ _ => by ext r; rfl
      map_smul' := fun _ _ => by ext r; rfl }
  exact (e.trans v).trans (squareZeroIdentityDerivationLinearEquiv H I hI)

end LocalDensityMass.NaiveOrthogonal
