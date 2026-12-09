import LocalDensityMass.Foundations.AffineGeometry.Points.UniversalPointBasic
import LocalDensityMass.Geometry.Smoothening.GenericCotangentRank

/-! The integral comparison differential: every naive tangent
coefficient and the source dual's injection through the generic comparison. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal
variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)

/-- The EXISTING whole naive derivation equivalence retains every forward entry. -/
theorem identityDerivationKernelLinearEquiv_apply :
    letI := identityPointAlgebra H K
    letI := identityPointTower H K
    ∀ (δ : Derivation A (Ring H) K) (i j : Fin n),
      (identityDerivationKernelLinearEquiv H δ).val i j =
        δ (Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j))) := by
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
  intro δ i j
  change ((squareZeroIdentityDerivationEquiv H (DualNumberTangent.ideal K)
    (DualNumberTangent.ideal_square K) (dualDerivationIdealEquiv H δ)).val i j).snd = _
  rw [squareZeroIdentityDerivationEquiv_apply]
  rfl

/-- Every entry of the same naive cotangent-dual equivalence is its functional on the coordinate differential. -/
theorem identityCotangentDualKernelEquiv_apply :
    letI := identityPointAlgebra H K
    letI := identityPointTower H K
    ∀ (ℓ : (K ⊗[Ring H] Ω[Ring H⁄A]) →ₗ[K] K) (i j : Fin n),
      (identityCotangentDualKernelEquiv H ℓ).val i j =
        ℓ ((1 : K) ⊗ₜ[Ring H] KaehlerDifferential.D A (Ring H)
          (Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j)))) := by
  letI := identityPointAlgebra H K
  letI := identityPointTower H K
  intro ℓ i j
  let δ := KaehlerDifferential.linearMapEquivDerivation A (Ring H)
    ((ℓ.restrictScalars (Ring H)).comp (TensorProduct.mk (Ring H) K Ω[Ring H⁄A] 1))
  change (identityDerivationKernelLinearEquiv H δ).val i j = _
  rw [identityDerivationKernelLinearEquiv_apply]
  rfl
end LocalDensityMass.NaiveOrthogonal

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- The identity dual evaluated on same universal entries. -/
def identityDualMatrix :
    (identityDifferential (A := A) (L.geometricDilatationStage D m).carrier →ₗ[A] A) →ₗ[A]
      Matrix (Fin n) (Fin n) A where
  toFun ℓ i j := ℓ (IdentityDifferential.d (L.geometricDilatationStage D m).carrier
    (counit (A := A) (L.geometricDilatationStage D m).carrier)
    ((L.universalPoint D m).matrix i j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The whole source matrix is the naive dual of the comparison map. -/
theorem identityDualMatrix_eq_naive
    (ℓ : identityDifferential (A := A) (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    letI := NaiveOrthogonal.identityPointAlgebra L.gram A
    letI := NaiveOrthogonal.identityPointTower L.gram A
    L.identityDualMatrix D m ℓ =
      (NaiveOrthogonal.identityCotangentDualKernelEquiv L.gram
        (ℓ.comp (IdentityDifferential.map (NaiveOrthogonal.Ring L.gram)
          (NaiveOrthogonal.identityCoordinateMap L.gram A)
          (counit (A := A) (L.geometricDilatationStage D m).carrier)
          (L.geometricDilatationSourceCoordinateMap D m)
          (L.geometricDilatationSourceCoordinateMap_counit D m)))).val := by
  letI := NaiveOrthogonal.identityPointAlgebra L.gram A
  letI := NaiveOrthogonal.identityPointTower L.gram A
  ext i j
  rw [NaiveOrthogonal.identityCotangentDualKernelEquiv_apply]
  change ℓ (IdentityDifferential.d _ _ ((L.universalPoint D m).matrix i j)) =
    ℓ (IdentityDifferential.map _ _ _ _ _ (IdentityDifferential.d _ _
      (Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j)))))
  rw [IdentityDifferential.map_d]
  rfl

/-- Every integral source tangent image satisfies the full Gram derivative. -/
theorem identityDualMatrix_gram
    (ℓ : identityDifferential (A := A) (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    NaiveOrthogonal.identityGramDerivativeLinear (L.gram.map (algebraMap A A))
      (L.identityDualMatrix D m ℓ) = 0 := by
  letI := NaiveOrthogonal.identityPointAlgebra L.gram A
  letI := NaiveOrthogonal.identityPointTower L.gram A
  rw [L.identityDualMatrix_eq_naive D m ℓ]
  exact (NaiveOrthogonal.identityCotangentDualKernelEquiv L.gram
    (ℓ.comp (IdentityDifferential.map (NaiveOrthogonal.Ring L.gram)
      (NaiveOrthogonal.identityCoordinateMap L.gram A)
      (counit (A := A) (L.geometricDilatationStage D m).carrier)
      (L.geometricDilatationSourceCoordinateMap D m)
      (L.geometricDilatationSourceCoordinateMap_counit D m)))).property

/-- Generic comparison and scalar injectivity kill the source dual kernel. -/
theorem identityDualMatrix_eq_zero_iff
    (ℓ : identityDifferential (A := A) (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    L.identityDualMatrix D m ℓ = 0 ↔ ℓ = 0 := by
  constructor
  · intro hz
    let B := (L.geometricDilatationStage D m).carrier
    let N := NaiveOrthogonal.Ring L.gram
    let εN := NaiveOrthogonal.identityCoordinateMap L.gram A
    let εB := counit (A := A) B
    let c := L.geometricDilatationSourceCoordinateMap D m
    let hc := L.geometricDilatationSourceCoordinateMap_counit D m
    let q := IdentityDifferential.map N εN εB c hc
    letI := NaiveOrthogonal.identityPointAlgebra L.gram A
    letI := NaiveOrthogonal.identityPointTower L.gram A
    let ellNaive : (A ⊗[NaiveOrthogonal.Ring L.gram] Ω[NaiveOrthogonal.Ring L.gram⁄A]) →ₗ[A] A :=
      ℓ.comp q
    let E := NaiveOrthogonal.identityCotangentDualKernelEquiv L.gram (K := A)
    have hNaive : ellNaive = 0 := by
      apply E.injective
      rw [map_zero]
      apply Subtype.ext
      exact (L.identityDualMatrix_eq_naive D m ℓ).symm.trans hz
    have hq : ℓ.comp q = 0 := hNaive
    let ℓF : F ⊗[A] identityDifferential (A := A) B →ₗ[F] F :=
      ((Algebra.linearMap A F).comp ℓ).liftBaseChange F
    let e := L.geometricDilatationSource_identityDifferentialTensorEquiv D m
    have he : ℓF.comp e.toLinearMap = 0 := by
      apply IdentityDifferential.tensorLinearMap_ext N εN F
      intro r
      change ℓF (L.geometricDilatationSource_identityDifferentialTensorEquiv D m
        ((1 : F) ⊗ₜ[A] IdentityDifferential.d N εN r)) = 0
      rw [L.geometricDilatationSource_identityDifferentialTensorEquiv_d D m]
      change ((Algebra.linearMap A F).comp ℓ).liftBaseChange F
        ((1 : F) ⊗ₜ[A] IdentityDifferential.d B εB (c r)) = 0
      rw [LinearMap.liftBaseChange_one_tmul]
      change algebraMap A F (ℓ (IdentityDifferential.d B εB (c r))) = 0
      have hr : ℓ (q (IdentityDifferential.d N εN r)) = 0 :=
        LinearMap.congr_fun hq (IdentityDifferential.d N εN r)
      have hd := IdentityDifferential.map_d N εN εB c hc r
      have hv : ℓ (IdentityDifferential.d B εB (c r)) = 0 :=
        (congrArg ℓ hd).symm.trans hr
      rw [hv, map_zero]
    have hF : ℓF = 0 := by
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := e.surjective z
      exact LinearMap.congr_fun he x
    apply LinearMap.ext
    intro x
    apply IsFractionRing.injective A F
    change algebraMap A F (ℓ x) = algebraMap A F 0
    rw [map_zero]
    simpa only [ℓF, LinearMap.liftBaseChange_one_tmul, LinearMap.comp_apply,
      Algebra.linearMap_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hF ((1 : F) ⊗ₜ[A] x)
  · rintro rfl
    exact map_zero _

/-- Injection of the same integral comparison's matrix-valued tangent dual. -/
theorem identityDualMatrix_injective :
    Function.Injective (L.identityDualMatrix D m) := by
  intro left right h
  have hz : L.identityDualMatrix D m (left - right) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp ((L.identityDualMatrix_eq_zero_iff D m (left - right)).mp hz)
end LocalDensityMass.BasedLattice
