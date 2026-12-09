import LocalDensityMass.Foundations.CotangentTheory.AdaptedIdentityDifferentials

/-! Scalar-compatible cotangent comparison at the adapted identity.
The residue fiber is identified with the scalar extension of the same integral
augmented cotangent module, retaining coordinate differentials. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.IdentityCotangentScalar
open AffineEtaleReduction
universe u
variable {A k E T : Type u} [CommRing A] [CommRing k] [CommRing E] [CommRing T]
  [Algebra A k] [Algebra A E] [Algebra A T] [Algebra k T] [IsScalarTower A k T]
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (f : E →ₐ[A] T) (hf : Function.Surjective f) (β : T →ₐ[k] k) (ε : E →ₐ[A] A)
  (hε : (β.restrictScalars A).comp f = (Algebra.ofId A k).comp ε)

/-- Tensor cancellation and Kähler scalar change identify the residue
identity fiber with the scalar extension of the retained augmentation. -/
def equiv : IdentityDifferentialFiber.Space (FinalTensorConormal.extension (k := k) f hf) β ≃ₗ[k]
    k ⊗[A] IdentityDifferential.Module E ε := by
  letI : Algebra E T := f.toAlgebra
  letI : IsScalarTower A E T := IsScalarTower.of_algHom f
  letI : Algebra T k := β.toAlgebra
  letI : Algebra E A := ε.toAlgebra
  letI : Algebra E k := ((Algebra.ofId A k).comp ε).toAlgebra
  letI : IsScalarTower E A k := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower E T k := IsScalarTower.of_algebraMap_eq' (by
    ext x
    exact (AlgHom.congr_fun hε x).symm)
  letI : Algebra (k ⊗[A] E) T := (FinalTensorConormal.extension (k := k) f hf).algebra₂
  letI : Module T (T ⊗[k ⊗[A] E] Ω[k ⊗[A] E⁄k]) :=
    TensorProduct.leftModule (R := k ⊗[A] E) (R'' := T) (M := T) (N := Ω[k ⊗[A] E⁄k])
  letI : Module T (T ⊗[E] Ω[E⁄A]) :=
    TensorProduct.leftModule (R := E) (R'' := T) (M := T) (N := Ω[E⁄A])
  let e : (T ⊗[E] Ω[E⁄A]) ≃ₗ[T] (T ⊗[k ⊗[A] E] Ω[k ⊗[A] E⁄k]) :=
    SpecialFiberConormal.differentialEquiv A k E T
  change (k ⊗[T] (T ⊗[k ⊗[A] E] Ω[k ⊗[A] E⁄k])) ≃ₗ[k] k ⊗[A] (A ⊗[E] Ω[E⁄A])
  exact (e.symm.baseChange T k _ _).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange E T k k Ω[E⁄A]).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange E A k k Ω[E⁄A]).symm)

/-- The reduced coordinate differential evaluated at the identity. -/
def differential (x : E) :
    IdentityDifferentialFiber.Space (FinalTensorConormal.extension (k := k) f hf) β := by
  letI : Algebra (k ⊗[A] E) T := (FinalTensorConormal.extension (k := k) f hf).algebra₂
  apply IdentityDifferentialFiber.vector (FinalTensorConormal.extension (k := k) f hf) β
  change T ⊗[k ⊗[A] E] Ω[k ⊗[A] E⁄k]
  exact 1 ⊗ₜ[k ⊗[A] E] KaehlerDifferential.D k (k ⊗[A] E) (1 ⊗ₜ[A] x)

/-- Every integral coordinate keeps its differential. -/
theorem equiv_d (x : E) :
    equiv f hf β ε hε (differential f hf β x) =
      1 ⊗ₜ[A] IdentityDifferential.d E ε x := by
  letI : Algebra E T := f.toAlgebra
  letI : IsScalarTower A E T := IsScalarTower.of_algHom f
  letI : Algebra T k := β.toAlgebra
  letI : Algebra E A := ε.toAlgebra
  letI : Algebra E k := ((Algebra.ofId A k).comp ε).toAlgebra
  letI : IsScalarTower E A k := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower E T k := IsScalarTower.of_algebraMap_eq' (by
    ext x
    exact (AlgHom.congr_fun hε x).symm)
  letI : Algebra (k ⊗[A] E) T := (FinalTensorConormal.extension (k := k) f hf).algebra₂
  letI : Module T (T ⊗[k ⊗[A] E] Ω[k ⊗[A] E⁄k]) :=
    TensorProduct.leftModule (R := k ⊗[A] E) (R'' := T) (M := T) (N := Ω[k ⊗[A] E⁄k])
  letI : Module T (T ⊗[E] Ω[E⁄A]) :=
    TensorProduct.leftModule (R := E) (R'' := T) (M := T) (N := Ω[E⁄A])
  let e : (T ⊗[E] Ω[E⁄A]) ≃ₗ[T] (T ⊗[k ⊗[A] E] Ω[k ⊗[A] E⁄k]) :=
    SpecialFiberConormal.differentialEquiv A k E T
  have hed : e ((1 : T) ⊗ₜ[E] KaehlerDifferential.D A E x) =
      1 ⊗ₜ[k ⊗[A] E] KaehlerDifferential.D k (k ⊗[A] E) (1 ⊗ₜ[A] x) :=
    SpecialFiberConormal.differentialEquiv_tmul_D A k E T 1 x
  have he : e.symm
      (1 ⊗ₜ[k ⊗[A] E] KaehlerDifferential.D k (k ⊗[A] E) (1 ⊗ₜ[A] x)) =
      (1 : T) ⊗ₜ[E] KaehlerDifferential.D A E x :=
    (congrArg e.symm hed).symm.trans (e.symm_apply_apply _)
  change (TensorProduct.AlgebraTensorModule.cancelBaseChange E A k k Ω[E⁄A]).symm
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange E T k k Ω[E⁄A])
      ((e.symm.baseChange T k _ _)
        (1 ⊗ₜ[T] (1 ⊗ₜ[k ⊗[A] E] KaehlerDifferential.D k (k ⊗[A] E) (1 ⊗ₜ[A] x))))) = _
  rw [LinearEquiv.baseChange_tmul, he, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    one_smul, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
  rfl

end LocalDensityMass.IdentityCotangentScalar

namespace LocalDensityMass.AugmentedCoordinateMinor
universe u v w
variable {A k : Type u} [CommRing A] [Field k] [Algebra A k]
variable {M : Type v} [AddCommGroup M] [Module A M]
variable {ι : Type w} [Fintype ι]

/-- Independent reduced differentials select a nonzero coordinate minor
in a specified integral basis. Zero and empty families are included. -/
theorem exists_minor (b : Module.Basis ι A M) {d : ℕ} (x : Fin d → M)
    (hx : LinearIndependent k (fun i => (1 : k) ⊗ₜ[A] x i)) :
    ∃ c : Fin d ↪ ι, Matrix.det (fun i j => algebraMap A k (b.repr (x i) (c j))) ≠ 0 := by
  classical
  let t := (Fintype.equivFin ι).symm
  let b' := b.reindex t.symm
  let e := (b'.baseChange k).repr.trans (Finsupp.linearEquivFunOnFinite k k (Fin (Fintype.card ι)))
  have hi : LinearIndependent k (fun i => e ((1 : k) ⊗ₜ[A] x i)) :=
    hx.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨c, hc⟩ := IdentityJacobianMinor.independent_rows_minor
    (fun i j => e ((1 : k) ⊗ₜ[A] x i) j) hi
  refine ⟨⟨t ∘ c, t.injective.comp c.injective⟩, ?_⟩
  convert hc using 1
  congr 1
  ext i j
  change algebraMap A k (b.repr (x i) (t (c j))) = (b'.baseChange k).repr (1 ⊗ₜ[A] x i) (c j)
  rw [Module.Basis.baseChange_repr_tmul, Module.Basis.repr_reindex_apply]
  simp only [Equiv.symm_symm, Algebra.smul_def, mul_one]

/-- Unit reflection from the residue map promotes the same integral
coordinate determinant. No minor certificate is supplied. -/
theorem exists_unit_minor (b : Module.Basis ι A M) {d : ℕ} (x : Fin d → M)
    (hx : LinearIndependent k (fun i => (1 : k) ⊗ₜ[A] x i))
    (hreflect : ∀ a : A, algebraMap A k a ≠ 0 → IsUnit a) :
    ∃ c : Fin d ↪ ι, IsUnit (Matrix.det (fun i j => b.repr (x i) (c j))) := by
  obtain ⟨c, hc⟩ := exists_minor b x hx
  refine ⟨c, hreflect _ ?_⟩
  let M : Matrix (Fin d) (Fin d) A := fun i j => b.repr (x i) (c j)
  have he : algebraMap A k (Matrix.det M) =
      Matrix.det (fun i j => algebraMap A k (b.repr (x i) (c j))) :=
    RingHom.map_det (algebraMap A k) M
  exact (congrArg (fun z : k => z ≠ 0) he).mpr hc

end LocalDensityMass.AugmentedCoordinateMinor

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k]
@[reducible] def adaptedScalarClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def adaptedScalarClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def adaptedScalarClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def adaptedScalarClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance adaptedScalarClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def adaptedScalarQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def adaptedScalarAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def adaptedScalarCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def adaptedScalarCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def adaptedScalarCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def adaptedScalarCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

@[reducible] def adaptedScalarCoordinateRing (u : Ambient G a c) :
    CommRing (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def adaptedScalarCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def adaptedScalarCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra
local instance adaptedScalarCoordinateTower (u : Ambient G a c) :
    IsScalarTower A k (k ⊗[A] CoordinateAmbient G a c u) :=
  TensorProduct.isScalarTower_left
local instance adaptedScalarResidueAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) : Algebra (k ⊗[A] Ambient G a c) (localResidueExtension G a c k hk u).Ring :=
  inferInstanceAs (Algebra (k ⊗[A] Ambient G a c)
    (Localization.Away (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)))


variable [Fintype k]
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

local instance adaptedScalarFinalRing (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1) :
    CommRing (adaptedResidueExtension G a c k hk u v hv).Ring :=
  inferInstanceAs (CommRing (k ⊗[A] Localization.Away v))
local instance adaptedScalarFinalAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1) :
    Algebra k (adaptedResidueExtension G a c k hk u v hv).Ring :=
  inferInstanceAs (Algebra k (k ⊗[A] Localization.Away v))

/-- The scalar residue of the same final augmented cotangent module. -/
abbrev AdaptedScalarCotangent (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) (v : CoordinateAmbient G a c u)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :=
  k ⊗[A] IdentityDifferential.Module (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)

/-- The identity fiber equals the scalar residue of the same integral
augmentation; both maps use the entire final point compatibility. -/
def adaptedIdentityCotangentEquiv (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    AdaptedIdentitySpace G a c k hε hk u hu v hv ≃ₗ[k]
      AdaptedScalarCotangent G a c k hε u hu v hvunit :=
  IdentityCotangentScalar.equiv
    (FinalTensorConormal.integralPoint (localCoordinates G a c k u) v hv)
    (FinalTensorConormal.integralPoint_surjective (localCoordinates G a c k u)
      (localCoordinates_surjective G a c k hk u) v hv)
    (coordinateIdentity G a c k hε u hu) (adaptedCounit G a c hε u hu v hvunit)
    (adaptedIdentity_integralPoint G a c k hε u hu v hv hvunit)

/-- The selected integral equation differential in its scalar cotangent. -/
def adaptedScalarDifferential (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) (v : CoordinateAmbient G a c u)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    (i : Fin (centerGeneratorCount G a c k)) : AdaptedScalarCotangent G a c k hε u hu v hvunit :=
  1 ⊗ₜ[A] IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
    (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
      (centerGenerators G a c k i)))

/-- Every selected equation has the same differential under the comparison. -/
theorem adaptedIdentityCotangentEquiv_d (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    (i : Fin (centerGeneratorCount G a c k)) :
    adaptedIdentityCotangentEquiv G a c k hε hk u hu v hv hvunit
      (adaptedIdentityDifferential G a c k hε hk u hu v hv i) =
      adaptedScalarDifferential G a c k hε u hu v hvunit i := by
  have hd := adaptedConormalGenerators_d G a c k hk u v hv i
  change _ = _ at hd
  unfold adaptedIdentityDifferential
  rw [hd]
  exact IdentityCotangentScalar.equiv_d _ _ _ _ _ _

/-- The finite complementary old-coordinate basis remains a basis after
residue scalar change on the same final open. -/
def adaptedScalarBasis (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) (v : CoordinateAmbient G a c u)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    Module.Basis ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N)) k
      (AdaptedScalarCotangent G a c k hε u hu v hvunit) :=
  (adaptedAugmentedBasis G a c hε u hu v hvunit).baseChange k

omit [Fintype k] in
theorem adaptedScalarBasis_apply (u : Ambient G a c)
    (hu : IsUnit (chartCounit G a c hε u)) (v : CoordinateAmbient G a c u)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    (i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N))) :
    adaptedScalarBasis G a c k hε u hu v hvunit i =
      1 ⊗ₜ[A] IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
        (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
          ((ambientPresentation G a c).val i))) := by
  rw [adaptedScalarBasis, Module.Basis.baseChange_apply, adaptedAugmentedBasis_apply]

/-- The identity projection transfers to the augmented scalar cotangent;
its selected coordinate vectors remain split and independent. -/
theorem adaptedScalar_split (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (hu : IsUnit (chartCounit G a c hε u))
    (v : CoordinateAmbient G a c u) (hv : localCoordinates G a c k u v = 1)
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    (d : ℕ) (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (p : AdaptedIdentitySpace G a c k hε hk u hu v hv →ₗ[k] (Fin d →₀ k))
    (hp : ∀ i, p (adaptedIdentityDifferential G a c k hε hk u hu v hv (j i)) = Finsupp.single i 1) :
    LinearIndependent k (fun i => adaptedScalarDifferential G a c k hε u hu v hvunit (j i)) ∧
      ∃ q : AdaptedScalarCotangent G a c k hε u hu v hvunit →ₗ[k] (Fin d →₀ k),
        ∀ i, q (adaptedScalarDifferential G a c k hε u hu v hvunit (j i)) = Finsupp.single i 1 := by
  let e := adaptedIdentityCotangentEquiv G a c k hε hk u hu v hv hvunit
  let q := p.comp e.symm.toLinearMap
  have hq : ∀ i, q (adaptedScalarDifferential G a c k hε u hu v hvunit (j i)) = Finsupp.single i 1 := by
    intro i
    rw [← adaptedIdentityCotangentEquiv_d G a c k hε hk u hu v hv hvunit (j i)]
    change p (e.symm (e _)) = _
    rw [LinearEquiv.symm_apply_apply]
    exact hp i
  refine ⟨?_, q, hq⟩
  apply LinearIndependent.of_comp q
  have he : q ∘ (fun i => adaptedScalarDifferential G a c k hε u hu v hvunit (j i)) =
      (Finsupp.basisSingleOne : Module.Basis (Fin d) k (Fin d →₀ k)) := by
    funext i
    exact hq i
  rw [he]
  exact Module.Basis.linearIndependent _

variable [Algebra.FiniteType A B]

/-- All final ideal, conormal and center splitting data are retained at the
same identity fiber. No identity-independence certificate is supplied. -/
def AdaptedScalarNeighborhood (hk : Function.Surjective (algebraMap A k)) (π : A) : Prop :=
  ∃ u : Ambient G a c, ∃ hu : IsUnit (chartCounit G a c hε u),
    ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
    ∃ v : CoordinateAmbient G a c u, ∃ hv : localCoordinates G a c k u v = 1,
      ∃ hvunit : IsUnit (neighborhoodCounit G a c hε u hu v),
      RingHom.ker (AdaptedIdealGeneration.localizedPoint (localCoordinates G a c k u) v
        (hv.symm ▸ isUnit_one)).toRingHom =
      (Ideal.span {algebraMap A (CoordinateAmbient G a c u) π} ⊔
        Ideal.span (Set.range (fun i : Fin d =>
          algebraMap (Ambient G a c) (CoordinateAmbient G a c u)
            (centerGenerators G a c k (j i))))).map
        (algebraMap (CoordinateAmbient G a c u) (Localization.Away v)) ∧
      (adaptedResidueExtension G a c k hk u v hv).ker =
        Ideal.span (Set.range (fun i : Fin d => (adaptedEquations G a c k hk u v hv (j i)).val)) ∧
      ∃ b : Module.Basis (Fin d) (CoordinateCenter G a c k u)
        (adaptedResidueExtension G a c k hk u v hv).Cotangent,
        (∀ i, b i = adaptedConormalGenerators G a c k hk u v hv (j i)) ∧
        LinearIndependent (CoordinateCenter G a c k u) (fun i =>
          (adaptedResidueExtension G a c k hk u v hv).cotangentComplex (b i)) ∧
        ∃ l : (adaptedResidueExtension G a c k hk u v hv).CotangentSpace →ₗ[CoordinateCenter G a c k u]
          (Fin d →₀ CoordinateCenter G a c k u),
          (∀ i, l ((adaptedResidueExtension G a c k hk u v hv).cotangentComplex (b i)) = Finsupp.single i 1)
        ∧ LinearIndependent k (fun i => adaptedIdentityDifferential G a c k hε hk u hu v hv (j i))
        ∧ (∀ x : Ambient G a c,
            adaptedCounit G a c hε u hu v hvunit
              (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u) x)) =
            chartCounit G a c hε x)
        ∧ ((coordinateIdentity G a c k hε u hu).restrictScalars A).comp
            (AdaptedIdealGeneration.localizedPoint (localCoordinates G a c k u) v (hv.symm ▸ isUnit_one)) =
          (Algebra.ofId A k).comp (adaptedCounit G a c hε u hu v hvunit)
        ∧ (∀ x : Ambient G a c,
            adaptedCotangentEquiv G a c hε u hu v hvunit
              (IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
                (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u) x))) =
            IdentityDifferential.d (Ambient G a c) (chartCounit G a c hε) x)
        ∧ (∀ i : ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N)),
            adaptedAugmentedBasis G a c hε u hu v hvunit i =
              IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
                (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
                  ((ambientPresentation G a c).val i))))
        ∧ (∀ i : Fin d, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
              (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
                (centerGenerators G a c k (j i)))) = π * z)
        ∧ ∃ p : AdaptedIdentitySpace G a c k hε hk u hu v hv →ₗ[k] (Fin d →₀ k),
            (∀ i, p (adaptedIdentityDifferential G a c k hε hk u hu v hv (j i)) = Finsupp.single i 1) ∧
            LinearIndependent k (fun i => adaptedScalarDifferential G a c k hε u hu v hvunit (j i)) ∧
            (∀ i, adaptedIdentityCotangentEquiv G a c k hε hk u hu v hv hvunit
              (adaptedIdentityDifferential G a c k hε hk u hu v hv (j i)) =
              adaptedScalarDifferential G a c k hε u hu v hvunit (j i)) ∧
            ∃ q : AdaptedScalarCotangent G a c k hε u hu v hvunit →ₗ[k] (Fin d →₀ k),
              (∀ i, q (adaptedScalarDifferential G a c k hε u hu v hvunit (j i)) = Finsupp.single i 1) ∧
              ∃ t : Fin d ↪ ((Set.range (ambientPresentation G a c).map)ᶜ : Set (Unit ⊕ Fin N)),
                IsUnit (Matrix.det (fun i j' =>
                  (adaptedAugmentedBasis G a c hε u hu v hvunit).repr
                    (IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
                      (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
                        (centerGenerators G a c k (j i))))) (t j')))

theorem adaptedScalarNeighborhood_exists
    (hk : Function.Surjective (algebraMap A k)) (π : A)
    (hker : RingHom.ker (algebraMap A k) = Ideal.span {π})
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x) :
    AdaptedScalarNeighborhood G a c k hε hk π := by
  classical
  obtain ⟨u, hu, d, j, v, hv, hvunit, heq, hres, b, hb, hli, l, hl,
    hi, hcounit, hpoint, hcot, hbasis, hdiv, p, hp⟩ :=
    adaptedIdentityNeighborhood_exists G a c k hε hk π hker hreflect
  obtain ⟨hscalar, q, hq⟩ := adaptedScalar_split G a c k hε hk u hu v hv hvunit d j p hp
  obtain ⟨t, ht⟩ := AugmentedCoordinateMinor.exists_unit_minor
    (adaptedAugmentedBasis G a c hε u hu v hvunit)
    (fun i => IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
      (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u)
        (centerGenerators G a c k (j i))))) hscalar hreflect
  exact ⟨u, hu, d, j, v, hv, hvunit, heq, hres, b, hb, hli, l, hl,
    hi, hcounit, hpoint, hcot, hbasis, hdiv, p, hp, hscalar,
    fun i => adaptedIdentityCotangentEquiv_d G a c k hε hk u hu v hv hvunit (j i), q, hq, t, ht⟩

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every stage derives the final adapted ideals and selected conormal basis together
with the scalar augmented cotangent comparison and a unit coordinate minor. -/
theorem geometricDilatationStage_adaptedIdentityCotangent
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
    letI : CommRing T := Ideal.Quotient.commRing _
    letI : SMul T T := ⟨(· * ·)⟩
    letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
    letI : Module T T := Semiring.toModule
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      ∃ hε : IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))),
        Center.AdaptedScalarNeighborhood G a c κ hε D.reduction_surjective D.uniformizer := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
  letI : CommRing T := Ideal.Quotient.commRing _
  letI : SMul T T := ⟨(· * ·)⟩
  letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
  letI : Module T T := Semiring.toModule
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, _, _, hε, _⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  have hreflect : ∀ x : A, algebraMap A κ x ≠ 0 → IsUnit x := by
    intro x hx
    rw [← IsLocalRing.notMem_maximalIdeal,
      D.uniformizer_irreducible.maximalIdeal_eq, ← D.reduction_kernel]
    exact hx
  exact ⟨r, a, c, hε, Center.adaptedScalarNeighborhood_exists G a c κ hε
    D.reduction_surjective D.uniformizer D.reduction_kernel hreflect⟩

end LocalDensityMass.BasedLattice
