import LocalDensityMass.Foundations.CotangentTheory.AdaptedDividedJacobian

/-! Divided relations enter the same successor kernel through localization maps. The finite differential span is a kernel submodule; equality
with the entire kernel or saturation of the finite ideal is not asserted. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AugmentedLocalizationComparison
universe u
variable {A R T : Type u} [CommRing A] [CommRing R] [CommRing T]
  [Algebra A R] [Algebra A T]

/-- Ring-kernel membership survives coefficient localization. -/
theorem comparison_kernelCoefficient (f : R →ₐ[A] T) (u : R) (x : R) (hx : f x = 0) :
    comparison f u (algebraMap R (Localization.Away u) x) = 0 := by
  rw [comparison_coefficient, hx, map_zero]

end LocalDensityMass.AugmentedLocalizationComparison
namespace LocalDensityMass.CompleteJacobianChart
open AffineEtaleReduction
universe u
variable {A R T S : Type u} [CommRing A] [CommRing R] [CommRing T]
  [CommRing S] [Algebra A R] [Algebra A T] [Algebra A S]
variable {ι ρ : Type*} [Fintype ρ] [DecidableEq ρ]
variable (Q : Algebra.Presentation A R ι ρ) (c : ρ ↪ ι) (e : Open Q c ≃ₐ[A] S) (ε : R →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval Q.val (LiteralDividedPresentation.bareMinor Q c))))
  (εT : T →ₐ[A] A)

/-- A literal raw preimage with zero ring image has zero transported point
value and zero successor differential. -/
theorem kernel_rawPreimage
    (fraw : R →ₐ[A] T) (hfraw : εT.comp fraw = ε)
    (z : S) (x : R) (hz : z = e (algebraMap R (Open Q c) x)) (hx : fraw x = 0) :
    transportedCounit Q c ε hε e z = 0 ∧
    successorDifferential Q c ε hε fraw εT hfraw e
      (IdentityDifferential.d S (transportedCounit Q c ε hε e) z) = 0 := by
  rw [hz]
  constructor
  · rw [transportedCounit_coefficient, ← AlgHom.congr_fun hfraw x, AlgHom.comp_apply, hx, map_zero]
  · rw [successorDifferential_coefficient, hx]
    exact (IdentityDifferential.dLinear T εT).map_zero

/-- The same successor-differential zero equation, named before specialization. -/
def KernelDifferentialZero (fraw : R →ₐ[A] T) (hfraw : εT.comp fraw = ε) (z : S) : Prop :=
  successorDifferential Q c ε hε fraw εT hfraw e
    (IdentityDifferential.d S (transportedCounit Q c ε hε e) z) = 0

/-- The same point and differential zero equations, with no additional input. -/
def KernelValueDifferentialZero (fraw : R →ₐ[A] T) (hfraw : εT.comp fraw = ε) (z : S) : Prop :=
  transportedCounit Q c ε hε e z = 0 ∧ KernelDifferentialZero Q c e ε hε εT fraw hfraw z

/-- Naming the conditions preserves both equations definitionally. -/
theorem kernelValueDifferentialZero_iff (fraw : R →ₐ[A] T) (hfraw : εT.comp fraw = ε) (z : S) :
    KernelValueDifferentialZero Q c e ε hε εT fraw hfraw z ↔
      transportedCounit Q c ε hε e z = 0 ∧
      successorDifferential Q c ε hε fraw εT hfraw e
        (IdentityDifferential.d S (transportedCounit Q c ε hε e) z) = 0 := Iff.rfl

/-- Raw preimages prove precisely the same two named zero conditions. -/
theorem kernel_rawPreimage_zero
    (fraw : R →ₐ[A] T) (hfraw : εT.comp fraw = ε)
    (z : S) (x : R) (hz : z = e (algebraMap R (Open Q c) x)) (hx : fraw x = 0) :
    KernelValueDifferentialZero Q c e ε hε εT fraw hfraw z :=
  kernel_rawPreimage Q c e ε hε εT fraw hfraw z x hz hx

end LocalDensityMass.CompleteJacobianChart

namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
universe u
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
  (ε : R →ₐ[A] A) {K : Type*} (y : K → R) (hy : ∀ i, ε (y i) = 0)

include hy in
/-- Differentials of the entire generated ideal are spanned by the same
generator differentials. This does not replace the ideal by its saturation. -/
theorem ideal_differential_span :
    Submodule.span A (d R ε '' (Ideal.span (Set.range y) : Set R)) =
      Submodule.span A (Set.range (fun i => d R ε (y i))) := by
  have hk : Ideal.span (Set.range y) ≤ RingHom.ker ε.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hy i
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero =>
      change dLinear R ε 0 ∈ _
      rw [map_zero]
      exact (Submodule.span A _).zero_mem
    | add x z _ _ ihx ihz =>
      rw [d_add]
      exact (Submodule.span A _).add_mem ihx ihz
    | smul r x hx ih =>
      rw [smul_eq_mul, d_mul, show ε x = 0 from hk hx, zero_smul, add_zero]
      exact (Submodule.span A _).smul_mem (ε r) ih
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨y i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩

end LocalDensityMass.AffineEtaleReduction.IdentityDifferential

namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
attribute [local instance] Classical.propDecidable
universe u
variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E]
variable {ι ρ : Type*} {σ : Type} [Fintype ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
  (c : (σ ⊕ ρ) ↪ (σ ⊕ ι))
variable (ε : AffineDilatation.Presentation A E π g →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (presentation P.toPresentation π g).val
    (bareMinor (presentation P.toPresentation π g) c))))
variable {S : Type u} [CommRing S] [Algebra A S]
  (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)
variable {T : Type u} [CommRing T] [Algebra A T]
  (f : AffineDilatation.Presentation A E π g →ₐ[A] T) (εT : T →ₐ[A] A)
  (hf : εT.comp f = ε)

/-- Finite old/new relation spans lie in the same successor kernel, while their
Jacobian coordinate factors and matching bases remain explicit. -/
def RelationKernelConclusion {K : Type*} (x : K → E) (y : K → S) : Prop :=
  DividedJacobianConclusion P π g c ε hε e f εT hf x y ∧
  (Submodule.span A (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e) ''
    (Ideal.span (Set.range y) : Set S)) =
      Submodule.span A (Set.range (fun i => IdentityDifferential.d S
        (CompleteJacobianChart.transportedCounit _ c ε hε e) (y i)))) ∧
  (∀ i, CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e
    (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e) (y i)) = 0) ∧
  Submodule.span A (Set.range (fun i => IdentityDifferential.d S
    (CompleteJacobianChart.transportedCounit _ c ε hε e) (y i))) ≤
    LinearMap.ker (CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e) ∧
  Submodule.span A (Set.range (fun i => oldDifferential P π g c ε hε e
    (IdentityDifferential.d E (oldCounit π g ε) (x i)))) ≤
    LinearMap.ker (CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e)

theorem relationKernelConclusion {K : Type*} (x : K → E) (y : K → S)
    (h : DividedJacobianConclusion P π g c ε hε e f εT hf x y)
    (hy : ∀ i, CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e
      (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e) (y i)) = 0)
    (hεy : ∀ i, CompleteJacobianChart.transportedCounit _ c ε hε e (y i) = 0) :
    RelationKernelConclusion P π g c ε hε e f εT hf x y := by
  obtain ⟨hc, hrows, heq⟩ := h.2
  refine ⟨h, IdentityDifferential.ideal_differential_span _ y hεy, hy,
    Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hy i
  · rintro _ ⟨i, rfl⟩
    change CompleteJacobianChart.successorDifferential _ c ε hε f εT hf e _ = 0
    rw [heq i, hy i, smul_zero]

/-- The relation-span assembly through the same paired zero conditions. -/
theorem relationKernelConclusion_of_kernelZero {K : Type*} (x : K → E) (y : K → S)
    (h : DividedJacobianConclusion P π g c ε hε e f εT hf x y)
    (hy : ∀ i, CompleteJacobianChart.KernelValueDifferentialZero
      (presentation P.toPresentation π g) c e ε hε εT f hf (y i)) :
    RelationKernelConclusion P π g c ε hε e f εT hf x y :=
  relationKernelConclusion P π g c ε hε e f εT hf x y h
    (fun i => (hy i).2) (fun i => (hy i).1)

end LocalDensityMass.LiteralDividedPresentation

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsDedekindDomain A] [Algebra.FiniteType A B]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k] [Fintype k]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
  fullJacobianCenterClosureTower
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra
  fullJacobianDividedCommRing
  fullJacobianDividedAlgebra
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))


variable (u : Ambient G a c) (v : CoordinateAmbient G a c u)
  {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
  (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
    AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
  (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
    (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N)))))

def relationFullOpenRing : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
  augmentedFullOpenRing G a c k F π hπ u v j he cfull

def relationFullOpenBaseAlgebra :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      relationFullOpenRing G a c k F π hπ u v j he cfull
    Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
  augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull

def relationFullOpenFinalAlgebra :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      relationFullOpenRing G a c k F π hπ u v j he cfull
    Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) := by
  unfold FullJacobianOpen
  infer_instance

def relationFullOpenTower :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      relationFullOpenRing G a c k F π hπ u v j he cfull
    letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      relationFullOpenBaseAlgebra G a c k F π hπ u v j he cfull
    letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
    IsScalarTower A (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) := by
  unfold FullJacobianOpen
  infer_instance

attribute [local instance] successorUOpenRing successorUOpenAlgebra
  successorFinalOpenRing successorFinalOpenAlgebra

omit [Fintype k] in
/-- An divided kernel element stays zero in the same successor
open. This uses ring maps and their exact comparison kernel. -/
theorem successorFinalComparison_kernelCoefficient (y : DividedAmbient G a c k F π)
    (hy : dividedComparison G a c k F π y = 0) :
    successorFinalComparison G a c k F π hπ u v
      (algebraMap _ (FullDividedFinal G a c k F π hπ u v)
        (algebraMap _ (Localization.Away
          (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)) y)) = 0 := by
  apply AugmentedLocalizationComparison.comparison_kernelCoefficient
  apply AugmentedLocalizationComparison.comparison_kernelCoefficient
  exact (dividedSuccessorComparison_kernel G a c k F π hπ y).mpr hy

omit [Algebra.FiniteType A B] [Fintype k] in
/-- The three-stage coefficient map factors through the same final
full divided ambient. This equality is proved once, not normalized in every
cotangent relation. -/
theorem dividedRelationMap_factor :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
    letI : IsScalarTower A (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      relationFullOpenTower G a c k F π hπ u v j he cfull
    dividedRelationMap G a c k F π hπ u v j he cfull =
      @AlgHom.comp A (DividedAmbient G a c k F π)
        (FullDividedFinal G a c k F π hπ u v)
        (FullJacobianOpen G a c k F π hπ u v j he cfull)
        _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull).toSemiring
        _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
      (@IsScalarTower.toAlgHom A (FullDividedFinal G a c k F π hπ u v)
        (FullJacobianOpen G a c k F π hπ u v j he cfull)
        _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull).toSemiring
        _ (relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull)
        (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
        (relationFullOpenTower G a c k F π hπ u v j he cfull))
      ((IsScalarTower.toAlgHom A
        (Localization.Away (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u))
        (FullDividedFinal G a c k F π hπ u v)).comp
        (IsScalarTower.toAlgHom A (DividedAmbient G a c k F π)
          (Localization.Away (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)))) := by
  rfl

omit [Algebra.FiniteType A B] [Fintype k] in
/-- Every final full divided coefficient has a raw preimage. -/
theorem selectedFinalRaw_preimage (y : FullDividedFinal G a c k F π hπ u v) :
    ∃ x : AffineDilatation.Presentation A (Localization.Away v) π
      (selectedFinalEquations G a c k u v j),
      selectedFinalEquiv G a c k F π hπ u v j he
        (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j) x) = y := by
  let e := selectedFinalEquiv G a c k F π hπ u v j he
  obtain ⟨x, hx⟩ := FlatClosure.quotientMap_surjective A F
    (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (e.symm y)
  exact ⟨x, (congrArg (fun t => e t) hx).trans (e.apply_symm_apply y)⟩

omit [Fintype k] in
/-- A raw preimage retains its successor ring image. -/
theorem successorRawMap_preimage (x : AffineDilatation.Presentation A (Localization.Away v) π
      (selectedFinalEquations G a c k u v j))
    (y : FullDividedFinal G a c k F π hπ u v)
    (hx : selectedFinalEquiv G a c k F π hπ u v j he
      (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j) x) = y)
    (hy : successorFinalComparison G a c k F π hπ u v y = 0) :
    successorRawMap G a c k F π hπ u v j he x = 0 := by
  exact (congrArg (fun t => successorFinalComparison G a c k F π hπ u v t) hx).trans hy

omit [Algebra.FiniteType A B] [Fintype k] in
/-- Full-minor coefficients retain a chosen raw preimage. -/
theorem fullJacobian_rawPreimageCoefficient
    (x : AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (y : FullDividedFinal G a c k F π hπ u v)
    (hx : selectedFinalEquiv G a c k F π hπ u v j he
      (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j) x) = y) :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
    fullJacobianEquiv G a c k F π hπ u v j he cfull (algebraMap _ _ x) =
      algebraMap (FullDividedFinal G a c k F π hπ u v) _ y := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
  exact (fullJacobianEquiv_coefficient G a c k F π hπ u v j he cfull x).trans
    (congrArg (algebraMap (FullDividedFinal G a c k F π hπ u v) _) hx)

omit [Algebra.FiniteType A B] [Fintype k] in
/-- The divided coefficient is exactly its full-minor raw
preimage coefficient, including both earlier localizations. -/
theorem dividedRelation_rawPreimage
    (x : AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (z : DividedAmbient G a c k F π)
    (hx : selectedFinalEquiv G a c k F π hπ u v j he
      (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j) x) =
        algebraMap _ (FullDividedFinal G a c k F π hπ u v)
          (algebraMap _ (Localization.Away
            (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)) z)) :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    dividedRelationMap G a c k F π hπ u v j he cfull z =
      fullJacobianEquiv G a c k F π hπ u v j he cfull (algebraMap _ _ x) := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
  let y : FullDividedFinal G a c k F π hπ u v :=
    algebraMap _ _ (algebraMap _ (Localization.Away
      (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)) z)
  have hcoord : fullJacobianEquiv G a c k F π hπ u v j he cfull (algebraMap _ _ x) =
      algebraMap (FullDividedFinal G a c k F π hπ u v)
        (FullJacobianOpen G a c k F π hπ u v j he cfull) y :=
    fullJacobian_rawPreimageCoefficient G a c k F π hπ u v j he cfull x y hx
  have hmap : dividedRelationMap G a c k F π hπ u v j he cfull z =
      algebraMap (FullDividedFinal G a c k F π hπ u v)
        (FullJacobianOpen G a c k F π hπ u v j he cfull) y := rfl
  exact hmap.trans hcoord.symm

variable [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (hπirr : Irreducible π)
  (hkmax : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
  (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)

/-- Finite differential relation spans enter the same successor kernel. -/
def AdaptedRelationKernelNeighborhood : Prop :=
  AdaptedOldBasisNeighborhood G a c k F hk π hker hπ hε ∧
  ∃ u : Ambient G a c, ∃ hu : IsUnit (chartCounit G a c hε u),
    ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
    ∃ v : CoordinateAmbient G a c u, ∃ _hv : localCoordinates G a c k u v = 1,
    ∃ hvunit : IsUnit (neighborhoodCounit G a c hε u hu v),
    ∃ hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
        (selectedFinalEquations G a c k u v j i) = π * z,
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    let εraw := AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
    ∃ cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
        (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N)))),
      ∃ hfull : IsUnit (εraw (MvPolynomial.aeval P.val (LiteralDividedPresentation.bareMinor P cfull))),
        ∃ he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
          AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j),
        letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          augmentedFullOpenRing G a c k F π hπ u v j he cfull
        letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
        let f := successorRawMap G a c k F π hπ u v j he
        let εT := successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit
        let hf := successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv
        let efull : CompleteJacobianChart.Open P cfull ≃ₐ[A]
            FullJacobianOpen G a c k F π hπ u v j he cfull :=
          fullJacobianEquiv G a c k F π hπ u v j he cfull
        (@LiteralDividedPresentation.RelationKernelConclusion A (Localization.Away v) _ _ _
          _ _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
          π (selectedFinalEquations G a c k u v j) cfull εraw hfull
          (FullJacobianOpen G a c k F π hπ u v j he cfull)
          (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
          (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) efull) f εT hf
          (fun i => oldRelationMap G a c u v (oldKernelGenerators G a c i))
          (fun i => dividedRelationMap G a c k F π hπ u v j he cfull
            (dividedKernelGenerators G a c k F π hπirr hkmax hk hr i)) ∧
        (∀ z : DividedAmbient G a c k F π, dividedComparison G a c k F π z = 0 →
          (@CompleteJacobianChart.KernelDifferentialZero A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
            (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
            _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
            _ _ _ _ P cfull efull εraw hfull εT f hf
) (dividedRelationMap G a c k F π hπ u v j he cfull z)) ∧
        LiteralDividedPresentation.oldCounit π (selectedFinalEquations G a c k u v j) εraw =
          adaptedCounit G a c hε u hu v hvunit

/-- All divided ring-kernel elements have zero value and zero
successor differential at the full-minor point. -/
def DividedRelationKernelTransport
    (hu : IsUnit (chartCounit G a c hε u))
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    (hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
      (selectedFinalEquations G a c k u v j i) = π * z)
    (hfull : IsUnit ((AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv)
      (MvPolynomial.aeval (rawPolynomialPresentation G a c u v π
        (selectedFinalEquations G a c k u v j)).val
        (LiteralDividedPresentation.bareMinor (rawPolynomialPresentation G a c u v π
          (selectedFinalEquations G a c k u v j)) cfull)))) : Prop :=
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    let ε := AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
      (adaptedCounit G a c hε u hu v hvunit) hdiv
    let e : CompleteJacobianChart.Open P cfull ≃ₐ[A]
        FullJacobianOpen G a c k F π hπ u v j he cfull :=
      fullJacobianEquiv G a c k F π hπ u v j he cfull
    let f := successorRawMap G a c k F π hπ u v j he
    let η := successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit
    let hf := successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv
    ∀ z : DividedAmbient G a c k F π, dividedComparison G a c k F π z = 0 →
      (@CompleteJacobianChart.KernelValueDifferentialZero A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
        (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
        _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
        _ _ _ _ P cfull e ε hfull η f hf
) (dividedRelationMap G a c k F π hπ u v j he cfull z)

omit [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- Construct the entire divided-kernel transport, separating its
concrete scalar statement from its coefficient proof. -/
theorem dividedRelation_kernel_transport
    (hu : IsUnit (chartCounit G a c hε u))
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
    (hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
      (selectedFinalEquations G a c k u v j i) = π * z)
    (hfull : IsUnit ((AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv)
      (MvPolynomial.aeval (rawPolynomialPresentation G a c u v π
        (selectedFinalEquations G a c k u v j)).val
        (LiteralDividedPresentation.bareMinor (rawPolynomialPresentation G a c u v π
          (selectedFinalEquations G a c k u v j)) cfull)))) :
    DividedRelationKernelTransport G a c k F hk π hker hπ hε u v j he cfull hu hvunit hdiv hfull := by
  letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  delta DividedRelationKernelTransport
  intro P ε e fraw η hf z hz
  let y : FullDividedFinal G a c k F π hπ u v :=
    algebraMap _ _ (algebraMap _ (Localization.Away
      (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)) z)
  have hxdata : ∃ x : AffineDilatation.Presentation A (Localization.Away v) π
      (selectedFinalEquations G a c k u v j),
      selectedFinalEquiv G a c k F π hπ u v j he
        (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j) x) = y :=
    selectedFinalRaw_preimage G a c k F π hπ u v j he y
  obtain ⟨x, hx⟩ := hxdata
  have hxzero : fraw x = 0 := successorRawMap_preimage G a c k F π hπ u v j he x y hx
    (successorFinalComparison_kernelCoefficient G a c k F π hπ u v z hz)
  have hn := dividedRelation_rawPreimage G a c k F π hπ u v j he cfull x z hx
  exact @CompleteJacobianChart.kernel_rawPreimage_zero A
    (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (SuccessorFinalOpen G a c k F π hπ u v)
    (FullJacobianOpen G a c k F π hπ u v j he cfull)
    _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
    _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
    _ _ _ _
    P cfull e ε hfull η fraw hf
    (dividedRelationMap G a c k F π hπ u v j he cfull z) x hn hxzero


/-- Derive the finite successor-kernel relation spans at the retained witnesses. -/
theorem adaptedRelationKernelNeighborhood_of_jacobian
    (h : AdaptedDividedJacobianNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr) :
    AdaptedRelationKernelNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr := by
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, haug, hcounit⟩ := h.2
  letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  let ε := AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
    (adaptedCounit G a c hε u hu v hvunit) hdiv
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  let e : CompleteJacobianChart.Open P cfull ≃ₐ[A]
      FullJacobianOpen G a c k F π hπ u v j he cfull :=
    fullJacobianEquiv G a c k F π hπ u v j he cfull
  let η := successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit
  let fraw := successorRawMap G a c k F π hπ u v j he
  have hf := successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv
  have hZero := dividedRelation_kernel_transport G a c k F hk π hker hπ hε
    u v j he cfull hu hvunit hdiv hfull
  have hZeroRaw := hZero
  refine ⟨h.1, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, ?_, ?_, hcounit⟩
  · refine (@LiteralDividedPresentation.relationKernelConclusion_of_kernelZero A (Localization.Away v) _ _ _
      _ _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
      π (selectedFinalEquations G a c k u v j) cfull ε hfull
      (FullJacobianOpen G a c k F π hπ u v j he cfull)
      (augmentedFullOpenRing G a c k F π hπ u v j he cfull)
      (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) e) fraw η hf
      (fun i => oldRelationMap G a c u v (oldKernelGenerators G a c i))
      (fun i => dividedRelationMap G a c k F π hπ u v j he cfull
      (dividedKernelGenerators G a c k F π hπirr hkmax hk hr i)) haug ?_
    intro i
    exact hZeroRaw _ (dividedKernelGenerators_spec G a c k F π hπirr hkmax hk hr i).2
  · exact fun z hz => (hZeroRaw z hz).2

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Each stage gives finite old/new relation spans in the same successor
kernel at its retained rank/unit-minor/full-open witnesses. -/
theorem geometricDilatationStage_adaptedRelationKernel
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
        ∃ hr : r + Module.finrank κ (κ ⊗[A] identityDifferential (A := A) B.carrier) =
            (SmoothCenterPresentation.finiteGenerators A B.carrier).1,
          Center.AdaptedRelationKernelNeighborhood G a c κ F D.reduction_surjective
            D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε
            D.uniformizer_irreducible
            (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm) hr := by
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
  obtain ⟨r, a, c, hε, hr, h⟩ := L.geometricDilatationStage_adaptedDividedJacobian D m
  exact ⟨r, a, c, hε, hr, Center.adaptedRelationKernelNeighborhood_of_jacobian _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩

end LocalDensityMass.BasedLattice
