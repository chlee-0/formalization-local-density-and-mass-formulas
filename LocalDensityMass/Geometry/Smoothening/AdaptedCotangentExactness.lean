import LocalDensityMass.Foundations.CotangentTheory.AdaptedSuccessorRelations
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
universe u
variable {A R T : Type u} [CommRing A] [CommRing R] [CommRing T]
 [Algebra A R] [Algebra A T]
variable (ε : R →ₐ[A] A) (η : T →ₐ[A] A) (f : R →ₐ[A] T)
 (hf : η.comp f = ε) (hs : Function.Surjective f)
include hs in
/-- Right exactness identifies the entire augmented kernel with ring-kernel differentials. No scalar flatness is assumed. -/
theorem map_kernel_eq_span : LinearMap.ker (map R ε η f hf) =
 Submodule.span A (d R ε '' (RingHom.ker f.toRingHom : Set R)) := by
 let P := Algebra.Extension.ofSurjective f hs
 letI : Algebra R T := f.toAlgebra
 letI : IsScalarTower A R T := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
 letI : Algebra R A := ε.toAlgebra
 letI : Algebra T A := η.toAlgebra
 letI : IsScalarTower R T A := IsScalarTower.of_algebraMap_eq' (by
   ext r
   exact (AlgHom.congr_fun hf r).symm)
 letI : _root_.Module T (Module T η) := by unfold Module; infer_instance
 letI : IsScalarTower T A (Module T η) := by unfold Module; infer_instance
 let C : A ⊗[T] (T ⊗[R] Ω[R⁄A]) ≃ₗ[A] Module R ε :=
   TensorProduct.AlgebraTensorModule.cancelBaseChange R T A A Ω[R⁄A]
 let L : A ⊗[T] (T ⊗[R] Ω[R⁄A]) →ₗ[A] Module T η :=
   (map R ε η f hf).comp C.toLinearMap
 let K : A ⊗[T] (T ⊗[R] Ω[R⁄A]) →ₗ[A] Module T η :=
   (KaehlerDifferential.mapBaseChange A R T).baseChange A
 let J : A ⊗[T] P.Cotangent →ₗ[A] A ⊗[T] (T ⊗[R] Ω[R⁄A]) :=
   P.cotangentComplex.baseChange A
 have he : Function.Exact J K :=
   _root_.lTensor_exact A P.exact_cotangentComplex_toKaehler P.toKaehler_surjective
 have hmap : (map R ε η f hf).comp C.toLinearMap = K := by
   change L = K
   apply TensorProduct.AlgebraTensorModule.ext
   intro a w
   induction w using TensorProduct.induction_on with
   | zero =>
     rw [TensorProduct.tmul_zero]
     exact L.map_zero.trans K.map_zero.symm
   | add w z hw hz =>
     rw [TensorProduct.tmul_add, L.map_add, K.map_add, hw, hz]
   | tmul t ω =>
     have hω : ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D A R)) := by
       rw [KaehlerDifferential.span_range_derivation]; trivial
     suffices ∀ t : T, (map R ε η f hf).comp C.toLinearMap (a ⊗ₜ[T] (t ⊗ₜ[R] ω)) =
       ((KaehlerDifferential.mapBaseChange A R T).baseChange A) (a ⊗ₜ[T] (t ⊗ₜ[R] ω)) from this t
     induction hω using Submodule.span_induction with
     | mem ω hω =>
       obtain ⟨r, rfl⟩ := hω
       intro t
       have hd : C (a ⊗ₜ[T] (t ⊗ₜ[R] KaehlerDifferential.D A R r)) =
           (η t * a) • d R ε r := by
         have hcancel : C (a ⊗ₜ[T] (t ⊗ₜ[R] KaehlerDifferential.D A R r)) =
             (η t * a) ⊗ₜ[R] KaehlerDifferential.D A R r :=
           TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R T A a
             (KaehlerDifferential.D A R r) t
         refine hcancel.trans ?_
         change (η t * a) ⊗ₜ[R] _ = ((η t * a) * 1) ⊗ₜ[R] _
         rw [mul_one]
       change (map R ε η f hf) (C _) = _
       rw [hd, map_smul, map_d, LinearMap.baseChange_tmul,
         KaehlerDifferential.mapBaseChange_tmul]
       rw [KaehlerDifferential.map_D]
       change ((η t * a) * 1) ⊗ₜ[T] KaehlerDifferential.D A T (f r) =
         a ⊗ₜ[T] (t • KaehlerDifferential.D A T (f r))
       rw [mul_one, ← TensorProduct.smul_tmul]
       rfl
     | zero =>
       intro t
       change L (a ⊗ₜ[T] (t ⊗ₜ[R] (0 : Ω[R⁄A]))) = K _
       rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero]
       exact L.map_zero.trans K.map_zero.symm
     | add ω θ _ _ hω hθ =>
       intro t
       change L (a ⊗ₜ[T] (t ⊗ₜ[R] (ω + θ))) = K _
       rw [TensorProduct.tmul_add, TensorProduct.tmul_add, L.map_add, K.map_add]
       exact congrArg₂ (· + ·) (hω t) (hθ t)
     | smul r ω _ hω =>
       intro t
       rw [← TensorProduct.smul_tmul]
       exact hω _
 have hc : LinearMap.ker (map R ε η f hf) =
   (LinearMap.range J).map C.toLinearMap := by
   rw [← he.linearMap_ker_eq, ← hmap]
   ext x
   simp only [Submodule.mem_map, LinearMap.mem_ker]
   constructor
   · intro hx
     refine ⟨C.symm x, ?_, C.apply_symm_apply x⟩
     change (map R ε η f hf) (C (C.symm x)) = 0
     exact (congrArg (fun y => (map R ε η f hf) y) (C.apply_symm_apply x)).trans hx
   · rintro ⟨y, hy, rfl⟩
     exact hy
 rw [hc]
 -- describe image from kernel classes
 have hspan : Submodule.span T (Set.range (fun z : P.ker => Algebra.Extension.Cotangent.mk z)) = ⊤ := by
   apply top_unique
   intro x _
   obtain ⟨z, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective (P := P) x
   exact Submodule.subset_span ⟨z, rfl⟩
 have ht := congrArg (fun p : Submodule T P.Cotangent => p.baseChange A) hspan
 rw [Submodule.baseChange_span, Submodule.baseChange_top] at ht
 rw [← Submodule.map_top J, ← ht, Submodule.map_span,
     Submodule.map_span]
 congr 1
 rw [Set.image_image, Set.image_image, ← Set.range_comp]
 change Set.range (fun z : P.ker => C (J
   (1 ⊗ₜ[T] Algebra.Extension.Cotangent.mk z))) = _
 have hlaw (z : P.ker) : C (J
   (1 ⊗ₜ[T] Algebra.Extension.Cotangent.mk z)) = d R ε z.val := by
   have hJ : J (1 ⊗ₜ[T] Algebra.Extension.Cotangent.mk z) =
       (1 : A) ⊗ₜ[T] ((1 : T) ⊗ₜ[R] KaehlerDifferential.D A R z.val) := by
     change (P.cotangentComplex.baseChange A) _ = _
     rw [LinearMap.baseChange_tmul, Algebra.Extension.cotangentComplex_mk]
     rfl
   have hC : C ((1 : A) ⊗ₜ[T] ((1 : T) ⊗ₜ[R] KaehlerDifferential.D A R z.val)) =
       (1 : A) ⊗ₜ[R] KaehlerDifferential.D A R z.val :=
     (TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R T A (1 : A)
       (KaehlerDifferential.D A R z.val) (1 : T)).trans
       (congrArg (fun a : A => a ⊗ₜ[R] KaehlerDifferential.D A R z.val) (one_smul T (1 : A)))
   exact (congrArg (fun y => C y) hJ).trans hC
 simp_rw [hlaw]
 ext x
 simp only [Set.mem_range, Set.mem_image]
 constructor
 · rintro ⟨z, rfl⟩
   exact ⟨z.val, z.property, rfl⟩
 · rintro ⟨z, hz, rfl⟩
   exact ⟨⟨z, hz⟩, rfl⟩
end LocalDensityMass.AffineEtaleReduction.IdentityDifferential
namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
universe u
variable {A R T : Type u} [CommRing A] [CommRing R] [CommRing T]
 [Algebra A R] [Algebra A T]
/-- A generating family gives exact finite relation coordinates. -/
theorem map_kernel_eq_span_generators (ε : R →ₐ[A] A) (η : T →ₐ[A] A)
    (f : R →ₐ[A] T) (hf : η.comp f = ε) (hs : Function.Surjective f)
    {K : Type*} (x : K → R) (hx : Ideal.span (Set.range x) = RingHom.ker f.toRingHom) :
    LinearMap.ker (map R ε η f hf) = Submodule.span A (Set.range (fun i => d R ε (x i))) := by
  rw [map_kernel_eq_span ε η f hf hs, ← hx]
  apply ideal_differential_span
  intro i
  have hxi : f (x i) = 0 := hx.le (Ideal.subset_span ⟨i, rfl⟩)
  rw [← AlgHom.congr_fun hf (x i), AlgHom.comp_apply, hxi, map_zero]
end LocalDensityMass.AffineEtaleReduction.IdentityDifferential

namespace LocalDensityMass.CompleteJacobianChart
open AffineEtaleReduction
universe u
variable {A R T S : Type u} [CommRing A] [CommRing R] [CommRing T] [CommRing S]
 [Algebra A R] [Algebra A T] [Algebra A S]
variable {ι ρ : Type*} [Finite ι] [Fintype ρ] [DecidableEq ρ]
variable (Q : Algebra.Presentation A R ι ρ) (c : ρ ↪ ι) (ε : R →ₐ[A] A)
 (hε : IsUnit (ε (MvPolynomial.aeval Q.val (LiteralDividedPresentation.bareMinor Q c))))
 (f : R →ₐ[A] T) (η : T →ₐ[A] A) (hf : η.comp f = ε) (e : Open Q c ≃ₐ[A] S)
omit [Finite ι] in
/-- Surjectivity survives the genuine full-minor comparison. -/
theorem successorComparison_surjective (hs : Function.Surjective f) :
    Function.Surjective (successorComparison Q c f e) :=
by
  have hloc : Function.Surjective (AugmentedLocalizationComparison.comparison f
      (MvPolynomial.aeval Q.val (LiteralDividedPresentation.bareMinor Q c))) :=
    IsLocalization.Away.mapₐ_surjective_of_surjective _ hs
  exact hloc.comp e.symm.surjective

/-- The full-minor identity kernel uses the entire localized ring kernel. -/
def KernelConclusion : Prop :=
  Function.Surjective (successorDifferential Q c ε hε f η hf e) ∧
  LinearMap.ker (successorDifferential Q c ε hε f η hf e) =
    Submodule.span A (IdentityDifferential.d S (transportedCounit Q c ε hε e) ''
      (RingHom.ker (successorComparison Q c f e).toRingHom : Set S))

omit [Finite ι] in
/-- Derived exactness retains the point and full-minor maps. -/
theorem kernelConclusion (hs : Function.Surjective f) : KernelConclusion Q c ε hε f η hf e := by
  let C := AugmentedLocalizationComparison.targetCotangentEquiv f ε η hf _ hε
  let g := IdentityDifferential.map S (transportedCounit Q c ε hε e)
    (successorPoint Q c ε hε f η hf) (successorComparison Q c f e)
    (successorPoint_square Q c ε hε f η hf e)
  have hg := IdentityDifferential.map_surjective S (transportedCounit Q c ε hε e)
    (successorPoint Q c ε hε f η hf) (successorComparison Q c f e)
    (successorPoint_square Q c ε hε f η hf e)
    (successorComparison_surjective Q c f e hs)
  have hk := IdentityDifferential.map_kernel_eq_span (transportedCounit Q c ε hε e)
    (successorPoint Q c ε hε f η hf) (successorComparison Q c f e)
    (successorPoint_square Q c ε hε f η hf e)
    (successorComparison_surjective Q c f e hs)
  refine ⟨C.surjective.comp hg, ?_⟩
  change LinearMap.ker (C.toLinearMap.comp g) = _
  have hcg : LinearMap.ker (C.toLinearMap.comp g) = LinearMap.ker g := by
    ext x
    change C (g x) = 0 ↔ g x = 0
    exact C.map_eq_zero_iff
  exact hcg.trans hk
end LocalDensityMass.CompleteJacobianChart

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
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))


variable (u : Ambient G a c) (v : CoordinateAmbient G a c u)
  {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
  (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
    AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
  (cfull : (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin s)))) ↪
    (Fin d ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Fin N)))))

attribute [local instance] successorUOpenRing successorUOpenAlgebra
  successorFinalOpenRing successorFinalOpenAlgebra


omit [Fintype k] in
/-- Raw comparison surjectivity is derived from saturation and both successor localizations. -/
theorem successorRawMap_surjective :
    Function.Surjective (successorRawMap G a c k F π hπ u v j he) := by
  have hs0 : Function.Surjective (dividedSuccessorComparison G a c k F π hπ) :=
    (dividedEquiv G a c k F π hπ).surjective.comp
      (dividedComparison_surjective G a c k F π hπ)
  let δ := AffineDilatation.comparison A F _ π (centerGenerators G a c k) u
  have hsu := IsLocalization.Away.mapₐ_surjective_of_surjective
    (Aₚ := Localization.Away δ)
    (Bₚ := Localization.Away (dividedSuccessorComparison G a c k F π hπ δ)) δ hs0
  let w := dividedFinalDenominator G a c k F π hπ u v
  have hsf := IsLocalization.Away.mapₐ_surjective_of_surjective
    (f := successorUComparison G a c k F π hπ u)
    (Aₚ := Localization.Away w)
    (Bₚ := Localization.Away (successorUComparison G a c k F π hπ u w)) w hsu
  exact hsf.comp ((selectedFinalEquiv G a c k F π hπ u v j he).surjective.comp
    (FlatClosure.quotientMap_surjective A F
      (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j))))

omit [Algebra.FiniteType A B] in
/-- The old comparison kernel is exactly its finite equation differential span. -/
theorem oldComparison_kernel_exact :
    LinearMap.ker (comparisonDifferential G a c (counit (A := A) B) hε) =
      Submodule.span A (Set.range (fun i => IdentityDifferential.d (Ambient G a c)
        (chartCounit G a c hε) (oldKernelGenerators G a c i))) :=
  IdentityDifferential.map_kernel_eq_span_generators _ _ _ rfl
    (comparison_surjective G a c) _ (oldKernelGenerators_span G a c)

variable [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (hπirr : Irreducible π)
  (hkmax : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
  (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)

/-- The new cotangent kernel uses all pi-power-saturated divided equations. -/
theorem dividedComparison_kernel_exact :
    LinearMap.ker (IdentityDifferential.map (DividedAmbient G a c k F π)
      (dividedPoint G a c k F hk π hker hπ hε)
      (successorOpenPoint G a c k F hk π hker hπ hε)
      (dividedSuccessorComparison G a c k F π hπ) rfl) =
    Submodule.span A (IdentityDifferential.d (DividedAmbient G a c k F π)
      (dividedPoint G a c k F hk π hker hπ hε) ''
      {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range
        (dividedKernelGenerators G a c k F π hπirr hkmax hk hr))}) := by
  have h := IdentityDifferential.map_kernel_eq_span
    (dividedPoint G a c k F hk π hker hπ hε)
    (successorOpenPoint G a c k F hk π hker hπ hε)
    (dividedSuccessorComparison G a c k F π hπ) rfl
    ((dividedEquiv G a c k F π hπ).surjective.comp
      (dividedComparison_surjective G a c k F π hπ))
  refine h.trans ?_
  congr 2
  ext z
  exact dividedSuccessorComparison_finiteKernel_iff G a c k F π hπirr hkmax hk hr z

/-- Exact entire kernels at the same retained complete-minor witnesses. -/
def AdaptedExactKernelNeighborhood : Prop :=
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
            _ _ _ _ P cfull efull εraw hfull εT f hf)
            (dividedRelationMap G a c k F π hπ u v j he cfull z)) ∧
        @CompleteJacobianChart.KernelConclusion A
          (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
          (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
          _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
          _ _ _ _ P cfull εraw hfull f εT hf efull ∧
        LiteralDividedPresentation.oldCounit π (selectedFinalEquations G a c k u v j) εraw =
          adaptedCounit G a c hε u hu v hvunit


/-- Retain all old/new rows and witnesses, and derive entire final cotangent exactness. -/
theorem adaptedExactKernelNeighborhood_of_relations
    (h : AdaptedRelationKernelNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr) :
    AdaptedExactKernelNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr := by
  have hbase := h.1
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, hrows, hzero, hcounit⟩ := h.2
  letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  have hk := @CompleteJacobianChart.kernelConclusion A
        (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
        (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
        _ _ _ instS _ _ algS _ _ _ _
        (rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)) cfull
        (AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
          (adaptedCounit G a c hε u hu v hvunit) hdiv) hfull
        (successorRawMap G a c k F π hπ u v j he)
        (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
        (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
        (fullJacobianEquiv G a c k F π hπ u v j he cfull)
        (successorRawMap_surjective G a c k F π hπ u v j he)
  dsimp (config := { proj := false }) only [AdaptedExactKernelNeighborhood]
  with_reducible refine ⟨hbase, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, ?_, ?_, ?_, ?_⟩
  · with_reducible exact hrows
  · with_reducible exact hzero
  · with_reducible exact hk
  · with_reducible exact hcounit

end LocalDensityMass.IdentityJacobianChart.Center
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Each stage gives entire successor cotangent exactness at same retained identity witnesses. -/
theorem geometricDilatationStage_adaptedCotangentExactness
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
          Center.AdaptedExactKernelNeighborhood G a c κ F D.reduction_surjective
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
  obtain ⟨r, a, c, hε, hr, h⟩ := L.geometricDilatationStage_adaptedRelationKernel D m
  exact ⟨r, a, c, hε, hr, Center.adaptedExactKernelNeighborhood_of_relations _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩

end LocalDensityMass.BasedLattice
