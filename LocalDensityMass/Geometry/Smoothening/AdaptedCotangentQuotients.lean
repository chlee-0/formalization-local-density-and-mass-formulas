import LocalDensityMass.Foundations.CotangentTheory.AdaptedRelationTransport

/-! Identity modules as quotients by their entire relation submodules.
No finite divided span is substituted for the saturated successor relations. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.IdentityRelationQuotient
variable {A M N : Type*} [CommRing A] [AddCommGroup M] [AddCommGroup N]
  [Module A M] [Module A N]

/-- The first isomorphism theorem retains the literal map on every class. -/
def equiv (f : M →ₗ[A] N) (hs : Function.Surjective f)
    (K : Submodule A M) (hk : LinearMap.ker f = K) : (M ⧸ K) ≃ₗ[A] N :=
  (Submodule.quotEquivOfEq K (LinearMap.ker f) hk.symm).trans
    (f.quotKerEquivOfSurjective hs)

theorem equiv_mk (f : M →ₗ[A] N) (hs : Function.Surjective f)
    (K : Submodule A M) (hk : LinearMap.ker f = K) (x : M) :
    equiv f hs K hk (Submodule.Quotient.mk x) = f x := by
  simp only [equiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- Inverse basis coordinates identify the exact coordinate relation kernel. -/
theorem coordinate_kernel {I Z : Type*} (b : Module.Basis I A M)
    (f : M →ₗ[A] N) (X : Set Z) (v : Z → M)
    (hk : LinearMap.ker f = Submodule.span A (v '' X)) :
    LinearMap.ker (f.comp b.repr.symm.toLinearMap) =
      Submodule.span A ((fun z => b.repr (v z)) '' X) := by
  rw [LinearMap.ker_comp, ← Submodule.map_equiv_eq_comap_symm b.repr,
    hk, Submodule.map_span, Set.image_image]
  rfl

/-- Coefficient cotangents are quotients in ANY retained identity basis. -/
def coordinateEquiv {I Z : Type*} (b : Module.Basis I A M)
    (f : M →ₗ[A] N) (hs : Function.Surjective f) (X : Set Z) (v : Z → M)
    (hk : LinearMap.ker f = Submodule.span A (v '' X)) :
    ((I →₀ A) ⧸ Submodule.span A ((fun z => b.repr (v z)) '' X)) ≃ₗ[A] N :=
  equiv (f.comp b.repr.symm.toLinearMap) (hs.comp b.repr.symm.surjective) _
    (coordinate_kernel b f X v hk)

theorem coordinateEquiv_mk {I Z : Type*} (b : Module.Basis I A M)
    (f : M →ₗ[A] N) (hs : Function.Surjective f) (X : Set Z) (v : Z → M)
    (hk : LinearMap.ker f = Submodule.span A (v '' X)) (x : M) :
    coordinateEquiv b f hs X v hk (Submodule.Quotient.mk (b.repr x)) = f x := by
  rw [coordinateEquiv, equiv_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

/-- A linear equivalence restricts to the torsion submodules. -/
def torsionEquiv (e : M ≃ₗ[A] N) : Submodule.torsion A M ≃ₗ[A] Submodule.torsion A N :=
  LinearEquiv.ofLinear (TorsionComparison.map e.toLinearMap)
    (TorsionComparison.map e.symm.toLinearMap)
    (by ext x; exact e.apply_symm_apply x)
    (by ext x; exact e.symm_apply_apply x)

theorem torsion_length_eq (e : M ≃ₗ[A] N) :
    Module.length A (Submodule.torsion A M) = Module.length A (Submodule.torsion A N) :=
  (torsionEquiv e).length_eq

/-- Exact quotient identification, classes, and torsion length equality.
This is an equality with the module, not a strict length comparison. -/
def Conclusion {Z : Type*} (f : M →ₗ[A] N) (X : Set Z) (v : Z → M) : Prop :=
  ∀ (I : Type) (b : Module.Basis I A M),
    ∃ e : ((I →₀ A) ⧸ Submodule.span A ((fun z => b.repr (v z)) '' X)) ≃ₗ[A] N,
      (∀ x : M, e (Submodule.Quotient.mk (b.repr x)) = f x) ∧
      Module.length A (Submodule.torsion A
        ((I →₀ A) ⧸ Submodule.span A ((fun z => b.repr (v z)) '' X))) =
        Module.length A (Submodule.torsion A N)

theorem conclusion {Z : Type*} (f : M →ₗ[A] N) (hs : Function.Surjective f)
    (X : Set Z) (v : Z → M) (hk : LinearMap.ker f = Submodule.span A (v '' X)) :
    Conclusion f X v :=
  fun _ b => ⟨coordinateEquiv b f hs X v hk, coordinateEquiv_mk b f hs X v hk,
    torsion_length_eq (coordinateEquiv b f hs X v hk)⟩

end LocalDensityMass.IdentityRelationQuotient

namespace LocalDensityMass.CompleteJacobianChart
open AffineEtaleReduction
universe u
variable {A R T S U : Type u} [CommRing A] [CommRing R] [CommRing T] [CommRing S]
  [Algebra A R] [Algebra A T] [Algebra A S]
variable {ι ρ : Type*} [Fintype ρ] [DecidableEq ρ]
variable (Q : Algebra.Presentation A R ι ρ) (c : ρ ↪ ι) (ε : R →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval Q.val (LiteralDividedPresentation.bareMinor Q c))))
  (f : R →ₐ[A] T) (η : T →ₐ[A] A) (hf : η.comp f = ε) (e : Open Q c ≃ₐ[A] S)
  (coeff : U → S) (X : Set U)

/-- The same quotient, class values and torsion-length equality at the point. -/
def QuotientConclusion : Prop :=
  IdentityRelationQuotient.Conclusion (successorDifferential Q c ε hε f η hf e) X
    (fun z => IdentityDifferential.d S (transportedCounit Q c ε hε e) (coeff z))

/-- This comparison is definitionally the entire quotient conclusion. -/
theorem quotientConclusion_iff : QuotientConclusion Q c ε hε f η hf e coeff X ↔
    IdentityRelationQuotient.Conclusion (successorDifferential Q c ε hε f η hf e) X
      (fun z => IdentityDifferential.d S (transportedCounit Q c ε hε e) (coeff z)) := Iff.rfl

/-- Own exactness and whole relation transport derive the coordinate quotient. -/
theorem quotientConclusion (hk : KernelConclusion Q c ε hε f η hf e)
    (ht : RelationTransportConclusion Q c ε hε f η hf e coeff X) :
    QuotientConclusion Q c ε hε f η hf e coeff X :=
  IdentityRelationQuotient.conclusion _ hk.1 X _ ht.1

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



omit [Algebra.FiniteType A B] in
/-- The literal two-open coefficient differential is the inverse of the
retained augmented localization equivalence. -/
theorem oldRelationDifferential_eq (hu : IsUnit (chartCounit G a c hε u))
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    IdentityDifferential.map (Ambient G a c) (chartCounit G a c hε)
      (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v)
      (oldRelationMap_point G a c hε u v hu hvunit) =
      (adaptedCotangentEquiv G a c hε u hu v hvunit).symm.toLinearMap := by
  apply IdentityDifferential.linearMap_ext
  intro x
  apply (adaptedCotangentEquiv G a c hε u hu v hvunit).injective
  rw [IdentityDifferential.map_d, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  exact adaptedCotangentEquiv_d G a c hε u hu v hvunit x

omit [Algebra.FiniteType A B] in
/-- The final OLD augmented module maps to the group cotangent. -/
def oldFinalDifferential (hu : IsUnit (chartCounit G a c hε u))
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    IdentityDifferential.Module (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit) →ₗ[A]
      IdentityDifferential.Module B (counit (A := A) B) :=
  (chartDifferential G a c (counit (A := A) B) hε).comp
    (adaptedCotangentEquiv G a c hε u hu v hvunit).toLinearMap

omit [Algebra.FiniteType A B] in
theorem oldFinalDifferential_surjective (hu : IsUnit (chartCounit G a c hε u))
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    Function.Surjective (oldFinalDifferential G a c hε u v hu hvunit) :=
  (chartDifferential_surjective G a c (counit (A := A) B) hε).comp
    (adaptedCotangentEquiv G a c hε u hu v hvunit).surjective

omit [Algebra.FiniteType A B] in
/-- The final OLD kernel consists of the transported finite equations. -/
theorem oldFinalDifferential_kernel (hu : IsUnit (chartCounit G a c hε u))
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    LinearMap.ker (oldFinalDifferential G a c hε u v hu hvunit) =
      Submodule.span A ((fun x => IdentityDifferential.d (Localization.Away v)
        (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v x)) ''
        Set.range (oldKernelGenerators G a c)) := by
  have hc : LinearMap.ker (chartDifferential G a c (counit (A := A) B) hε) =
      LinearMap.ker (comparisonDifferential G a c (counit (A := A) B) hε) := by
    ext x
    change originalCotangentEquiv G a c (counit (A := A) B) hε
      (comparisonDifferential G a c (counit (A := A) B) hε x) = 0 ↔ _
    exact (originalCotangentEquiv G a c (counit (A := A) B) hε).map_eq_zero_iff
  have he := Submodule.map_equiv_eq_comap_symm
    (adaptedCotangentEquiv G a c hε u hu v hvunit).symm
    (LinearMap.ker (comparisonDifferential G a c (counit (A := A) B) hε))
  simp only [LinearEquiv.symm_symm] at he
  let D : IdentityDifferential.Module (Ambient G a c) (chartCounit G a c hε) →ₗ[A]
      IdentityDifferential.Module B (counit (A := A) B) :=
    chartDifferential G a c (counit (A := A) B) hε
  let E : IdentityDifferential.Module (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit) ≃ₗ[A]
      IdentityDifferential.Module (Ambient G a c) (chartCounit G a c hε) :=
    adaptedCotangentEquiv G a c hε u hu v hvunit
  have hcD : LinearMap.ker D = LinearMap.ker (comparisonDifferential G a c (counit (A := A) B) hε) := hc
  have hcomp : LinearMap.ker (oldFinalDifferential G a c hε u v hu hvunit) =
      Submodule.comap E.toLinearMap
        (LinearMap.ker (comparisonDifferential G a c (counit (A := A) B) hε)) :=
    (LinearMap.ker_comp E.toLinearMap D).trans
      (congrArg (fun K => Submodule.comap E.toLinearMap K) hcD)
  have hmap : LinearMap.ker (oldFinalDifferential G a c hε u v hu hvunit) =
      Submodule.map (adaptedCotangentEquiv G a c hε u hu v hvunit).symm.toLinearMap
        (LinearMap.ker (comparisonDifferential G a c (counit (A := A) B) hε)) :=
    hcomp.trans he.symm
  have hm := congrArg
    (fun f : IdentityDifferential.Module (Ambient G a c) (chartCounit G a c hε) →ₗ[A]
        IdentityDifferential.Module (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit) =>
      Submodule.map f (LinearMap.ker (comparisonDifferential G a c (counit (A := A) B) hε)))
    (oldRelationDifferential_eq G a c hε u v hu hvunit)
  exact hmap.trans (hm.symm.trans ((oldRelation_kernel_transport G a c hε u v hu hvunit).trans (by
    congr 1
    exact Set.range_comp (fun x => IdentityDifferential.d (Localization.Away v)
      (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v x))
      (oldKernelGenerators G a c))))

omit [Algebra.FiniteType A B] in
/-- Quotient classes retain literal old-coordinate differentials. -/
theorem oldFinalDifferential_coordinate (hu : IsUnit (chartCounit G a c hε u))
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) (x : Ambient G a c) :
    oldFinalDifferential G a c hε u v hu hvunit
      (IdentityDifferential.d (Localization.Away v) (adaptedCounit G a c hε u hu v hvunit)
        (oldRelationMap G a c u v x)) =
      chartDifferential G a c (counit (A := A) B) hε
        (IdentityDifferential.d (Ambient G a c) (chartCounit G a c hε) x) := by
  exact congrArg (chartDifferential G a c (counit (A := A) B) hε)
    (adaptedCotangentEquiv_d G a c hε u hu v hvunit x)

omit [Algebra.FiniteType A B] in
/-- The OLD source-group module is the coordinate quotient by all its
finite equation rows, in every retained basis. -/
theorem oldFinalQuotientConclusion (hu : IsUnit (chartCounit G a c hε u))
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    IdentityRelationQuotient.Conclusion (oldFinalDifferential G a c hε u v hu hvunit)
      (Set.range (oldKernelGenerators G a c))
      (fun x => IdentityDifferential.d (Localization.Away v)
        (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v x)) :=
  IdentityRelationQuotient.conclusion _ (oldFinalDifferential_surjective G a c hε u v hu hvunit)
    _ _ (oldFinalDifferential_kernel G a c hε u v hu hvunit)

variable [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
variable (hπirr : Irreducible π)
  (hkmax : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
  (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)

/-- Exact entire kernels at the same retained complete-minor witnesses. -/
def AdaptedQuotientNeighborhood : Prop :=
  AdaptedTransportedKernelNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr ∧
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
        let efull : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
          fullJacobianEquiv G a c k F π hπ u v j he cfull
        (@LiteralDividedPresentation.RelationKernelConclusion A (Localization.Away v) _ _ _
          _ _ _ _ _ _ _ _ (finalPolynomialPresentation G a c u v)
          π (selectedFinalEquations G a c k u v j) cfull εraw hfull
          (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) efull) f εT hf
          (fun i => oldRelationMap G a c u v (oldKernelGenerators G a c i))
          (fun i => dividedRelationMap G a c k F π hπ u v j he cfull
            (dividedKernelGenerators G a c k F π hπirr hkmax hk hr i)) ∧
        IdentityRelationQuotient.Conclusion (oldFinalDifferential G a c hε u v hu hvunit)
          (Set.range (oldKernelGenerators G a c))
          (fun x => IdentityDifferential.d (Localization.Away v)
            (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v x)) ∧
        @CompleteJacobianChart.QuotientConclusion A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) (DividedAmbient G a c k F π)
          _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull f εT hf efull
          (dividedRelationMap G a c k F π hπ u v j he cfull)
          {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range
            (dividedKernelGenerators G a c k F π hπirr hkmax hk hr))} ∧
        LiteralDividedPresentation.oldCounit π (selectedFinalEquations G a c k u v j) εraw =
          adaptedCounit G a c hε u hu v hvunit


/-- Coordinate quotients and their torsion lengths are derived at the
same retained witnesses. No quotient identification is supplied. -/
theorem adaptedQuotientNeighborhood_of_transport
    (h : AdaptedTransportedKernelNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr) :
    AdaptedQuotientNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr := by
  have hbase := h
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, hrows, hzero, hkernel, ht, hold, hcounit⟩ := h.2
  letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  have hnew := @CompleteJacobianChart.quotientConclusion A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) (DividedAmbient G a c k F π)
    _ _ _ instS _ _ algS _ _ _ _
    (rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)) cfull
    (AdaptedMinorLocalization.rawCounit A _ π (selectedFinalEquations G a c k u v j)
      (adaptedCounit G a c hε u hu v hvunit) hdiv) hfull
    (successorRawMap G a c k F π hπ u v j he)
    (successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit)
    (successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv)
    (fullJacobianEquiv G a c k F π hπ u v j he cfull)
    (dividedRelationMap G a c k F π hπ u v j he cfull)
    {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range
      (dividedKernelGenerators G a c k F π hπirr hkmax hk hr))} hkernel ht
  have hqo := oldFinalQuotientConclusion G a c hε u v hu hvunit
  dsimp (config := { proj := false }) only [AdaptedQuotientNeighborhood]
  with_reducible refine ⟨hbase, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, ?_, ?_, ?_, ?_⟩
  · with_reducible exact hrows
  · with_reducible exact hqo
  · with_reducible exact hnew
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

/-- Each stage gives coordinate cotangent quotients and torsion-length equalities at same retained identity witnesses. -/
theorem geometricDilatationStage_adaptedCotangentQuotients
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
          Center.AdaptedQuotientNeighborhood G a c κ F D.reduction_surjective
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
  obtain ⟨r, a, c, hε, hr, h⟩ := L.geometricDilatationStage_adaptedRelationTransport D m
  exact ⟨r, a, c, hε, hr, Center.adaptedQuotientNeighborhood_of_transport _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩

end LocalDensityMass.BasedLattice
