import LocalDensityMass.Geometry.Smoothening.AdaptedCotangentExactness

/-! Transport entire relation ideals through the identity opens.
The finite divided ideal is never replaced by its saturation. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
universe u
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S]

/-- Leibniz identifies differentials of an extended ideal with the images of
all its elements, when their point values vanish. -/
theorem mapped_ideal_differential_span (ε : S →ₐ[A] A) (f : R →ₐ[A] S)
    (J : Ideal R) (hJ : ∀ x ∈ J, ε (f x) = 0) :
    Submodule.span A (d S ε '' (J.map f.toRingHom : Set S)) =
      Submodule.span A ((fun x => d S ε (f x)) '' (J : Set R)) := by
  have hspan : Ideal.span (Set.range (fun x : J => (x : R))) = J := by
    rw [Subtype.range_coe_subtype]
    exact Ideal.span_eq J
  have hmapped : J.map f.toRingHom = Ideal.span (Set.range (fun x : J => f x)) := by
    calc
      J.map f.toRingHom = (Ideal.span (Set.range (fun x : J => (x : R)))).map f.toRingHom := congrArg (Ideal.map f.toRingHom) hspan.symm
      _ = _ := by rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [hmapped]
  have h := ideal_differential_span ε (fun x : J => f x) (fun x => hJ x x.property)
  refine h.trans ?_
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩


/-- Compatible coefficient maps transport complete differential spans
by their values. -/
theorem map_differential_span (ε : R →ₐ[A] A) (η : S →ₐ[A] A)
    (f : R →ₐ[A] S) (hf : η.comp f = ε) (X : Set R) :
    (Submodule.span A (d R ε '' X)).map (map R ε η f hf) =
      Submodule.span A ((fun x => d S η (f x)) '' X) := by
  rw [Submodule.map_span, Set.image_image]
  congr 1
  exact Set.image_congr (fun x _ => map_d R ε η f hf x)

/-- Basis coordinates retain an entire relation-kernel description. -/
theorem kernel_basis_coordinates {M : Type*} [AddCommGroup M] [_root_.Module A M]
    {I K : Type*} (b : _root_.Module.Basis I A M) (J : Set K) (v : K → M)
    (P : Submodule A M) (hP : P = Submodule.span A (v '' J)) :
    P.map b.repr.toLinearMap = Submodule.span A ((fun x => b.repr (v x)) '' J) := by
  rw [hP, Submodule.map_span, Set.image_image]
  rfl


/-- Exact cotangent kernels retain all elements of an extended ring ideal. -/
theorem kernel_span_of_mapped_ring_kernel {T : Type u} [CommRing T] [Algebra A T]
    {M : Type*} [AddCommGroup M] [_root_.Module A M]
    (ε : S →ₐ[A] A) (η : T →ₐ[A] A) (q : S →ₐ[A] T) (hq : η.comp q = ε)
    (f : R →ₐ[A] S) (J : Ideal R) (hk : RingHom.ker q.toRingHom = J.map f.toRingHom)
    (g : Module S ε →ₗ[A] M)
    (hg : LinearMap.ker g = Submodule.span A (d S ε '' (RingHom.ker q.toRingHom : Set S))) :
    LinearMap.ker g = Submodule.span A ((fun z => d S ε (f z)) '' (J : Set R)) := by
  refine hg.trans ((congrArg (fun K : Ideal S => Submodule.span A (d S ε '' (K : Set S))) hk).trans ?_)
  apply mapped_ideal_differential_span
  intro z hz
  have hzq : q (f z) = 0 := hk.symm.le (Ideal.mem_map_of_mem _ hz)
  rw [← AlgHom.congr_fun hq (f z), AlgHom.comp_apply, hzq, map_zero]

end LocalDensityMass.AffineEtaleReduction.IdentityDifferential
namespace LocalDensityMass.AugmentedLocalizationComparison
universe u
variable {A R T : Type u} [CommRing A] [CommRing R] [CommRing T]
  [Algebra A R] [Algebra A T]
/-- The entire ring kernel, including torsion-saturated relations, extends
through a coefficient localization. -/
theorem comparison_kernel (f : R →ₐ[A] T) (d : R) :
    RingHom.ker (comparison f d).toRingHom =
      (RingHom.ker f.toRingHom).map (algebraMap R (Localization.Away d)) :=
  LocalizedCenterRelations.kernel_eq_map f.toRingHom d _ _
    (comparison f d).toRingHom (comparison_coefficient f d)

/-- Two coefficient localizations preserve the complete ideal, not just its
chosen generators. -/
theorem twice_comparison_kernel (f : R →ₐ[A] T) (d : R) (v : Localization.Away d) :
    RingHom.ker (comparison (comparison f d) v).toRingHom =
      (RingHom.ker f.toRingHom).map
        (((IsScalarTower.toAlgHom A (Localization.Away d) (Localization.Away v)).comp
          (IsScalarTower.toAlgHom A R (Localization.Away d))).toRingHom) := by
  rw [comparison_kernel, comparison_kernel, Ideal.map_map]
  rfl

/-- Algebra-hom coefficient laws give the entire localized ring kernel without
unfolding a concrete nested map's ring-hom projections. -/
theorem localized_algebra_kernel {S U : Type u} [CommRing S] [CommRing U]
    [Algebra A S] [Algebra A U] (f : R →ₐ[A] T) (d : R)
    [Algebra R S] [IsLocalization.Away d S]
    [Algebra T U] [IsLocalization.Away (f d) U]
    (q : S →ₐ[A] U) (hq : ∀ x : R, q (algebraMap R S x) = algebraMap T U (f x)) :
    RingHom.ker q.toRingHom = (RingHom.ker f.toRingHom).map (algebraMap R S) :=
  LocalizedCenterRelations.kernel_eq_map f.toRingHom d S U q.toRingHom hq

/-- The coefficient equation for the same two scalar maps. -/
def CoefficientLaw {S U : Type u} [CommRing S] [CommRing U]
    [Algebra A S] [Algebra A U] [Algebra R S] [Algebra T U]
    (f : R →ₐ[A] T) (q : S →ₐ[A] U) (x : R) : Prop :=
  q.toFun (algebraMap R S x) = algebraMap T U (f x)

/-- No additional compatibility premise is introduced by the equation predicate. -/
theorem coefficientLaw_iff {S U : Type u} [CommRing S] [CommRing U]
    [Algebra A S] [Algebra A U] [Algebra R S] [Algebra T U]
    (f : R →ₐ[A] T) (q : S →ₐ[A] U) (x : R) :
    CoefficientLaw f q x ↔ q.toFun (algebraMap R S x) = algebraMap T U (f x) := Iff.rfl

/-- The same localized-kernel theorem with the algebra-hom function projection. -/
theorem localized_algebra_kernel_toFun {S U : Type u} [CommRing S] [CommRing U]
    [Algebra A S] [Algebra A U] (f : R →ₐ[A] T) (d : R)
    [Algebra R S] [IsLocalization.Away d S]
    [Algebra T U] [IsLocalization.Away (f d) U]
    (q : S →ₐ[A] U) (hq : ∀ x : R, CoefficientLaw f q x) :
    RingHom.ker q.toRingHom = (RingHom.ker f.toRingHom).map (algebraMap R S) := by
  apply localized_algebra_kernel f d q
  exact hq

/-- Compose ideal extension with the literal scalar coefficient algebra map. -/
theorem coefficient_comp_ideal_map {S : Type u} [CommRing S] [Algebra A S]
    [Algebra T S] [IsScalarTower A T S] (f : R →ₐ[A] T) (J : Ideal R) :
    (J.map f.toRingHom).map (algebraMap T S) =
      J.map ((IsScalarTower.toAlgHom A T S).comp f).toRingHom := by
  rw [Ideal.map_map]
  rfl

/-- Compose the same entire ideal extension using a whole coefficient-map equation. -/
theorem coefficient_comp_ideal_map_of_eq {S : Type u} [CommRing S] [Algebra A S]
    [Algebra T S] [IsScalarTower A T S] (f : R →ₐ[A] T) (g : R →ₐ[A] S)
    (h : g = (IsScalarTower.toAlgHom A T S).comp f) (J : Ideal R) :
    (J.map f.toRingHom).map (algebraMap T S) = J.map g.toRingHom := by
  rw [h]
  exact coefficient_comp_ideal_map f J

end LocalDensityMass.AugmentedLocalizationComparison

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

/-- The same coefficient equation with its function projection. -/
theorem successorComparison_toFun_coefficient (x : R) :
    (successorComparison Q c f e).toFun (e (algebraMap R (Open Q c) x)) =
      algebraMap T _ (f x) :=
  successorComparison_coefficient Q c f e x

/-- Raw preimages transport the full coefficient equation without
normalizing a concrete nested algebra homomorphism. -/
theorem successorComparison_from_raw_coefficient {W : Type u} [CommRing W]
    [Algebra A W] [Algebra W S] (g : W →ₐ[A] T) (x : R) (y : W)
    (hc : e (algebraMap R (Open Q c) x) = algebraMap W S y) (hx : f x = g y) :
    AugmentedLocalizationComparison.CoefficientLaw g (successorComparison Q c f e) y := by
  have hq := successorComparison_toFun_coefficient Q c f e x
  exact (congrArg (successorComparison Q c f e).toFun hc).symm.trans
    (hq.trans (congrArg (algebraMap T _) hx))

/-- Entire extended ring kernels give complete-minor cotangent
relation spans. All point and exactness maps are constructed here. -/
theorem successorDifferential_kernel_transport [CommRing U] [Algebra A U]
    (r : U →ₐ[A] S) (J : Ideal U)
    (hk : RingHom.ker (successorComparison Q c f e).toRingHom = J.map r.toRingHom)
    (hs : Function.Surjective f) :
    LinearMap.ker (successorDifferential Q c ε hε f η hf e) =
      Submodule.span A ((fun z => IdentityDifferential.d S (transportedCounit Q c ε hε e) (r z)) '' (J : Set U)) :=
  IdentityDifferential.kernel_span_of_mapped_ring_kernel
    (transportedCounit Q c ε hε e) (successorPoint Q c ε hε f η hf)
    (successorComparison Q c f e) (successorPoint_square Q c ε hε f η hf e)
    r J hk (successorDifferential Q c ε hε f η hf e)
    (kernelConclusion Q c ε hε f η hf e hs).2

/-- The entire transported relation kernel has coordinates in every
identity basis, in particular the retained structured basis. -/
def RelationTransportConclusion : Prop :=
  LinearMap.ker (successorDifferential Q c ε hε f η hf e) =
    Submodule.span A ((fun x => IdentityDifferential.d S (transportedCounit Q c ε hε e) (coeff x)) '' X) ∧
  ∀ (I : Type) (b : Module.Basis I A (IdentityDifferential.Module S (transportedCounit Q c ε hε e))),
    (LinearMap.ker (successorDifferential Q c ε hε f η hf e)).map b.repr.toLinearMap =
      Submodule.span A ((fun x => b.repr (IdentityDifferential.d S (transportedCounit Q c ε hε e) (coeff x))) '' X)

theorem relationTransportConclusion
    (h : LinearMap.ker (successorDifferential Q c ε hε f η hf e) =
      Submodule.span A ((fun x => IdentityDifferential.d S (transportedCounit Q c ε hε e) (coeff x)) '' X)) :
    RelationTransportConclusion Q c ε hε f η hf e coeff X :=
  ⟨h, fun _ b => IdentityDifferential.kernel_basis_coordinates b X _ _ h⟩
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



/-- The same full-minor localization instance, with its canonical algebra. -/
def relationFullOpenLocalization :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) := augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) := relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    let Δ := selectedFinalEquiv G a c k F π hπ u v j he
      (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j)
        (MvPolynomial.aeval P.val (LiteralDividedPresentation.bareMinor P cfull)))
    IsLocalization.Away Δ (FullJacobianOpen G a c k F π hπ u v j he cfull) := by
  dsimp only [augmentedFullOpenRing, relationFullOpenFinalAlgebra, relationFullOpenRing, FullJacobianOpen]
  exact Localization.isLocalization

omit [Fintype k] in
/-- Both source localizations extend the entire successor kernel. -/
theorem successorFinalComparison_kernel :
    RingHom.ker (successorFinalComparison G a c k F π hπ u v).toRingHom =
      (RingHom.ker (dividedSuccessorComparison G a c k F π hπ).toRingHom).map
        (((IsScalarTower.toAlgHom A
          (Localization.Away (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u))
          (FullDividedFinal G a c k F π hπ u v)).comp
          (IsScalarTower.toAlgHom A (DividedAmbient G a c k F π)
            (Localization.Away (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)))).toRingHom) := by
  exact AugmentedLocalizationComparison.twice_comparison_kernel
    (dividedSuccessorComparison G a c k F π hπ)
    (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)
    (dividedFinalDenominator G a c k F π hπ u v)

omit [Fintype k] in
/-- ALL final full-generator coefficients retain the genuine complete-minor
successor map, by raw surjectivity rather than a kernel-only assertion. -/
theorem fullJacobian_successorComparison_coefficient
    (y : FullDividedFinal G a c k F π hπ u v) :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
    @AugmentedLocalizationComparison.CoefficientLaw A (FullDividedFinal G a c k F π hπ u v) (SuccessorFinalOpen G a c k F π hπ u v)
      _ _ _ _ _ (FullJacobianOpen G a c k F π hπ u v j he cfull) _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ (relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull) _
      (successorFinalComparison G a c k F π hπ u v) (@CompleteJacobianChart.successorComparison A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
      _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _
      (rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)) cfull
      (successorRawMap G a c k F π hπ u v j he)
      (fullJacobianEquiv G a c k F π hπ u v j he cfull)) y := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
  letI : IsScalarTower A (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    relationFullOpenTower G a c k F π hπ u v j he cfull
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  let e : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) := fullJacobianEquiv G a c k F π hπ u v j he cfull
  let f := successorRawMap G a c k F π hπ u v j he
  let q := @CompleteJacobianChart.successorComparison A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
      _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull f e
  have hs := selectedFinalRaw_preimage G a c k F π hπ u v j he y
  obtain ⟨x, hx⟩ := hs
  refine @CompleteJacobianChart.successorComparison_from_raw_coefficient A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
    _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull f e (FullDividedFinal G a c k F π hπ u v) _ _ (relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull)
    (successorFinalComparison G a c k F π hπ u v) x y ?_ ?_
  · exact fullJacobian_rawPreimageCoefficient G a c k F π hπ u v j he cfull x y hx
  · exact congrArg (successorFinalComparison G a c k F π hπ u v) hx

omit [Fintype k] in
/-- The third coefficient localization extends the entire twice-localized
successor kernel through the complete minor. -/
theorem fullJacobian_successorComparison_finalKernel :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
    RingHom.ker (@AlgHom.toRingHom A (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull).toSemiring _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ (@CompleteJacobianChart.successorComparison A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
      _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _
      (rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)) cfull
      (successorRawMap G a c k F π hπ u v j he)
      (fullJacobianEquiv G a c k F π hπ u v j he cfull))) =
      (RingHom.ker (successorFinalComparison G a c k F π hπ u v).toRingHom).map
        (@algebraMap (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull).toSemiring (relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull)) := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
  letI : IsScalarTower A (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    relationFullOpenTower G a c k F π hπ u v j he cfull
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  let Δ := selectedFinalEquiv G a c k F π hπ u v j he
    (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j)
      (MvPolynomial.aeval P.val (LiteralDividedPresentation.bareMinor P cfull)))
  have hcoeff := fullJacobian_successorComparison_coefficient G a c k F π hπ u v j he cfull
  let q := @CompleteJacobianChart.successorComparison A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
      _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull
    (successorRawMap G a c k F π hπ u v j he)
    (fullJacobianEquiv G a c k F π hπ u v j he cfull)
  let δ := MvPolynomial.aeval P.val (LiteralDividedPresentation.bareMinor P cfull)
  let f := successorRawMap G a c k F π hπ u v j he
  letI : IsLocalization.Away Δ (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    relationFullOpenLocalization G a c k F π hπ u v j he cfull
  letI : IsLocalization.Away ((successorFinalComparison G a c k F π hπ u v) Δ)
      (Localization.Away (f δ)) := by
    change IsLocalization.Away (f δ) (Localization.Away (f δ))
    infer_instance
  refine @AugmentedLocalizationComparison.localized_algebra_kernel_toFun A (FullDividedFinal G a c k F π hπ u v) (SuccessorFinalOpen G a c k F π hπ u v)
    _ _ _ _ _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (Localization.Away (f δ))
    (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _
    (successorFinalComparison G a c k F π hπ u v) Δ
    (relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull) (relationFullOpenLocalization G a c k F π hπ u v j he cfull) _ _ q ?_
  intro x
  exact hcoeff x

omit [Fintype k] in
/-- The entire full-minor ring kernel is the extension of the successor kernel through the three coefficient maps. -/
theorem fullJacobian_successorComparison_kernel :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    RingHom.ker (@AlgHom.toRingHom A (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull).toSemiring _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ (@CompleteJacobianChart.successorComparison A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
      _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _
      (rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)) cfull
      (successorRawMap G a c k F π hπ u v j he)
      (fullJacobianEquiv G a c k F π hπ u v j he cfull))) =
      (RingHom.ker (dividedSuccessorComparison G a c k F π hπ).toRingHom).map
        (@AlgHom.toRingHom A (DividedAmbient G a c k F π) (FullJacobianOpen G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull).toSemiring _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (dividedRelationMap G a c k F π hπ u v j he cfull)) := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
  letI : IsScalarTower A (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    relationFullOpenTower G a c k F π hπ u v j he cfull
  have h := fullJacobian_successorComparison_finalKernel G a c k F π hπ u v j he cfull
  have hfker := successorFinalComparison_kernel G a c k F π hπ u v
  have hh := congrArg (fun J : Ideal (FullDividedFinal G a c k F π hπ u v) =>
    J.map (@algebraMap (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull).toSemiring (relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull))) hfker
  let J := RingHom.ker (dividedSuccessorComparison G a c k F π hπ).toRingHom
  let r := (IsScalarTower.toAlgHom A
    (Localization.Away (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u))
    (FullDividedFinal G a c k F π hπ u v)).comp
    (IsScalarTower.toAlgHom A (DividedAmbient G a c k F π)
      (Localization.Away (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u)))
  have hm := @AugmentedLocalizationComparison.coefficient_comp_ideal_map_of_eq A (DividedAmbient G a c k F π) (FullDividedFinal G a c k F π hπ u v)
    _ _ _ _ _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) (relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull) (relationFullOpenTower G a c k F π hπ u v j he cfull)
    ((IsScalarTower.toAlgHom A
      (Localization.Away (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u))
      (FullDividedFinal G a c k F π hπ u v)).comp
      (IsScalarTower.toAlgHom A (DividedAmbient G a c k F π)
        (Localization.Away (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u))))
    (dividedRelationMap G a c k F π hπ u v j he cfull)
    (dividedRelationMap_factor G a c k F π hπ u v j he cfull) J
  exact h.trans (hh.trans hm)



omit [Algebra.FiniteType A B] in
/-- Both old localizations preserve the integral counit on all coordinates. -/
theorem oldRelationMap_point (hu : IsUnit (chartCounit G a c hε u))
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    (adaptedCounit G a c hε u hu v hvunit).comp (oldRelationMap G a c u v) =
      chartCounit G a c hε := by
  apply AlgHom.ext
  intro x
  exact adaptedCounit_coordinate G a c hε u hu v hvunit x

omit [Algebra.FiniteType A B] in
/-- The entire old augmented kernel transports to the finite old
relations in the same final integral identity module. -/
theorem oldRelation_kernel_transport (hu : IsUnit (chartCounit G a c hε u))
    (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v)) :
    (LinearMap.ker (comparisonDifferential G a c (counit (A := A) B) hε)).map
      (IdentityDifferential.map (Ambient G a c) (chartCounit G a c hε)
        (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v)
        (oldRelationMap_point G a c hε u v hu hvunit)) =
      Submodule.span A (Set.range (fun i => IdentityDifferential.d (Localization.Away v)
        (adaptedCounit G a c hε u hu v hvunit)
        (oldRelationMap G a c u v (oldKernelGenerators G a c i)))) := by
  rw [oldComparison_kernel_exact, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext x
  simp only [Set.mem_range, Function.comp_apply, IdentityDifferential.map_d]

variable (hu : IsUnit (chartCounit G a c hε u))
  (hvunit : IsUnit (neighborhoodCounit G a c hε u hu v))
  (hdiv : ∀ i, ∃ z : A, adaptedCounit G a c hε u hu v hvunit
    (selectedFinalEquations G a c k u v j i) = π * z)

/-- The complete-minor successor kernel consists of differentials of all
saturated relations transported through the same three opens. -/
theorem fullJacobian_successorDifferential_kernel
    (hfull : IsUnit ((AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv)
      (MvPolynomial.aeval (rawPolynomialPresentation G a c u v π
        (selectedFinalEquations G a c k u v j)).val
        (LiteralDividedPresentation.bareMinor (rawPolynomialPresentation G a c u v π
          (selectedFinalEquations G a c k u v j)) cfull)))) :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    let εraw := AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
    let e : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) := fullJacobianEquiv G a c k F π hπ u v j he cfull
    let f := successorRawMap G a c k F π hπ u v j he
    let η := successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit
    let hf := successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv
    let εS : (FullJacobianOpen G a c k F π hπ u v j he cfull) →ₐ[A] A := @CompleteJacobianChart.transportedCounit A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (FullJacobianOpen G a c k F π hπ u v j he cfull)
          _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e
    letI : AddCommGroup (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) εS) :=
      @IdentityDifferential.moduleAddCommGroup A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) εS
    letI : Module A (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) εS) :=
      @IdentityDifferential.moduleModule A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) εS
    LinearMap.ker ((@CompleteJacobianChart.successorDifferential A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
      _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull f η hf e)) =
      Submodule.span A ((fun z => @IdentityDifferential.d A _ (FullJacobianOpen G a c k F π hπ u v j he cfull)
        (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
        εS
        (dividedRelationMap G a c k F π hπ u v j he cfull z)) ''
        (RingHom.ker (dividedSuccessorComparison G a c k F π hπ).toRingHom : Set _)) := by
  letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  letI : Algebra (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    relationFullOpenFinalAlgebra G a c k F π hπ u v j he cfull
  letI : IsScalarTower A (FullDividedFinal G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    relationFullOpenTower G a c k F π hπ u v j he cfull
  let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
  let εraw := AdaptedMinorLocalization.rawCounit A _ π
    (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
  let e : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) := fullJacobianEquiv G a c k F π hπ u v j he cfull
  let f := successorRawMap G a c k F π hπ u v j he
  let η := successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit
  let hf := successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv
  have hk := fullJacobian_successorComparison_kernel G a c k F π hπ u v j he cfull
  have ht := @CompleteJacobianChart.successorDifferential_kernel_transport A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull) (DividedAmbient G a c k F π)
    _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull f η hf e _ _
    (dividedRelationMap G a c k F π hπ u v j he cfull)
    (RingHom.ker (dividedSuccessorComparison G a c k F π hπ).toRingHom) hk
    (successorRawMap_surjective G a c k F π hπ u v j he)
  exact ht

variable [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- The exact full-minor kernel retains all pi-power-saturated relations. No saturation of the finite divided ideal is asserted. -/
theorem fullJacobian_successorDifferential_saturatedKernel
    (hπirr : Irreducible π)
    (hkmax : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
    (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)
    (hfull : IsUnit ((AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv)
      (MvPolynomial.aeval (rawPolynomialPresentation G a c u v π
        (selectedFinalEquations G a c k u v j)).val
        (LiteralDividedPresentation.bareMinor (rawPolynomialPresentation G a c u v π
          (selectedFinalEquations G a c k u v j)) cfull)))) :
    letI : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenRing G a c k F π hπ u v j he cfull
    letI : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
      augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
    let P := rawPolynomialPresentation G a c u v π (selectedFinalEquations G a c k u v j)
    let εraw := AdaptedMinorLocalization.rawCounit A _ π
      (selectedFinalEquations G a c k u v j) (adaptedCounit G a c hε u hu v hvunit) hdiv
    let e : CompleteJacobianChart.Open P cfull ≃ₐ[A] (FullJacobianOpen G a c k F π hπ u v j he cfull) := fullJacobianEquiv G a c k F π hπ u v j he cfull
    let f := successorRawMap G a c k F π hπ u v j he
    let η := successorFinalPoint G a c k F hk π hker hπ hε u hu v hvunit
    let hf := successorRawPoint_square G a c k F hk π hker hπ hε u hu v hvunit j he hdiv
    let εS : (FullJacobianOpen G a c k F π hπ u v j he cfull) →ₐ[A] A := @CompleteJacobianChart.transportedCounit A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (FullJacobianOpen G a c k F π hπ u v j he cfull)
          _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull e
    letI : AddCommGroup (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) εS) :=
      @IdentityDifferential.moduleAddCommGroup A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) εS
    letI : Module A (@IdentityDifferential.Module A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) εS) :=
      @IdentityDifferential.moduleModule A _ (FullJacobianOpen G a c k F π hπ u v j he cfull) (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) εS
    LinearMap.ker ((@CompleteJacobianChart.successorDifferential A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
      _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull f η hf e)) =
      Submodule.span A ((fun z => @IdentityDifferential.d A _ (FullJacobianOpen G a c k F π hπ u v j he cfull)
        (augmentedFullOpenRing G a c k F π hπ u v j he cfull) (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull)
        εS
        (dividedRelationMap G a c k F π hπ u v j he cfull z)) ''
        {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range
          (dividedKernelGenerators G a c k F π hπirr hkmax hk hr))}) := by
  have h := fullJacobian_successorDifferential_kernel G a c k F hk π hker hπ hε
    u v j he cfull hu hvunit hdiv hfull
  refine h.trans ?_
  congr 2
  ext z
  exact dividedSuccessorComparison_finiteKernel_iff G a c k F π hπirr hkmax hk hr z

variable (hπirr : Irreducible π)
  (hkmax : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
  (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)

/-- Exact entire kernels at the same retained complete-minor witnesses. -/
def AdaptedTransportedKernelNeighborhood : Prop :=
  AdaptedExactKernelNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr ∧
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
        @CompleteJacobianChart.RelationTransportConclusion A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
          (DividedAmbient G a c k F π)
          _ _ _ (augmentedFullOpenRing G a c k F π hπ u v j he cfull) _ _ (augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull) _ _ _ _ P cfull εraw hfull f εT hf efull
          (dividedRelationMap G a c k F π hπ u v j he cfull)
          {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range
            (dividedKernelGenerators G a c k F π hπirr hkmax hk hr))} ∧
        (LinearMap.ker (comparisonDifferential G a c (counit (A := A) B) hε)).map
          (IdentityDifferential.map (Ambient G a c) (chartCounit G a c hε)
            (adaptedCounit G a c hε u hu v hvunit) (oldRelationMap G a c u v)
            (oldRelationMap_point G a c hε u v hu hvunit)) =
          Submodule.span A (Set.range (fun i => IdentityDifferential.d (Localization.Away v)
            (adaptedCounit G a c hε u hu v hvunit)
            (oldRelationMap G a c u v (oldKernelGenerators G a c i)))) ∧
        LiteralDividedPresentation.oldCounit π (selectedFinalEquations G a c k u v j) εraw =
          adaptedCounit G a c hε u hu v hvunit


/-- Derive the complete saturated relation transport at the same retained
witnesses, preserving every prior finite row and counit law. -/
theorem adaptedTransportedKernelNeighborhood_of_exact
    (h : AdaptedExactKernelNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr) :
    AdaptedTransportedKernelNeighborhood G a c k F hk π hker hπ hε hπirr hkmax hr := by
  have hbase := h
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, hrows, hzero, hkernel, hcounit⟩ := h.2
  letI instS : CommRing (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenRing G a c k F π hπ u v j he cfull
  letI algS : Algebra A (FullJacobianOpen G a c k F π hπ u v j he cfull) :=
    augmentedFullOpenAlgebra G a c k F π hπ u v j he cfull
  have hsat := fullJacobian_successorDifferential_saturatedKernel G a c k F hk π hker hπ hε
    u v j he cfull hu hvunit hdiv hπirr hkmax hr hfull
  have ht := @CompleteJacobianChart.relationTransportConclusion A (AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) (SuccessorFinalOpen G a c k F π hπ u v) (FullJacobianOpen G a c k F π hπ u v j he cfull)
    (DividedAmbient G a c k F π)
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
      (dividedKernelGenerators G a c k F π hπirr hkmax hk hr))} hsat
  have hold := oldRelation_kernel_transport G a c hε u v hu hvunit
  dsimp (config := { proj := false }) only [AdaptedTransportedKernelNeighborhood]
  with_reducible refine ⟨hbase, u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · with_reducible exact hrows
  · with_reducible exact hzero
  · with_reducible exact hkernel
  · with_reducible exact ht
  · with_reducible exact hold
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
theorem geometricDilatationStage_adaptedRelationTransport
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
          Center.AdaptedTransportedKernelNeighborhood G a c κ F D.reduction_surjective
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
  obtain ⟨r, a, c, hε, hr, h⟩ := L.geometricDilatationStage_adaptedCotangentExactness D m
  exact ⟨r, a, c, hε, hr, Center.adaptedTransportedKernelNeighborhood_of_exact _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩

end LocalDensityMass.BasedLattice
