import LocalDensityMass.Foundations.CotangentTheory.AdaptedPolynomialPresentation
import LocalDensityMass.Geometry.Smoothening.DilatationLocalization

/-! Generator replacement for the same saturated center. The selected family
need only generate the center together with π; equality of ordinary spans is
neither assumed nor inferred. -/
noncomputable section
namespace LocalDensityMass.SaturatedCenterComparison
variable (A : Type*) [CommRing A] [IsDomain A]
variable (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
variable (R : Type*) [CommRing R] [Algebra A R] (π : A)
variable {ι η : Type*} (g : ι → R) (h : η → R)

omit [IsDomain A] in
/-- The literal center ideal, including π, determines all target divisions. -/
theorem condition_iff {T : Type*} [CommRing T] [Algebra A T]
    (he : AffineDilatation.centerIdeal A R π g = AffineDilatation.centerIdeal A R π h)
    (f : R →ₐ[A] T) :
    AffineDilatation.CenterCondition A R π g f ↔
      AffineDilatation.CenterCondition A R π h f := by
  rw [AffineDilatation.centerCondition_iff_specialFiber,
    AffineDilatation.centerCondition_iff_specialFiber, he]

/-- Saturated map constructed from the same center ideal. -/
def map (he : AffineDilatation.centerIdeal A R π g = AffineDilatation.centerIdeal A R π h) :
    AffineDilatation.Ring A F R π g →ₐ[A] AffineDilatation.Ring A F R π h :=
  AffineDilatation.lift A F R π g (AffineDilatation.comparison A F R π h)
    ((condition_iff A R π g h he _).mpr
      (AffineDilatation.centerCondition_of_factor A F R π h (AlgHom.id A _)))

@[simp] theorem map_comparison
    (he : AffineDilatation.centerIdeal A R π g = AffineDilatation.centerIdeal A R π h) :
    (map A F R π g h he).comp (AffineDilatation.comparison A F R π g) =
      AffineDilatation.comparison A F R π h :=
  AffineDilatation.lift_comparison A F R π g _ _

/-- Inverse maps retain every coefficient, without a domain premise on R. -/
def equiv (he : AffineDilatation.centerIdeal A R π g = AffineDilatation.centerIdeal A R π h)
    (hπ : π ≠ 0) :
    AffineDilatation.Ring A F R π g ≃ₐ[A] AffineDilatation.Ring A F R π h :=
  AlgEquiv.ofAlgHom (map A F R π g h he) (map A F R π h g he.symm)
    (by
      apply AffineDilatation.hom_ext A F R π h hπ
      rw [AlgHom.comp_assoc, map_comparison, map_comparison, AlgHom.id_comp])
    (by
      apply AffineDilatation.hom_ext A F R π g hπ
      rw [AlgHom.comp_assoc, map_comparison, map_comparison, AlgHom.id_comp])

@[simp] theorem equiv_coefficient
    (he : AffineDilatation.centerIdeal A R π g = AffineDilatation.centerIdeal A R π h)
    (hπ : π ≠ 0) (x : R) :
    equiv A F R π g h he hπ (AffineDilatation.comparison A F R π g x) =
      AffineDilatation.comparison A F R π h x :=
  AlgHom.congr_fun (map_comparison A F R π g h he) x

end LocalDensityMass.SaturatedCenterComparison

namespace LocalDensityMass.SaturatedCenterComparison
variable (A : Type*) [CommRing A]
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]

/-- Principal localization of an algebra equivalence, including zero opens. -/
def awayEquiv (e : R ≃ₐ[A] S) (r : R) :
    Localization.Away r ≃ₐ[A] Localization.Away (e r) := by
  let f : Localization.Away r →ₐ[A] Localization.Away (e r) :=
    DilatationLocalization.awayPoint A R r _
      ((Algebra.algHom A S (Localization.Away (e r))).comp e.toAlgHom)
      (by
        change IsUnit (algebraMap S (Localization.Away (e r)) (e r))
        exact IsLocalization.Away.algebraMap_isUnit (e r))
  let b : Localization.Away (e r) →ₐ[A] Localization.Away r :=
    DilatationLocalization.awayPoint A S (e r) _
      ((Algebra.algHom A R (Localization.Away r)).comp e.symm.toAlgHom)
      (by
        change IsUnit (algebraMap R (Localization.Away r) (e.symm (e r)))
        rw [AlgEquiv.symm_apply_apply]
        exact IsLocalization.Away.algebraMap_isUnit r)
  have hf (x : R) : f (algebraMap R (Localization.Away r) x) =
      algebraMap S (Localization.Away (e r)) (e x) :=
    DilatationLocalization.awayPoint_apply A R r (Localization.Away r) _ _ x
  have hb (x : S) : b (algebraMap S (Localization.Away (e r)) x) =
      algebraMap R (Localization.Away r) (e.symm x) :=
    DilatationLocalization.awayPoint_apply A S (e r) (Localization.Away (e r)) _ _ x
  exact AlgEquiv.ofAlgHom f b
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers (e r))
      ext x
      change f (b (algebraMap S (Localization.Away (e r)) x)) =
        algebraMap S (Localization.Away (e r)) x
      exact (congrArg f (hb x)).trans ((hf (e.symm x)).trans
        (congrArg (algebraMap S (Localization.Away (e r))) (e.apply_symm_apply x))))
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers r)
      ext x
      change b (f (algebraMap R (Localization.Away r) x)) =
        algebraMap R (Localization.Away r) x
      exact (congrArg b (hf x)).trans ((hb (e x)).trans
        (congrArg (algebraMap R (Localization.Away r)) (e.symm_apply_apply x))))

@[simp] theorem awayEquiv_coefficient (e : R ≃ₐ[A] S) (r x : R) :
    awayEquiv A e r (algebraMap R (Localization.Away r) x) =
      algebraMap S (Localization.Away (e r)) (e x) := by
  change DilatationLocalization.awayPoint A R r (Localization.Away r)
    ((Algebra.algHom A S (Localization.Away (e r))).comp e.toAlgHom)
    (by
      change IsUnit (algebraMap S (Localization.Away (e r)) (e r))
      exact IsLocalization.Away.algebraMap_isUnit (e r))
    (algebraMap R (Localization.Away r) x) = _
  exact DilatationLocalization.awayPoint_apply A R r (Localization.Away r) _ _ x



end LocalDensityMass.SaturatedCenterComparison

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
@[reducible] def saturatedCenterClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def saturatedCenterClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def saturatedCenterClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def saturatedCenterClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance saturatedCenterClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def saturatedCenterQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def saturatedCenterAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def saturatedCenterCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def saturatedCenterCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def saturatedCenterCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def saturatedCenterCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

@[reducible] def saturatedCenterCoordinateRing (u : Ambient G a c) :
    CommRing (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def saturatedCenterCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def saturatedCenterCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra

/-- All integral center generators on the same final u/v open. -/
def fullFinalEquations (u : Ambient G a c) (v : CoordinateAmbient G a c u) :
    Fin (centerGeneratorCount G a c k) → Localization.Away v :=
  fun i => algebraMap _ (Localization.Away v)
    (algebraMap _ (CoordinateAmbient G a c u) (centerGenerators G a c k i))

/-- The whole further point kernel is the image of the same old center ideal. -/
theorem finalPoint_kernel (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    (hv : IsUnit (localCoordinates G a c k u v)) :
    RingHom.ker (AdaptedIdealGeneration.localizedPoint (localCoordinates G a c k u) v hv).toRingHom =
      Ideal.span (Set.range (fullFinalEquations G a c k u v)) := by
  rw [AdaptedIdealGeneration.localizedPoint_kernel]
  have hlocal : RingHom.ker (localCoordinates G a c k u).toRingHom =
      (integralIdeal G a c k (AlgebraicClosure k)).map
        (algebraMap (Ambient G a c) (CoordinateAmbient G a c u)) :=
    LocalizedCenterRelations.kernel_eq_map
      (ambientCoordinates G a c k (AlgebraicClosure k)).toRingHom u
      (CoordinateAmbient G a c u) (CoordinateCenter G a c k u)
      (localCoordinates G a c k u).toRingHom (localCoordinates_apply G a c k u)
  rw [hlocal, ← centerGenerators_span, Ideal.map_span, Ideal.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨y, ⟨z, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩

/-- Full ideal generation including π yields the exact same center ideal;
selected conormal classes alone would not suffice. -/
theorem finalCenterIdeal_eq (π : A) (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (hv : IsUnit (localCoordinates G a c k u v))
    (he : RingHom.ker (AdaptedIdealGeneration.localizedPoint (localCoordinates G a c k u) v hv).toRingHom =
      (Ideal.span {algebraMap A (CoordinateAmbient G a c u) π} ⊔
        Ideal.span (Set.range (fun i : Fin d =>
          algebraMap (Ambient G a c) (CoordinateAmbient G a c u)
            (centerGenerators G a c k (j i))))).map
        (algebraMap (CoordinateAmbient G a c u) (Localization.Away v))) :
    AffineDilatation.centerIdeal A (Localization.Away v) π
      (fullFinalEquations G a c k u v) =
    AffineDilatation.centerIdeal A (Localization.Away v) π
      (selectedFinalEquations G a c k u v j) := by
  have he' := (finalPoint_kernel G a c k u v hv).symm.trans he
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span] at he'
  have hp : (algebraMap (CoordinateAmbient G a c u) (Localization.Away v)) ''
      ({algebraMap A (CoordinateAmbient G a c u) π} : Set _) =
      {algebraMap A (Localization.Away v) π} := by
    rw [Set.image_singleton, ← IsScalarTower.algebraMap_apply]
  have hg : (algebraMap (CoordinateAmbient G a c u) (Localization.Away v)) ''
      Set.range (fun i : Fin d => algebraMap (Ambient G a c) (CoordinateAmbient G a c u)
        (centerGenerators G a c k (j i))) = Set.range (selectedFinalEquations G a c k u v j) :=
    (Set.range_comp _ _).symm
  rw [hp, hg, sup_comm] at he'
  unfold AffineDilatation.centerIdeal
  rw [he', sup_assoc, sup_idem]

variable [IsDomain A] (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

/-- Saturated full-family chart equals the saturated selected-family chart
at the same final open. No raw-flatness or divided-smoothness premise occurs. -/
def selectedSaturatedEquiv (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) :
    AffineDilatation.Ring A F (Localization.Away v) π (fullFinalEquations G a c k u v) ≃ₐ[A]
      AffineDilatation.Ring A F (Localization.Away v) π (selectedFinalEquations G a c k u v j) :=
  SaturatedCenterComparison.equiv A F (Localization.Away v) π _ _ he hπ

theorem selectedSaturatedEquiv_coefficient (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (x : Localization.Away v) :
    selectedSaturatedEquiv G a c k F π hπ u v j he
      (AffineDilatation.comparison A F _ π (fullFinalEquations G a c k u v) x) =
      AffineDilatation.comparison A F _ π (selectedFinalEquations G a c k u v j) x :=
  SaturatedCenterComparison.equiv_coefficient A F _ π _ _ he hπ x


/-- Full-generator saturation commutes with the first u localization. -/
def fullFirstEquiv (π : A) (hπ : π ≠ 0) (u : Ambient G a c) :
    AffineDilatation.Ring A F (CoordinateAmbient G a c u) π
      (fun i => algebraMap (Ambient G a c) (CoordinateAmbient G a c u) (centerGenerators G a c k i)) ≃ₐ[A]
      Localization.Away (AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k) u) :=
  DilatationLocalization.equiv A F (Ambient G a c) π (centerGenerators G a c k) u
    (CoordinateAmbient G a c u) _ (by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl) hπ

/-- The second denominator is the image of v in the first divided open. -/
def dividedFinalDenominator (π : A) (hπ : π ≠ 0) (u : Ambient G a c)
    (v : CoordinateAmbient G a c u) :
    Localization.Away (AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k) u) :=
  fullFirstEquiv G a c k F π hπ u
    (AffineDilatation.comparison A F (CoordinateAmbient G a c u) π
      (fun i => algebraMap _ (CoordinateAmbient G a c u) (centerGenerators G a c k i)) v)

theorem dividedFinalDenominator_eq (π : A) (hπ : π ≠ 0) (u : Ambient G a c)
    (v : CoordinateAmbient G a c u) :
    dividedFinalDenominator G a c k F π hπ u v =
      DilatationLocalization.localizedCoefficient A F (Ambient G a c) π (centerGenerators G a c k)
        u (CoordinateAmbient G a c u) v :=
  DilatationLocalization.forward_apply A F (Ambient G a c) π (centerGenerators G a c k)
    u (CoordinateAmbient G a c u) _ (by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl) v

abbrev FullDividedFinal (π : A) (hπ : π ≠ 0) (u : Ambient G a c)
    (v : CoordinateAmbient G a c u) :=
  Localization.Away (dividedFinalDenominator G a c k F π hπ u v)

/-- Two localizations of the same full-generator saturated ambient. -/
def fullFinalEquiv (π : A) (hπ : π ≠ 0) (u : Ambient G a c)
    (v : CoordinateAmbient G a c u) :
    AffineDilatation.Ring A F (Localization.Away v) π (fullFinalEquations G a c k u v) ≃ₐ[A]
      FullDividedFinal G a c k F π hπ u v :=
  (DilatationLocalization.equiv A F (CoordinateAmbient G a c u) π
    (fun i => algebraMap (Ambient G a c) (CoordinateAmbient G a c u) (centerGenerators G a c k i)) v
    (Localization.Away v) (fullFinalEquations G a c k u v) (by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl) hπ).trans
    (SaturatedCenterComparison.awayEquiv A (fullFirstEquiv G a c k F π hπ u)
      (AffineDilatation.comparison A F (CoordinateAmbient G a c u) π
        (fun i => algebraMap _ (CoordinateAmbient G a c u) (centerGenerators G a c k i)) v))

/-- Every coefficient is retained in both localizations. -/
theorem fullFinalEquiv_coefficient (π : A) (hπ : π ≠ 0) (u : Ambient G a c)
    (v : CoordinateAmbient G a c u) (x : Ambient G a c) :
    fullFinalEquiv G a c k F π hπ u v
      (AffineDilatation.comparison A F _ π (fullFinalEquations G a c k u v)
        (algebraMap _ (Localization.Away v) (algebraMap _ (CoordinateAmbient G a c u) x))) =
      algebraMap _ (FullDividedFinal G a c k F π hπ u v)
        (algebraMap _ (Localization.Away (AffineDilatation.comparison A F _ π (centerGenerators G a c k) u))
          (AffineDilatation.comparison A F _ π (centerGenerators G a c k) x)) := by
  let e₁ := DilatationLocalization.equiv A F (CoordinateAmbient G a c u) π
    (fun i => algebraMap (Ambient G a c) (CoordinateAmbient G a c u) (centerGenerators G a c k i)) v
    (Localization.Away v) (fullFinalEquations G a c k u v) (by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl) hπ
  let e₂ : Localization.Away (AffineDilatation.comparison A F (CoordinateAmbient G a c u) π
      (fun i => algebraMap (Ambient G a c) (CoordinateAmbient G a c u) (centerGenerators G a c k i)) v) ≃ₐ[A]
      FullDividedFinal G a c k F π hπ u v :=
    SaturatedCenterComparison.awayEquiv A (fullFirstEquiv G a c k F π hπ u)
      (AffineDilatation.comparison A F (CoordinateAmbient G a c u) π
        (fun i => algebraMap _ (CoordinateAmbient G a c u) (centerGenerators G a c k i)) v)
  change e₂ (e₁ _) = _
  have h₁ := DilatationLocalization.equiv_coefficient A F (CoordinateAmbient G a c u) π
    (fun i => algebraMap (Ambient G a c) (CoordinateAmbient G a c u) (centerGenerators G a c k i)) v
    (Localization.Away v) (fullFinalEquations G a c k u v) (by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl) hπ (algebraMap (Ambient G a c) (CoordinateAmbient G a c u) x)
  have hw := SaturatedCenterComparison.awayEquiv_coefficient A
    (fullFirstEquiv G a c k F π hπ u)
    (AffineDilatation.comparison A F (CoordinateAmbient G a c u) π
      (fun i => algebraMap _ (CoordinateAmbient G a c u) (centerGenerators G a c k i)) v)
    (AffineDilatation.comparison A F (CoordinateAmbient G a c u) π
      (fun i => algebraMap _ (CoordinateAmbient G a c u) (centerGenerators G a c k i))
      (algebraMap _ (CoordinateAmbient G a c u) x))
  refine (congrArg e₂ h₁).trans (hw.trans ?_)
  congr 1
  exact DilatationLocalization.equiv_coefficient A F (Ambient G a c) π (centerGenerators G a c k)
    u (CoordinateAmbient G a c u) _ (by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl) hπ x

/-- Selected-generator saturation equals the same divided ambient at u and v. -/
def selectedFinalEquiv (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) :
    AffineDilatation.Ring A F (Localization.Away v) π (selectedFinalEquations G a c k u v j) ≃ₐ[A]
      FullDividedFinal G a c k F π hπ u v :=
  (selectedSaturatedEquiv G a c k F π hπ u v j he).symm.trans
    (fullFinalEquiv G a c k F π hπ u v)

/-- The comparison retains every coefficient of the final integral open. -/
theorem selectedFinalEquiv_coefficient (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (x : Localization.Away v) :
    selectedFinalEquiv G a c k F π hπ u v j he
      (AffineDilatation.comparison A F _ π (selectedFinalEquations G a c k u v j) x) =
      fullFinalEquiv G a c k F π hπ u v
        (AffineDilatation.comparison A F _ π (fullFinalEquations G a c k u v) x) := by
  rw [selectedFinalEquiv, AlgEquiv.trans_apply]
  congr 1
  apply (selectedSaturatedEquiv G a c k F π hπ u v j he).injective
  rw [AlgEquiv.apply_symm_apply, selectedSaturatedEquiv_coefficient]


/-- The real map from the selected raw quotient to the same twice-open
full divided ambient. It is saturation followed by the constructed comparison. -/
def selectedRawComparison (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) :
    AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j) →ₐ[A]
      FullDividedFinal G a c k F π hπ u v :=
  (selectedFinalEquiv G a c k F π hπ u v j he).toAlgHom.comp
    (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j))

/-- The literal raw coefficient map is retained on the entire final open. -/
theorem selectedRawComparison_coefficient (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (x : Localization.Away v) :
    selectedRawComparison G a c k F π hπ u v j he
      (AffineDilatation.baseMap A _ π (selectedFinalEquations G a c k u v j) x) =
    fullFinalEquiv G a c k F π hπ u v
      (AffineDilatation.comparison A F _ π (fullFinalEquations G a c k u v) x) :=
  selectedFinalEquiv_coefficient G a c k F π hπ u v j he x

theorem selectedRawComparison_surjective (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) :
    Function.Surjective (selectedRawComparison G a c k F π hπ u v j he) :=
  (selectedFinalEquiv G a c k F π hπ u v j he).surjective.comp
    (FlatClosure.quotientMap_surjective A F _)

/-- Entire raw comparison kernel: exactly scalar torsion, no raw-flatness claim. -/
theorem selectedRawComparison_kernel (π : A) (hπ : π ≠ 0)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) :
    RingHom.ker (selectedRawComparison G a c k F π hπ u v j he).toRingHom =
      FlatClosure.ideal A F (AffineDilatation.Presentation A (Localization.Away v) π
        (selectedFinalEquations G a c k u v j)) := by
  ext x
  change selectedFinalEquiv G a c k F π hπ u v j he
    (AffineDilatation.saturation A F _ π (selectedFinalEquations G a c k u v j) x) = 0 ↔ _
  rw [map_eq_zero_iff _ (selectedFinalEquiv G a c k F π hπ u v j he).injective]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- On the DVR the entire raw comparison kernel is π-power torsion. -/
theorem selectedRawComparison_mem_kernel [IsDiscreteValuationRing A]
    (π : A) (hπ : Irreducible π)
    (u : Ambient G a c) (v : CoordinateAmbient G a c u)
    {d : ℕ} (j : Fin d ↪ Fin (centerGeneratorCount G a c k))
    (he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j))
    (x : AffineDilatation.Presentation A (Localization.Away v) π (selectedFinalEquations G a c k u v j)) :
    x ∈ RingHom.ker (selectedRawComparison G a c k F π hπ.ne_zero u v j he).toRingHom ↔
      ∃ t : ℕ, π ^ t • x = 0 := by
  rw [selectedRawComparison_kernel]
  exact AffineDilatation.mem_saturationIdeal_iff A F _ π _ hπ x

variable [Fintype k] [Algebra.FiniteType A B]
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- Identity-compatible witnesses, with their constructed full/selected
saturated comparison and both coefficient laws. All prior raw data are retained. -/
def AdaptedSaturatedNeighborhood (hk : Function.Surjective (algebraMap A k))
    (π : A) (hπ : π ≠ 0) : Prop :=
  AdaptedPolynomialNeighborhood G a c k hε hk π ∧
  ∃ u : Ambient G a c, ∃ hu : IsUnit (chartCounit G a c hε u),
    ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
    ∃ v : CoordinateAmbient G a c u, ∃ _hv : localCoordinates G a c k u v = 1,
    ∃ _hvunit : IsUnit (neighborhoodCounit G a c hε u hu v),
    ∃ he : AffineDilatation.centerIdeal A (Localization.Away v) π (fullFinalEquations G a c k u v) =
      AffineDilatation.centerIdeal A (Localization.Away v) π (selectedFinalEquations G a c k u v j),
    (∀ x : Localization.Away v,
      selectedFinalEquiv G a c k F π hπ u v j he
        (AffineDilatation.comparison A F _ π (selectedFinalEquations G a c k u v j) x) =
      fullFinalEquiv G a c k F π hπ u v
        (AffineDilatation.comparison A F _ π (fullFinalEquations G a c k u v) x)) ∧
    Function.Surjective (selectedRawComparison G a c k F π hπ u v j he) ∧
    RingHom.ker (selectedRawComparison G a c k F π hπ u v j he).toRingHom =
      FlatClosure.ideal A F (AffineDilatation.Presentation A (Localization.Away v) π
        (selectedFinalEquations G a c k u v j))

omit [Algebra.FiniteType A B] in
/-- The old full ideal theorem constructs the equality and inverse maps;
no new generator/equivalence/flatness/smoothness certificate is supplied. -/
theorem adaptedSaturatedNeighborhood_of_polynomial
    (hk : Function.Surjective (algebraMap A k)) (π : A) (hπ : π ≠ 0)
    (h : AdaptedPolynomialNeighborhood G a c k hε hk π) :
    AdaptedSaturatedNeighborhood G a c k F hε hk π hπ := by
  obtain ⟨u, hu, d, j, v, hv, hvunit, heq, _⟩ := h.1
  let he := finalCenterIdeal_eq G a c k π u v j (hv.symm ▸ isUnit_one) heq
  exact ⟨h, u, hu, d, j, v, hv, hvunit, he,
    selectedFinalEquiv_coefficient G a c k F π hπ u v j he,
    selectedRawComparison_surjective G a c k F π hπ u v j he,
    selectedRawComparison_kernel G a c k F π hπ u v j he⟩

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every stage constructs the same full-generator divided ambient
localized at u/v, equivalent to selected-generator saturation, with
all raw presentations, center data, unit counits and coefficient laws retained. -/
theorem geometricDilatationStage_adaptedSaturatedComparison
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
        Center.AdaptedSaturatedNeighborhood G a c κ F hε D.reduction_surjective D.uniformizer D.uniformizer_irreducible.ne_zero := by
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
  obtain ⟨r, a, c, hε, h⟩ := L.geometricDilatationStage_adaptedPolynomialPresentation D m
  exact ⟨r, a, c, hε, Center.adaptedSaturatedNeighborhood_of_polynomial G a c κ F hε
    D.reduction_surjective D.uniformizer D.uniformizer_irreducible.ne_zero h⟩

end LocalDensityMass.BasedLattice
