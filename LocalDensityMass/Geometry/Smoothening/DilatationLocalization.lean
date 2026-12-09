import LocalDensityMass.Foundations.CotangentTheory.IdentityJacobianDividedRelations

/-! Saturated dilatations commute with the principal localization and
with replacement by generators of the same localized ideal. The equivalence
retains the coefficient map. No group on an open algebra is used. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.DilatationLocalization
variable (A : Type*) [CommRing A] [IsDomain A]
variable (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
variable (R : Type*) [CommRing R] [Algebra A R] (π : A)
variable {ι : Type*} (g : ι → R) (d : R)
variable (L : Type*) [CommRing L] [Algebra R L] [Algebra A L]
  [IsScalarTower A R L] [IsLocalization.Away d L]
variable {η : Type*} (h : η → L)
local notation "S" => AffineDilatation.Ring A F R π g
local notation "Q" => Localization.Away (AffineDilatation.comparison A F R π g d)
local notation "H" => AffineDilatation.Ring A F L π h
local instance stepCommRing : CommRing S := Ideal.Quotient.commRing _
local instance stepSMul : SMul S S := ⟨(· * ·)⟩
local instance stepDistrib : DistribMulAction S S :=
  (Semiring.toModule : Module S S).toDistribMulAction
local instance stepModule : Module S S := Semiring.toModule
local instance openStepCommRing : CommRing H := Ideal.Quotient.commRing _
local instance openStepSMul : SMul H H := ⟨(· * ·)⟩
local instance openStepDistrib : DistribMulAction H H :=
  (Semiring.toModule : Module H H).toDistribMulAction
local instance openStepModule : Module H H := Semiring.toModule
omit [IsDomain A] in
/-- A principal-open algebra point, retaining the base scalar action. -/
def awayPoint {T : Type*} [CommRing T] [Algebra A T]
    (f : R →ₐ[A] T) (hd : IsUnit (f d)) : L →ₐ[A] T where
  __ := IsLocalization.Away.lift d hd
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply A R L]
    change IsLocalization.Away.lift d hd (algebraMap R L (algebraMap A R a)) = _
    rw [IsLocalization.Away.lift_eq]
    exact f.commutes a

omit [IsDomain A] in
@[simp] theorem awayPoint_apply {T : Type*} [CommRing T] [Algebra A T]
    (f : R →ₐ[A] T) (hd : IsUnit (f d)) (r : R) :
    awayPoint A R d L f hd (algebraMap R L r) = f r :=
  IsLocalization.Away.lift_eq d hd r

include d in
/-- Scalar torsion-freeness survives a principal localization, including zero opens. -/
theorem away_torsionFree [Module.IsTorsionFree A R] : Module.IsTorsionFree A L := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro t z hz
  by_cases ht : t = 0
  · exact Or.inl ht
  right
  obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d) z
  have he : t • IsLocalization.mk' L b s =
      IsLocalization.mk' L (algebraMap A R t * b) s := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A R L,
      ← IsLocalization.mk'_one (M := Submonoid.powers d) L (algebraMap A R t),
      ← IsLocalization.mk'_mul]
    simp only [one_mul]
  rw [he, IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨m, hm⟩ := hz
  apply (IsLocalization.mk'_eq_zero_iff (M := Submonoid.powers d) («S» := L) b s).mpr
  refine ⟨m, (smul_eq_zero_iff_right ht).mp ?_⟩
  simpa only [Algebra.smul_def, mul_left_comm] using hm

/-- Torsion-freeness of the same saturated step derives that of its principal open. -/
theorem localizedStep_torsionFree : Module.IsTorsionFree A Q :=
  away_torsionFree A S (AffineDilatation.comparison A F R π g d) Q

local instance localizedTorsionFree : Module.IsTorsionFree A Q :=
  localizedStep_torsionFree A F R π g d

/-- Old coefficients in the localization of their saturated step. -/
def coefficient : R →ₐ[A] Q :=
  (Algebra.algHom A S Q).comp (AffineDilatation.comparison A F R π g)

omit [IsDomain A] [IsFractionRing A F] in
theorem coefficient_unit : IsUnit (coefficient A F R π g d d) :=
  IsLocalization.Away.algebraMap_isUnit (AffineDilatation.comparison A F R π g d)

/-- The localized old-stage map. -/
def localizedCoefficient : L →ₐ[A] Q :=
  awayPoint A R d L (coefficient A F R π g d) (coefficient_unit A F R π g d)

omit [IsDomain A] [IsFractionRing A F] in
@[simp] theorem localizedCoefficient_apply (r : R) :
    localizedCoefficient A F R π g d L (algebraMap R L r) = coefficient A F R π g d r :=
  awayPoint_apply A R d L _ _ r

omit [IsDomain A] in
/-- Divisibility of generators extends to every element of their ideal. -/
theorem span_dvd {B T : Type*} [CommRing B] [Algebra A B] [CommRing T] [Algebra A T]
    {α : Type*} (v : α → B) (f : B →ₐ[A] T)
    (hv : AffineDilatation.CenterCondition A B π v f) {x : B}
    (hx : x ∈ Ideal.span (Set.range v)) : algebraMap A T π ∣ f x := by
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_))
    (Ideal.mem_map_of_mem f.toRingHom hx)
  rintro _ ⟨i, rfl⟩
  exact Ideal.mem_span_singleton.mpr (hv i)

variable (he : Ideal.span (Set.range h) =
  (Ideal.span (Set.range g)).map (algebraMap R L))

omit [IsDomain A] [IsFractionRing A F] in
include he in
/-- Clearing the localization denominator gives the new center condition. -/
theorem localizedCoefficient_condition : AffineDilatation.CenterCondition A L π h
    (localizedCoefficient A F R π g d L) := by
  intro i
  obtain ⟨r, s, hs⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d) (h i)
  have hm : IsLocalization.mk' L r s ∈ (Ideal.span (Set.range g)).map (algebraMap R L) := by
    rw [hs, ← he]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨m, hm, hr⟩ :=
    (IsLocalization.mk'_mem_map_algebraMap_iff (Submonoid.powers d) L _ r s).mp hm
  have hg := span_dvd A π g (coefficient A F R π g d)
    (AffineDilatation.centerCondition_map A R π g
      (AffineDilatation.comparison A F R π g)
      (AffineDilatation.centerCondition_of_factor A F R π g (AlgHom.id A S))
      (Algebra.algHom A S Q)) hr
  have hu : IsUnit (localizedCoefficient A F R π g d L (algebraMap R L m)) :=
    (IsLocalization.map_units L ⟨m, hm⟩).map (localizedCoefficient A F R π g d L)
  have hu' : IsUnit (localizedCoefficient A F R π g d L (algebraMap R L s)) :=
    (IsLocalization.map_units L s).map (localizedCoefficient A F R π g d L)
  have hd : algebraMap A Q π ∣
      localizedCoefficient A F R π g d L (algebraMap R L (m * r)) := by
    simpa only [localizedCoefficient_apply] using hg
  rw [map_mul, map_mul] at hd
  have hdr : algebraMap A Q π ∣ localizedCoefficient A F R π g d L (algebraMap R L r) :=
    (hu.dvd_mul_left).mp hd
  have hz := congrArg (localizedCoefficient A F R π g d L) (IsLocalization.mk'_spec L r s)
  rw [map_mul, hs] at hz
  exact (hu'.dvd_mul_right).mp (hz ▸ hdr)

include he in
/-- Forward map from the divided localized algebra. -/
def forward : H →ₐ[A] Q :=
  AffineDilatation.lift A F L π h (localizedCoefficient A F R π g d L)
    (localizedCoefficient_condition A F R π g d L h he)

@[simp] theorem forward_comparison :
    (forward A F R π g d L h he).comp (AffineDilatation.comparison A F L π h) =
      localizedCoefficient A F R π g d L :=
  AffineDilatation.lift_comparison A F L π h _ _

@[simp] theorem forward_apply (l : L) :
    forward A F R π g d L h he (AffineDilatation.comparison A F L π h l) =
      localizedCoefficient A F R π g d L l :=
  AlgHom.congr_fun (forward_comparison A F R π g d L h he) l

/-- Coefficients in the dilatation of the localized old algebra. -/
def backwardCoefficient : R →ₐ[A] H :=
  (AffineDilatation.comparison A F L π h).comp (Algebra.algHom A R L)

omit [IsDomain A] [IsFractionRing A F] in
include he in
/-- Equality of localized ideals supplies every old generator division. -/
theorem backward_condition : AffineDilatation.CenterCondition A R π g
    (backwardCoefficient A F R π L h) := by
  intro i
  apply span_dvd A π h (AffineDilatation.comparison A F L π h)
    (AffineDilatation.centerCondition_of_factor A F L π h (AlgHom.id A H))
  rw [he]
  exact Ideal.mem_map_of_mem (algebraMap R L) (Ideal.subset_span ⟨i, rfl⟩)

/-- Saturated backward map before inverting the same old coefficient. -/
def backwardStep : S →ₐ[A] H := AffineDilatation.lift A F R π g
  (backwardCoefficient A F R π L h) (backward_condition A F R π g L h he)

@[simp] theorem backwardStep_comparison :
    (backwardStep A F R π g L h he).comp (AffineDilatation.comparison A F R π g) =
      backwardCoefficient A F R π L h := AffineDilatation.lift_comparison A F R π g _ _

theorem backwardStep_unit :
    IsUnit (backwardStep A F R π g L h he (AffineDilatation.comparison A F R π g d)) := by
  rw [← AlgHom.comp_apply, backwardStep_comparison]
  exact (IsLocalization.Away.algebraMap_isUnit d).map (AffineDilatation.comparison A F L π h)

/-- The same minor extends the saturated map to its principal open. -/
def backward : Q →ₐ[A] H := awayPoint A S (AffineDilatation.comparison A F R π g d) Q
  (backwardStep A F R π g L h he) (backwardStep_unit A F R π g d L h he)

@[simp] theorem backward_apply (r : R) :
    backward A F R π g d L h he (coefficient A F R π g d r) =
      backwardCoefficient A F R π L h r := by
  rw [coefficient, AlgHom.comp_apply]
  change awayPoint A S _ Q _ _ (algebraMap S Q _) = _
  rw [awayPoint_apply, ← AlgHom.comp_apply, backwardStep_comparison]

/-- The two saturated maps are inverse, retaining the coefficient map. -/
def equiv (hπ : π ≠ 0) : H ≃ₐ[A] Q :=
  AlgEquiv.ofAlgHom (forward A F R π g d L h he) (backward A F R π g d L h he)
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers (AffineDilatation.comparison A F R π g d))
      apply AffineDilatation.hom_ext A F R π g hπ
      ext r
      change forward A F R π g d L h he
        (backward A F R π g d L h he (coefficient A F R π g d r)) = coefficient A F R π g d r
      rw [backward_apply]
      change forward A F R π g d L h he
        (AffineDilatation.comparison A F L π h (algebraMap R L r)) = _
      rw [forward_apply, localizedCoefficient_apply])
    (by
      apply AffineDilatation.hom_ext A F L π h hπ
      apply IsLocalization.algHom_ext (Submonoid.powers d)
      ext r
      change backward A F R π g d L h he
        (forward A F R π g d L h he (AffineDilatation.comparison A F L π h (algebraMap R L r))) =
          AffineDilatation.comparison A F L π h (algebraMap R L r)
      rw [forward_apply, localizedCoefficient_apply, backward_apply]
      rfl)

@[simp] theorem equiv_coefficient (hπ : π ≠ 0) (r : R) :
    equiv A F R π g d L h he hπ
      (AffineDilatation.comparison A F L π h (algebraMap R L r)) =
        algebraMap S Q (AffineDilatation.comparison A F R π g r) := by
  simp only [equiv, AlgEquiv.ofAlgHom_apply, forward_apply, localizedCoefficient_apply]
  rfl
end LocalDensityMass.DilatationLocalization

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsDedekindDomain A] [Algebra.FiniteType A B]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k] [Fintype k]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] (π : A)
@[reducible] def successorQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def successorAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def successorClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def successorClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def successorClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def successorClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance successorClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance successorStepCommRing :
    CommRing (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π) := Ideal.Quotient.commRing _
local instance successorStepModule :
    Module (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π)
      (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π) := Semiring.toModule

/-- Localization of the same full-center successor at the old minor image. -/
abbrev LocalizedSuccessor := Localization.Away
  (AffineDilatation.comparison A F B π (Dilatation.generators (A := A) B k (AlgebraicClosure k))
    (quotientMap G a (minorImage G a c)))

omit [Fintype k] in
/-- The chosen ambient generators and recursive-step generators have same localized ideal. -/
theorem successor_generators_span :
    Ideal.span (Set.range (fun i => comparison G a c (centerGenerators G a c k i))) =
      (Ideal.span (Set.range (Dilatation.generators (A := A) B k (AlgebraicClosure k)))).map
        (algebraMap B (Initial G a c)) := by
  rw [localized_centerGenerators_span, originalCoordinates_kernel, Dilatation.generators_span]

/-- The divided chart is the same localized full-center successor. -/
def dividedEquiv (hπ : π ≠ 0) :
    Divided G a c k F π ≃ₐ[A] LocalizedSuccessor G a c k F π :=
  DilatationLocalization.equiv A F B π (Dilatation.generators (A := A) B k (AlgebraicClosure k))
    (quotientMap G a (minorImage G a c)) (Initial G a c)
    (fun i => comparison G a c (centerGenerators G a c k i))
    (successor_generators_span G a c k) hπ

omit [Fintype k] in
/-- The equivalence preserves every coefficient, including the chosen minor. -/
@[simp] theorem dividedEquiv_coefficient (hπ : π ≠ 0) (b : B) :
    dividedEquiv G a c k F π hπ
      (AffineDilatation.comparison A F (Initial G a c) π
        (fun i => comparison G a c (centerGenerators G a c k i))
        (algebraMap B (Initial G a c) b)) =
      algebraMap (Dilatation.Ring (A := A) B F k (AlgebraicClosure k) π)
        (LocalizedSuccessor G a c k F π)
        (AffineDilatation.comparison A F B π
          (Dilatation.generators (A := A) B k (AlgebraicClosure k)) b) :=
  DilatationLocalization.equiv_coefficient A F B π _ _ _ _ _ hπ b

/-- Ambient divided comparison into the same localized recursive step. -/
def dividedSuccessorComparison (hπ : π ≠ 0) :
    DividedAmbient G a c k F π →ₐ[A] LocalizedSuccessor G a c k F π :=
  (dividedEquiv G a c k F π hπ).toAlgHom.comp (dividedComparison G a c k F π)

omit [Fintype k] in
/-- Identification of the target preserves and reflects its full comparison kernel. -/
theorem dividedSuccessorComparison_kernel (hπ : π ≠ 0) (y : DividedAmbient G a c k F π) :
    dividedSuccessorComparison G a c k F π hπ y = 0 ↔ dividedComparison G a c k F π y = 0 := by
  change dividedEquiv G a c k F π hπ (dividedComparison G a c k F π y) = 0 ↔ _
  constructor
  · intro hy
    exact (dividedEquiv G a c k F π hπ).injective
      (hy.trans (map_zero (dividedEquiv G a c k F π hπ)).symm)
  · intro hy
    rw [hy, map_zero]

/-- The unique pi-squared divided equations lie in the localized successor kernel. -/
theorem kernel_divided_successor_equation [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (hπ : Irreducible π)
    (hk : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
    (hks : Function.Surjective (algebraMap A k))
    (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)
    (x : Ambient G a c) (hx : comparison G a c x = 0) :
    ∃! y : DividedAmbient G a c k F π,
      AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k) x =
        algebraMap A (DividedAmbient G a c k F π) π ^ 2 * y ∧
      dividedSuccessorComparison G a c k F π hπ.ne_zero y = 0 := by
  obtain ⟨y, ⟨he, hy⟩, hu⟩ := kernel_divided_equation G a c k F π hπ hk hks hr x hx
  refine ⟨y, ⟨he, (dividedSuccessorComparison_kernel G a c k F π hπ.ne_zero y).mpr hy⟩, ?_⟩
  intro z hz
  exact hu z ⟨hz.1, (dividedSuccessorComparison_kernel G a c k F π hπ.ne_zero z).mp hz.2⟩

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Coordinate map from each stage to its same recursive successor. -/
def geometricDilatationStage_successorMap (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    (L.geometricDilatationStage D m).carrier →ₐ[A]
      (L.geometricDilatationStage D (m + 1)).carrier := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Chain.stepMap F κ (AlgebraicClosure κ) D.reduction_surjective D.uniformizer
    D.reduction_kernel D.uniformizer_irreducible.ne_zero (L.geometricDilatationStage D m)

/-- The chart's divided is the principal open of its same
recursive successor. The old coefficient comparison is preserved. -/
theorem geometricDilatationStage_dividedSuccessor
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))) ∧
      ∃ e : Center.Divided G a c κ F D.uniformizer ≃ₐ[A]
          Localization.Away (L.geometricDilatationStage_successorMap D m
            (quotientMap G a (minorImage G a c))),
        (∀ b : B.carrier, e
          (AffineDilatation.comparison A F (Initial G a c) D.uniformizer
            (fun i => comparison G a c (Center.centerGenerators G a c κ i))
            (algebraMap B.carrier (Initial G a c) b)) =
          algebraMap (L.geometricDilatationStage D (m + 1)).carrier _
            (L.geometricDilatationStage_successorMap D m b)) ∧
        ∀ x : Ambient G a c, comparison G a c x = 0 →
          ∃! y : Center.DividedAmbient G a c κ F D.uniformizer,
            AffineDilatation.comparison A F (Ambient G a c) D.uniformizer
              (Center.centerGenerators G a c κ) x =
                algebraMap A (Center.DividedAmbient G a c κ F D.uniformizer) D.uniformizer ^ 2 * y ∧
            e (Center.dividedComparison G a c κ F D.uniformizer y) = 0 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, _, _, hu, hr⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  refine ⟨r, a, c, hu, Center.dividedEquiv G a c κ F D.uniformizer
    D.uniformizer_irreducible.ne_zero, ?_⟩
  constructor
  · intro b
    exact Center.dividedEquiv_coefficient G a c κ F D.uniformizer
      D.uniformizer_irreducible.ne_zero b
  · intro x hx
    have hker : RingHom.ker (algebraMap A κ) = IsLocalRing.maximalIdeal A :=
      D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm
    exact Center.kernel_divided_successor_equation G a c κ F D.uniformizer
      D.uniformizer_irreducible hker D.reduction_surjective hr x hx
end LocalDensityMass.BasedLattice
