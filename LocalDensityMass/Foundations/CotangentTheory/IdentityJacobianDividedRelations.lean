import LocalDensityMass.Foundations.CotangentTheory.IdentityJacobianOpenRelations

/-! Pi-squared division in saturated dilatations of the same ambient and
charts. No Jacobian length estimate, smooth divided ambient, recursive
next-stage identification or termination certificate is supplied. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.SaturatedSquareDivision
universe u v
variable (A : Type u) [CommRing A] [IsDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (R : Type v) [CommRing R] [Algebra A R]
variable (π : A) {ι : Type*} (g : ι → R)
local notation "S" => AffineDilatation.Ring A F R π g
local notation "f" => AffineDilatation.comparison A F R π g

omit [IsDomain A] [IsFractionRing A F] in
/-- All ideal elements, rather than only generators, become pi-divisible. -/
theorem image_dvd {x : R} (hx : x ∈ Ideal.span (Set.range g)) :
    algebraMap A S π ∣ f x := by
  have hi : (Ideal.span (Set.range g)).map (AffineDilatation.comparison A F R π g).toRingHom ≤
      Ideal.span ({algebraMap A S π} : Set S) := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨AffineDilatation.coordinate A F R π g i,
      (AffineDilatation.coordinate_relation A F R π g i).symm⟩
  exact Ideal.mem_span_singleton.mp (hi (Ideal.mem_map_of_mem (AffineDilatation.comparison A F R π g).toRingHom hx))

omit [IsDomain A] [IsFractionRing A F] in
/-- Every center-square relation has a pi-squared quotient. -/
theorem square_image_dvd {x : R} (hx : x ∈ Ideal.span (Set.range g) ^ 2) :
    algebraMap A S π ^ 2 ∣ f x :=
  PermissibleCenterRelations.square_image_dvd f _ π
    (fun _ hr => image_dvd A F R π g hr) hx

/-- Literal saturation gives the scalar cancellation needed for uniqueness. -/
theorem square_mul_injective (hπ : π ≠ 0) :
    Function.Injective (fun y : S => algebraMap A S π ^ 2 * y) := by
  simpa only [Algebra.smul_def, map_pow] using
    (smul_right_injective S (pow_ne_zero 2 hπ))

/-- Square divisibility and derived torsion-freeness give the unique quotient. -/
theorem existsUnique_square_quotient (hπ : π ≠ 0) {x : R}
    (hx : x ∈ Ideal.span (Set.range g) ^ 2) :
    ∃! y : S, f x = algebraMap A S π ^ 2 * y := by
  obtain ⟨y, hy⟩ := square_image_dvd A F R π g hx
  exact ⟨y, hy, fun z hz => square_mul_injective A F R π g hπ (hz.symm.trans hy)⟩

omit [IsDomain A] [IsFractionRing A F] in
/-- The divided relation in the saturated ambient ring. -/
def quotient (x : (Ideal.span (Set.range g) ^ 2 : Ideal R)) : S :=
  (square_image_dvd A F R π g x.property).choose

omit [IsDomain A] [IsFractionRing A F] in
@[simp] theorem quotient_spec (x : (Ideal.span (Set.range g) ^ 2 : Ideal R)) :
    f x = algebraMap A S π ^ 2 * quotient A F R π g x :=
  (square_image_dvd A F R π g x.property).choose_spec

omit [IsDomain A] [IsFractionRing A F] in
/-- Direct Kähler differentiation of the equation retains pi squared.
No torsion-freeness of the differential module is claimed or used. -/
theorem differential_quotient (x : (Ideal.span (Set.range g) ^ 2 : Ideal R)) :
    KaehlerDifferential.D A S (f x) =
      π ^ 2 • KaehlerDifferential.D A S (quotient A F R π g x) := by
  rw [quotient_spec, ← map_pow, ← Algebra.smul_def]
  exact (KaehlerDifferential.D A S).map_smul _ _

variable {T : Type*} [CommRing T] [Algebra A T] [Module.IsTorsionFree A T]

omit [IsFractionRing A F] in
/-- Any torsion-free factor kills the divided relation when it kills
the coefficient. Cancellation occurs in T, never in Omega[T/A]. -/
theorem quotient_image_zero (hπ : π ≠ 0) (q : S →ₐ[A] T)
    (x : (Ideal.span (Set.range g) ^ 2 : Ideal R)) (hx : q (f x) = 0) :
    q (quotient A F R π g x) = 0 := by
  apply smul_right_injective T (pow_ne_zero 2 hπ)
  simp only [Algebra.smul_def, map_pow, mul_zero]
  have h := congrArg q (quotient_spec A F R π g x)
  simpa only [hx, map_mul, map_pow, q.commutes] using h.symm

end LocalDensityMass.SaturatedSquareDivision

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k]
@[reducible] def dividedQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def dividedAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def dividedClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def dividedClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def dividedClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def dividedClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance dividedClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- Noetherianity of the smooth chart derives finite generators of same J_E. -/
theorem exists_center_generators : ∃ t : ℕ, ∃ g : Fin t → Ambient G a c,
    Ideal.span (Set.range g) = integralIdeal G a c k (AlgebraicClosure k) := by
  letI : Algebra.Smooth A (Ambient G a c) := ambient_smooth G a c
  letI : IsNoetherianRing (Ambient G a c) := Algebra.FiniteType.isNoetherianRing A _
  exact Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (integralIdeal G a c k (AlgebraicClosure k)))

def centerGeneratorCount : ℕ := (exists_center_generators G a c k).choose

def centerGenerators : Fin (centerGeneratorCount G a c k) → Ambient G a c :=
  (exists_center_generators G a c k).choose_spec.choose

theorem centerGenerators_span : Ideal.span (Set.range (centerGenerators G a c k)) =
    integralIdeal G a c k (AlgebraicClosure k) :=
  (exists_center_generators G a c k).choose_spec.choose_spec

variable [IsDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] (π : A)

/-- Saturated ambient dilatation at the same integral center ideal. -/
abbrev DividedAmbient := AffineDilatation.Ring A F (Ambient G a c) π (centerGenerators G a c k)

/-- Saturated chart dilatation using the same transported generators. -/
abbrev Divided := AffineDilatation.Ring A F (Initial G a c) π
  (fun i => comparison G a c (centerGenerators G a c k i))

omit [IsDomain A] in
/-- The transported generators span precisely the open-center kernel. -/
theorem localized_centerGenerators_span :
    Ideal.span (Set.range (fun i => comparison G a c (centerGenerators G a c k i))) =
      RingHom.ker (originalCoordinates G a c k).toRingHom := by
  have he := congrArg (fun J : Ideal (Ambient G a c) => J.map (comparison G a c).toRingHom)
    (centerGenerators_span G a c k)
  rw [Ideal.map_span, ← Set.range_comp] at he
  rw [integralIdeal_eq_localized_comap,
    Ideal.map_comap_of_surjective (comparison G a c).toRingHom (comparison_surjective G a c),
    ← originalCoordinates_kernel] at he
  exact he

/-- The comparison coefficient map into the saturated chart. -/
def dividedCoefficient : Ambient G a c →ₐ[A] Divided G a c k F π :=
  (AffineDilatation.comparison A F (Initial G a c) π
    (fun i => comparison G a c (centerGenerators G a c k i))).comp (comparison G a c)

omit [IsDomain A] [IsFractionRing A F] in
/-- The same transported divided generators derive the center condition. -/
theorem dividedCoefficient_condition : AffineDilatation.CenterCondition A (Ambient G a c) π
    (centerGenerators G a c k) (dividedCoefficient G a c k F π) := by
  intro i
  exact ⟨AffineDilatation.coordinate A F (Initial G a c) π
    (fun j => comparison G a c (centerGenerators G a c k j)) i,
    (AffineDilatation.coordinate_relation A F (Initial G a c) π
      (fun j => comparison G a c (centerGenerators G a c k j)) i).symm⟩

/-- A genuine map between the two literal saturated charts, not a supplied factor. -/
def dividedComparison : DividedAmbient G a c k F π →ₐ[A] Divided G a c k F π :=
  AffineDilatation.lift A F (Ambient G a c) π (centerGenerators G a c k)
    (dividedCoefficient G a c k F π) (dividedCoefficient_condition G a c k F π)

@[simp] theorem dividedComparison_comparison :
    (dividedComparison G a c k F π).comp
      (AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k)) =
        dividedCoefficient G a c k F π :=
  AffineDilatation.lift_comparison A F (Ambient G a c) π (centerGenerators G a c k) _ _

omit [IsDomain A] [IsFractionRing A F] in
/-- All center-square elements have literal pi-squared divisibility after saturation. -/
theorem center_square_image_dvd {x : Ambient G a c}
    (hx : x ∈ integralIdeal G a c k (AlgebraicClosure k) ^ 2) :
    algebraMap A (DividedAmbient G a c k F π) π ^ 2 ∣
      AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k) x := by
  apply SaturatedSquareDivision.square_image_dvd A F (Ambient G a c) π (centerGenerators G a c k)
  rwa [centerGenerators_span]

omit [IsDomain A] [IsFractionRing A F] in
/-- The ambient divided chart is finite type. No divided smoothness premise. -/
theorem dividedAmbient_finiteType : Algebra.FiniteType A (DividedAmbient G a c k F π) := by
  letI : Algebra.Smooth A (Ambient G a c) := ambient_smooth G a c
  infer_instance

omit [IsDomain A] [IsFractionRing A F] in
/-- The divided chart remains finite type. -/
theorem divided_finiteType [Algebra.FiniteType A B] :
    Algebra.FiniteType A (Divided G a c k F π) := by
  infer_instance

/-- Literal saturation over the Dedekind base derives flatness. -/
theorem dividedAmbient_flat [IsDedekindDomain A] :
    Module.Flat A (DividedAmbient G a c k F π) := by infer_instance

theorem divided_flat [IsDedekindDomain A] :
    Module.Flat A (Divided G a c k F π) := by infer_instance

variable [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Algebra.FiniteType A B] [Fintype k]
variable (hπ : Irreducible π)
  (hk : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
  (hks : Function.Surjective (algebraMap A k))
  (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)

include hπ hk hks hr in
/-- Every old kernel equation derives its unique pi-squared quotient,
and that quotient lies in the new saturated comparison kernel. -/
theorem kernel_divided_equation (x : Ambient G a c) (hx : comparison G a c x = 0) :
    ∃! y : DividedAmbient G a c k F π,
      AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k) x =
        algebraMap A (DividedAmbient G a c k F π) π ^ 2 * y ∧
      dividedComparison G a c k F π y = 0 := by
  have hs : x ∈ Ideal.span (Set.range (centerGenerators G a c k)) ^ 2 := by
    rw [centerGenerators_span]
    exact kernel_mem_square G a c k π hπ hk hks hr x hx
  let z : (Ideal.span (Set.range (centerGenerators G a c k)) ^ 2 : Ideal (Ambient G a c)) := ⟨x, hs⟩
  let y := SaturatedSquareDivision.quotient A F (Ambient G a c) π (centerGenerators G a c k) z
  have he := SaturatedSquareDivision.quotient_spec A F (Ambient G a c) π (centerGenerators G a c k) z
  have hz : dividedComparison G a c k F π
      (AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k) x) = 0 := by
    rw [← AlgHom.comp_apply, dividedComparison_comparison]
    change AffineDilatation.comparison A F (Initial G a c) π
      (fun i => comparison G a c (centerGenerators G a c k i)) (comparison G a c x) = 0
    rw [hx, map_zero]
  have hy := SaturatedSquareDivision.quotient_image_zero A F (Ambient G a c) π
    (centerGenerators G a c k) hπ.ne_zero (dividedComparison G a c k F π) z hz
  exact ⟨y, ⟨he, hy⟩, fun w hw =>
    SaturatedSquareDivision.square_mul_injective A F (Ambient G a c) π
      (centerGenerators G a c k) hπ.ne_zero (hw.1.symm.trans he)⟩

include hπ hk hks hr in
/-- The divided kernel equation has the pi-squared Kähler law. -/
theorem kernel_divided_differential (x : Ambient G a c) (hx : comparison G a c x = 0) :
    ∃ y : DividedAmbient G a c k F π, dividedComparison G a c k F π y = 0 ∧
      KaehlerDifferential.D A (DividedAmbient G a c k F π)
        (AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k) x) =
          π ^ 2 • KaehlerDifferential.D A (DividedAmbient G a c k F π) y := by
  obtain ⟨y, ⟨he, hy⟩, _⟩ := kernel_divided_equation G a c k F π hπ hk hks hr x hx
  refine ⟨y, hy, ?_⟩
  rw [he, ← map_pow, ← Algebra.smul_def]
  exact (KaehlerDifferential.D A (DividedAmbient G a c k F π)).map_smul _ _

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every same stage constructs the saturated ambient/charts and unique pi-squared divided kernel equations, with their differential law. -/
theorem geometricDilatationStage_identityJacobian_dividedRelations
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
      Algebra.Smooth A (Ambient G a c) ∧
      Algebra.FiniteType A (Center.DividedAmbient G a c κ F D.uniformizer) ∧
      Module.Flat A (Center.DividedAmbient G a c κ F D.uniformizer) ∧
      Algebra.FiniteType A (Center.Divided G a c κ F D.uniformizer) ∧
      Module.Flat A (Center.Divided G a c κ F D.uniformizer) ∧
      (∀ x : Ambient G a c, comparison G a c x = 0 →
        (∃! y : Center.DividedAmbient G a c κ F D.uniformizer,
          AffineDilatation.comparison A F (Ambient G a c) D.uniformizer
            (Center.centerGenerators G a c κ) x =
              algebraMap A (Center.DividedAmbient G a c κ F D.uniformizer) D.uniformizer ^ 2 * y ∧
          Center.dividedComparison G a c κ F D.uniformizer y = 0) ∧
        ∃ y : Center.DividedAmbient G a c κ F D.uniformizer,
          Center.dividedComparison G a c κ F D.uniformizer y = 0 ∧
          KaehlerDifferential.D A (Center.DividedAmbient G a c κ F D.uniformizer)
            (AffineDilatation.comparison A F (Ambient G a c) D.uniformizer
              (Center.centerGenerators G a c κ) x) =
                D.uniformizer ^ 2 • KaehlerDifferential.D A
                  (Center.DividedAmbient G a c κ F D.uniformizer) y) := by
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
  have hk : Function.Surjective (algebraMap A κ) := D.reduction_surjective
  have hker : RingHom.ker (algebraMap A κ) = IsLocalRing.maximalIdeal A :=
    D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm
  exact ⟨r, a, c, hu, ambient_smooth G a c,
    Center.dividedAmbient_finiteType G a c κ F D.uniformizer,
    Center.dividedAmbient_flat G a c κ F D.uniformizer,
    Center.divided_finiteType G a c κ F D.uniformizer,
    Center.divided_flat G a c κ F D.uniformizer,
    fun x hx => ⟨Center.kernel_divided_equation G a c κ F D.uniformizer
      D.uniformizer_irreducible hker hk hr x hx,
      Center.kernel_divided_differential G a c κ F D.uniformizer
        D.uniformizer_irreducible hker hk hr x hx⟩⟩
end LocalDensityMass.BasedLattice
