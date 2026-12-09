import LocalDensityMass.Foundations.CotangentTheory.IdentityJacobianIntegralRelations
import LocalDensityMass.Foundations.GroupCentres.PermissibleCenterRelations

/-! The verified full-family density/cancellation property passes to the same
minor localization. This identifies the open-center ideal and upgrades
all chart kernel equations to its square, without a group on R'. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.LocalizedCenterRelations
universe u v
variable {R : Type u} [CommRing R]

/-- Clearing localization denominators preserves the density-driven divided
square property. No domain or nonzero-denominator premise is needed. -/
theorem divided_square_mem (M : Submonoid R) (S : Type v) [CommRing S]
    [Algebra R S] [IsLocalization M S] (J : Ideal R) (p : R)
    (hJ : ∀ b : R, p * b ∈ J ^ 2 → b ∈ J) {g : S}
    (hg : algebraMap R S p * g ∈ (J.map (algebraMap R S)) ^ 2) :
    g ∈ J.map (algebraMap R S) := by
  obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq M g
  have he : algebraMap R S p * IsLocalization.mk' S b s =
      IsLocalization.mk' S (p * b) s := by
    rw [← IsLocalization.mk'_one (M := M) S p, ← IsLocalization.mk'_mul]
    simp only [one_mul]
  rw [← Ideal.map_pow, he, IsLocalization.mk'_mem_map_algebraMap_iff] at hg
  obtain ⟨m, hm, hb⟩ := hg
  apply (IsLocalization.mk'_mem_map_algebraMap_iff M S J b s).mpr
  refine ⟨m, hm, hJ (m * b) ?_⟩
  simpa only [mul_left_comm] using hb

/-- The kernel of the localized coordinate map is the localized kernel
of the coordinates, including zero localizations. -/
theorem kernel_eq_map {C : Type v} [CommRing C] (f : R →+* C) (d : R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away d S]
    (T : Type*) [CommRing T] [Algebra C T] [IsLocalization.Away (f d) T]
    (q : S →+* T) (hq : ∀ b : R, q (algebraMap R S b) = algebraMap C T (f b)) :
    RingHom.ker q = (RingHom.ker f).map (algebraMap R S) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d) z
    have hb : algebraMap C T (f b) = 0 := by
      rw [← hq, ← IsLocalization.mk'_spec S b s, map_mul]
      change q (IsLocalization.mk' S b s) = 0 at hz
      rw [hz, zero_mul]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (f d)) T (f b)).mp hb
    apply (IsLocalization.mk'_mem_map_algebraMap_iff (Submonoid.powers d) S
      (RingHom.ker f) b s).mpr
    refine ⟨d ^ n, ⟨n, rfl⟩, ?_⟩
    change f (d ^ n * b) = 0
    simpa only [map_mul, map_pow] using hn
  · apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change q (algebraMap R S b) = 0
    rw [hq, hb, map_zero]

end LocalDensityMass.LocalizedCenterRelations

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k]
@[reducible] def openQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def openAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def closureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def closureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def closureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def closureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance closureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def openCenterCommRing :
    CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing

/-- The to-open-center coordinate map. -/
def originalCoordinates : Initial G a c →ₐ[A] Localized G a c k (AlgebraicClosure k) := by
  letI : Algebra B (Localized G a c k (AlgebraicClosure k)) :=
    (point G a c k (AlgebraicClosure k)).toAlgebra
  letI : IsScalarTower A B (Localized G a c k (AlgebraicClosure k)) := IsScalarTower.of_algHom _
  exact localizedPoint G a c _ (minor_unit G a c k (AlgebraicClosure k))

omit [IsNoetherianRing A] in
/-- Contracted-center coordinates have the same full-family integral kernel. -/
theorem coordinates_kernel :
    RingHom.ker (coordinates B (Descended.universalPoint (A := A) B k (AlgebraicClosure k))).toRingHom =
      Dilatation.integralIdeal (A := A) B k (AlgebraicClosure k) := by
  rw [Descended.universalPoint, coordinates_affineMap]
  ext b
  change Ideal.Quotient.mk (descendedIdeal (A := A) B k (AlgebraicClosure k))
    (1 ⊗ₜ[A] b) = 0 ↔ _
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The open-center kernel is precisely the localized full-family ideal. -/
theorem originalCoordinates_kernel :
    RingHom.ker (originalCoordinates G a c k).toRingHom =
      (Dilatation.integralIdeal (A := A) B k (AlgebraicClosure k)).map
        (algebraMap B (Initial G a c)) := by
  letI : Algebra B (Localized G a c k (AlgebraicClosure k)) :=
    (point G a c k (AlgebraicClosure k)).toAlgebra
  letI : IsScalarTower A B (Localized G a c k (AlgebraicClosure k)) := IsScalarTower.of_algHom _
  rw [← coordinates_kernel k]
  letI : IsLocalization.Away
      ((coordinates B (Descended.universalPoint (A := A) B k (AlgebraicClosure k))).toRingHom
        (quotientMap G a (minorImage G a c))) (Localized G a c k (AlgebraicClosure k)) :=
    centerAwayCoordinates G a c k (AlgebraicClosure k)
  apply LocalizedCenterRelations.kernel_eq_map
    (coordinates B (Descended.universalPoint (A := A) B k (AlgebraicClosure k))).toRingHom
    (quotientMap G a (minorImage G a c))
  intro b
  exact localizedPoint_apply G a c _ (minor_unit G a c k (AlgebraicClosure k)) b

/-- The ambient integral ideal is the comparison preimage of the same
localized ideal. There is no map from E to the unlocalized group here. -/
theorem integralIdeal_eq_localized_comap : integralIdeal G a c k (AlgebraicClosure k) =
    ((Dilatation.integralIdeal (A := A) B k (AlgebraicClosure k)).map
      (algebraMap B (Initial G a c))).comap (comparison G a c).toRingHom := by
  rw [← originalCoordinates_kernel G a c k]
  rfl

variable [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Algebra.FiniteType A B]
variable (π : A) (hπ : Irreducible π)
  (hk : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)

include hπ hk in
/-- The verified density/cancellation argument passes to the same minor-localized algebra; its group structure is used only before localization. -/
theorem localized_divided_square_mem {g : Initial G a c}
    (hg : algebraMap A (Initial G a c) π * g ∈
      (RingHom.ker (originalCoordinates G a c k).toRingHom) ^ 2) :
    g ∈ RingHom.ker (originalCoordinates G a c k).toRingHom := by
  rw [originalCoordinates_kernel] at hg ⊢
  have he : algebraMap A (Initial G a c) π =
      algebraMap B (Initial G a c) (algebraMap A B π) := IsScalarTower.algebraMap_apply A B _ π
  rw [he] at hg
  exact LocalizedCenterRelations.divided_square_mem
    (Submonoid.powers (quotientMap G a (minorImage G a c))) (Initial G a c) _ _
    (fun b hb => Dilatation.divided_square_mem B k π hπ hk hb) hg

include hπ hk in
/-- An equation πg+h with quadratic center term forces its same
ambient coefficient g into J_E, by transport to the localized ideal. -/
theorem presentation_divided_relation {g h : Ambient G a c}
    (hh : h ∈ integralIdeal G a c k (AlgebraicClosure k) ^ 2)
    (he : comparison G a c (algebraMap A (Ambient G a c) π * g + h) = 0) :
    g ∈ integralIdeal G a c k (AlgebraicClosure k) := by
  change originalCoordinates G a c k (comparison G a c g) = 0
  apply localized_divided_square_mem G a c k π hπ hk
  have hm := Ideal.mem_map_of_mem (comparison G a c).toRingHom hh
  rw [Ideal.map_pow] at hm
  have hj : (integralIdeal G a c k (AlgebraicClosure k)).map
      (comparison G a c).toRingHom ≤ RingHom.ker (originalCoordinates G a c k).toRingHom :=
    Ideal.map_le_iff_le_comap.mpr (by rfl)
  have hn := (pow_le_pow_left' hj 2) hm
  have hz : algebraMap A (Initial G a c) π * comparison G a c g = -comparison G a c h := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [map_add, map_mul, (comparison G a c).commutes] using he
  rw [hz]
  exact neg_mem hn

include π hπ hk in
/-- All chart kernel equations vanish to second order on the same open center. -/
theorem kernel_mem_square [Fintype k] (hks : Function.Surjective (algebraMap A k))
    (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)
    (x : Ambient G a c) (hx : comparison G a c x = 0) :
    x ∈ integralIdeal G a c k (AlgebraicClosure k) ^ 2 := by
  have hker : RingHom.ker (algebraMap A k) = Ideal.span {π} := hk.trans hπ.maximalIdeal_eq
  letI : Algebra.IsAlgebraic k (AlgebraicClosure k) := AlgebraicClosure.isAlgebraic k
  obtain ⟨g, h, hh, he⟩ := kernel_exists_pi_add_square G a c k (AlgebraicClosure k) hks π hker hr x hx
  have hg := presentation_divided_relation G a c k π hπ hk hh (he ▸ hx)
  have hp : algebraMap A (Ambient G a c) π ∈ integralIdeal G a c k (AlgebraicClosure k) := by
    change ambientCoordinates G a c k (AlgebraicClosure k) (algebraMap A (Ambient G a c) π) = 0
    rw [(ambientCoordinates G a c k (AlgebraicClosure k)).commutes]
    have hz : algebraMap A k π = 0 := by
      change π ∈ RingHom.ker (algebraMap A k)
      rw [hker]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap k (Localized G a c k (AlgebraicClosure k)) (algebraMap A k π) = 0
    rw [hz, map_zero]
  rw [he]
  exact Ideal.add_mem _ (by simpa only [pow_two] using Ideal.mul_mem_mul hp hg) hh

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every same stage derives all ambient-to-kernel
relations in the square of the same localized contracted-center ideal. -/
theorem geometricDilatationStage_identityJacobian_kernelSquares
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
      (∀ x : Ambient G a c, comparison G a c x = 0 →
        x ∈ Center.integralIdeal G a c κ (AlgebraicClosure κ) ^ 2) := by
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
    fun x hx => Center.kernel_mem_square G a c κ D.uniformizer
      D.uniformizer_irreducible hker hk hr x hx⟩
end LocalDensityMass.BasedLattice
