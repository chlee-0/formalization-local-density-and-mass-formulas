import LocalDensityMass.Foundations.AffineGeometry.Morphisms.SpecialIdentityLocalization
import LocalDensityMass.Geometry.Kernel.IdentityComponent.GenericIdentityKernel

/-! Same selected chart at the special identity and its map to the
generic identity. Generic kernel vanishing is transported, not reflected without
an injection. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
  [IsNoetherianRing A]
variable {n s : ℕ} (G : Algebra.Generators A B (Fin n))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin n)
variable (F : Type u) [Field F] [Algebra A F]
variable (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap G a (minorImage G a c))))

/-- The same selected ambient integral counit. -/
def specialAmbientCounit : Ambient G a c →ₐ[A] A :=
  (localizedAugmentation G a c ε hε).comp (comparison G a c)

abbrev SpecialAmbientIdentity := SpecialIdentity.PointRing (specialAmbientCounit G a c ε hε)
abbrev SpecialFiberIdentityLocalRing := SpecialIdentity.PointRing (localizedAugmentation G a c ε hε)

/-- The selected comparison at both special identities. -/
def specialLocalComparison : SpecialAmbientIdentity G a c ε hε →ₐ[A]
    SpecialFiberIdentityLocalRing G a c ε hε :=
  SpecialIdentity.comparison _ _ (comparison G a c) rfl

/-- Surjectivity survives the same special-identity localizations. -/
theorem specialLocalComparison_surjective :
    Function.Surjective (specialLocalComparison G a c ε hε) :=
  SpecialIdentity.comparison_surjective _ _ _ _ (comparison_surjective G a c)

/-- The entire special comparison retains the A-valued counits. -/
theorem specialLocalComparison_point :
    (SpecialIdentity.localCounit (localizedAugmentation G a c ε hε)).comp
      (specialLocalComparison G a c ε hε) =
      SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε) :=
  SpecialIdentity.comparison_point _ _ _ _

/-- Smooth ambient data give formal smoothness over the base-A. -/
theorem specialAmbientIdentity_formallySmooth :
    Algebra.FormallySmooth A (SpecialAmbientIdentity G a c ε hε) := by
  letI := ambient_smooth G a c
  letI := Algebra.FormallySmooth.of_isLocalization
    (Rₘ := SpecialAmbientIdentity G a c ε hε)
    (SpecialIdentity.pointIdeal (specialAmbientCounit G a c ε hε)).primeCompl
  exact Algebra.FormallySmooth.comp A (Ambient G a c) _

/-- The same special ambient local ring is noetherian. -/
theorem specialAmbientIdentity_noetherian :
    IsNoetherianRing (SpecialAmbientIdentity G a c ε hε) := by
  letI := ambient_smooth G a c
  letI := Algebra.FiniteType.isNoetherianRing A (Ambient G a c)
  infer_instance

/-- The special point differential uses the same counit and selected comparison. -/
def specialLocalDifferential := SpecialIdentity.differential
  (specialAmbientCounit G a c ε hε) (localizedAugmentation G a c ε hε)
  (comparison G a c) rfl

/-- Zero-defect OLD cotangent bijectivity survives the special localizations. -/
theorem specialLocalDifferential_bijective
    (hb : Function.Bijective (chartDifferential G a c ε hε)) :
    Function.Bijective (specialLocalDifferential G a c ε hε) :=
  SpecialIdentity.differential_bijective _ _ _ _
    (comparisonDifferential_bijective_of_chart G a c ε hε hb)

/-- The special ambient ring maps to its same generic rational identity. -/
def specialAmbientToGeneric : SpecialAmbientIdentity G a c ε hε →ₐ[A]
    GenericAmbientIdentity G a c F ε hε :=
  SpecialIdentity.toGeneric F (specialAmbientCounit G a c ε hε)

/-- The special source-minor ring maps to its same generic rational identity. -/
def specialToGeneric : SpecialFiberIdentityLocalRing G a c ε hε →ₐ[A]
    GenericIdentity G a c F ε hε :=
  SpecialIdentity.toGeneric F (localizedAugmentation G a c ε hε)

/-- Entire special/generic comparison square, with scalar maps. -/
theorem specialGeneric_square :
    (specialToGeneric G a c F ε hε).comp (specialLocalComparison G a c ε hε) =
      ((genericLocalComparison G a c F ε hε).restrictScalars A).comp
        (specialAmbientToGeneric G a c F ε hε) :=
  SpecialIdentity.toGeneric_square F _ _ _ rfl

/-- Every element of the entire special comparison kernel is zero at the generic identity. -/
theorem specialKernel_generic_zero
    (hg : GenericLocalKernelConclusion G a c F ε hε)
    (z : SpecialAmbientIdentity G a c ε hε)
    (hz : specialLocalComparison G a c ε hε z = 0) :
    specialAmbientToGeneric G a c F ε hε z = 0 :=
  SpecialIdentity.kernel_toGeneric_zero F _ _ _ rfl hg.2.2.2.2.1 z hz

/-- Special-to-generic injection would reflect zero kernel. It remains an
explicit hypothesis here, not a consequence of arbitrary free differentials. -/
theorem specialLocalComparison_bijective_of_injective
    (hg : GenericLocalKernelConclusion G a c F ε hε)
    (hi : Function.Injective (specialAmbientToGeneric G a c F ε hε)) :
    Function.Bijective (specialLocalComparison G a c ε hε) :=
  ⟨SpecialIdentity.comparison_injective_of_toGeneric F _ _ _ rfl hg.2.2.2.2.1 hi,
    specialLocalComparison_surjective G a c ε hε⟩

/-- Constructed special points/maps, base-formal smoothness of the ambient,
point differential and entire kernel-image vanishing. No special kernel-zero field. -/
def SpecialIdentityConclusion : Prop :=
  Algebra.FormallySmooth A (SpecialAmbientIdentity G a c ε hε) ∧
  IsNoetherianRing (SpecialAmbientIdentity G a c ε hε) ∧
  Function.Surjective (specialLocalComparison G a c ε hε) ∧
  Function.Bijective (specialLocalDifferential G a c ε hε) ∧
  ∀ z, specialLocalComparison G a c ε hε z = 0 →
    specialAmbientToGeneric G a c F ε hε z = 0

theorem specialIdentityConclusion_of_generic
    (hb : Function.Bijective (chartDifferential G a c ε hε))
    (hg : GenericLocalKernelConclusion G a c F ε hε) :
    SpecialIdentityConclusion G a c F ε hε :=
  ⟨specialAmbientIdentity_formallySmooth G a c ε hε,
    specialAmbientIdentity_noetherian G a c ε hε,
    specialLocalComparison_surjective G a c ε hε,
    specialLocalDifferential_bijective G a c ε hε hb,
    specialKernel_generic_zero G a c F ε hε hg⟩

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every zero-defect source derives special identity maps and entire generic kernel-image vanishing at same witnesses. -/
theorem geometricDilatationStage_specialIdentityComparison
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hz : L.geometricDilatationStage_identityDefect D m = 0) :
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
          Center.ZeroDefectComparisonNeighborhood G a c κ F D.reduction_surjective
            D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε
            D.uniformizer_irreducible
            (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm) hr ∧
          GenericIdentityConclusion G a c F (counit (A := A) B.carrier) hε ∧
          Algebra.Smooth F (B.carrier ⊗[A] F) ∧
          GenericLocalKernelConclusion G a c F (counit (A := A) B.carrier) hε ∧
          SpecialIdentityConclusion G a c F (counit (A := A) B.carrier) hε := by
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
  obtain ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel⟩ :=
    L.geometricDilatationStage_genericIdentityKernel D m hz
  have hold := hbase
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he,
    hret, hsquare, hsand, hcomp⟩ := hold.2
  have hb : Function.Bijective (chartDifferential
      (SmoothCenterPresentation.finiteGenerators A B.carrier).2 a c
      (counit (A := A) B.carrier) hε) := hcomp.2.1
  exact ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel,
    specialIdentityConclusion_of_generic _ _ _ F _ hε hb hkernel⟩

/-- Numerical termination constructs special-identity comparisons. -/
def geometricDilatationStage_specialIdentityComparison_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  L.geometricDilatationStage_specialIdentityComparison D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end LocalDensityMass.BasedLattice
