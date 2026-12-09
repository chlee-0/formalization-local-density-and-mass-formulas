import LocalDensityMass.Geometry.Kernel.SchemeKernel.FiniteKernelNeighborhood
import LocalDensityMass.Foundations.AffineGeometry.Points.IdentityPointLocalization
import LocalDensityMass.Geometry.Kernel.IdentityComponent.SpecialIdentityKernel

/-! GLOBAL stage identity local ring and a finite-presentation
smooth identity neighborhood, derived at same retained witnesses.
No global group smoothness or eq2a certificate is supplied. -/
noncomputable section
open scoped TensorProduct
open CategoryTheory
namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
  [IsNoetherianRing A]
variable {n s : ℕ} (G : Algebra.Generators A B (Fin n))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin n)
variable (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap G a (minorImage G a c))))

omit [IsLocalRing A] in
/-- The minor localization retains the entire counit. -/
theorem originalCoefficient_point :
    (localizedAugmentation G a c ε hε).comp (IsScalarTower.toAlgHom A B (Initial G a c)) = ε := by
  ext b
  exact localizedAugmentation_apply G a c ε hε b

/-- The global identity ring equals the retained minor identity ring. -/
def originalIdentityEquiv : SpecialIdentity.PointRing ε ≃ₐ[A] SpecialFiberIdentityLocalRing G a c ε hε :=
  SpecialIdentity.awayPointEquiv ε (quotientMap G a (minorImage G a c)) hε
    (localizedAugmentation G a c ε hε) (originalCoefficient_point G a c ε hε)

/-- All global coefficients survive the identity-ring equivalence. -/
theorem originalIdentityEquiv_coefficient (b : B) :
    originalIdentityEquiv G a c ε hε (algebraMap B (SpecialIdentity.PointRing ε) b) =
      algebraMap (Initial G a c) (SpecialFiberIdentityLocalRing G a c ε hε)
        (algebraMap B (Initial G a c) b) :=
  SpecialIdentity.awayPointEquiv_coefficient _ _ _ _ _ b

/-- The entire A-point is preserved by the true global identity equivalence. -/
theorem originalIdentityEquiv_point :
    (SpecialIdentity.localCounit (localizedAugmentation G a c ε hε)).comp
      (originalIdentityEquiv G a c ε hε).toAlgHom = SpecialIdentity.localCounit ε :=
  SpecialIdentity.awayPointEquiv_point _ _ _ _ _

/-- The two-principal-open source neighborhood, without choosing a new algebra. -/
abbrev IdentityOpen (t : Ambient G a c) := Localization.Away (comparison G a c t)

/-- The identity open has an entire A-counit at its derived unit value. -/
def identityOpenCounit (t : Ambient G a c)
    (ht : IsUnit (localizedAugmentation G a c ε hε (comparison G a c t))) :
    IdentityOpen G a c t →ₐ[A] A :=
  FiniteKernelNeighborhood.awayCounit (localizedAugmentation G a c ε hε) _ ht

omit [IsLocalRing A] in
/-- All global source coefficients retain the counit on the new open. -/
theorem identityOpenCounit_global_coefficient (t : Ambient G a c)
    (ht : IsUnit (localizedAugmentation G a c ε hε (comparison G a c t))) (b : B) :
    identityOpenCounit G a c ε hε t ht (algebraMap B (IdentityOpen G a c t) b) = ε b := by
  rw [IsScalarTower.algebraMap_apply B (Initial G a c) (IdentityOpen G a c t),
    identityOpenCounit, FiniteKernelNeighborhood.awayCounit_coefficient,
    localizedAugmentation_apply]

omit [IsLocalRing A] in
/-- The neighborhood maps as an OPEN IMMERSION into the global source scheme. -/
theorem identityOpen_immersion (t : Ambient G a c) :
    AlgebraicGeometry.IsOpenImmersion (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap B (IdentityOpen G a c t)))) := by
  letI := AlgebraicGeometry.IsOpenImmersion.of_isLocalization
    (quotientMap G a (minorImage G a c)) (S := Initial G a c)
  letI := AlgebraicGeometry.IsOpenImmersion.of_isLocalization
    (comparison G a c t) (S := IdentityOpen G a c t)
  have he : algebraMap B (IdentityOpen G a c t) =
      (algebraMap (Initial G a c) (IdentityOpen G a c t)).comp
        (algebraMap B (Initial G a c)) := IsScalarTower.algebraMap_eq _ _ _
  rw [he]
  change AlgebraicGeometry.IsOpenImmersion (AlgebraicGeometry.Spec.map
    (CommRingCat.ofHom (algebraMap B (Initial G a c)) ≫
      CommRingCat.ofHom (algebraMap (Initial G a c) (IdentityOpen G a c t))))
  rw [AlgebraicGeometry.Spec.map_comp]
  infer_instance

variable [IsDomain A] (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (hg : GenericLocalKernelConclusion G a c F ε hε)
include hg

/-- Base-formal smoothness of the GLOBAL stage identity local ring. -/
theorem globalIdentity_formallySmooth : Algebra.FormallySmooth A (SpecialIdentity.PointRing ε) := by
  letI := specialFiberIdentityLocalRing_formallySmooth G a c ε hε F hg
  exact Algebra.FormallySmooth.of_equiv (originalIdentityEquiv G a c ε hε).symm

/-- Base-H1 of the GLOBAL stage identity local ring vanishes. -/
theorem globalIdentity_h1 : Subsingleton (Algebra.H1Cotangent A (SpecialIdentity.PointRing ε)) := by
  letI := globalIdentity_formallySmooth G a c ε hε F hg
  infer_instance

/-- A unit-counit principal identity neighborhood is genuinely Smooth and finitely presented over A. -/
theorem exists_smoothIdentityNeighborhood :
    ∃ t : Ambient G a c,
      IsUnit (specialAmbientCounit G a c ε hε t) ∧
      IsUnit (localizedAugmentation G a c ε hε (comparison G a c t)) ∧
      (∀ x ∈ RingHom.ker (comparison G a c).toRingHom, t * x = 0) ∧
      Function.Bijective (FiniteKernelNeighborhood.awayComparison (comparison G a c) t) ∧
      Algebra.Smooth A (Localization.Away (comparison G a c t)) ∧
      Algebra.FinitePresentation A (Localization.Away (comparison G a c t)) := by
  letI := ambient_smooth G a c
  letI := Algebra.FiniteType.isNoetherianRing A (Ambient G a c)
  obtain ⟨t, ht, hp, hker, hbij, hs⟩ := FiniteKernelNeighborhood.exists_smooth_open
    (specialAmbientCounit G a c ε hε) (localizedAugmentation G a c ε hε)
    (comparison G a c) rfl (comparison_surjective G a c)
    (specialLocalComparison_bijective G a c ε hε F hg).injective
  letI := hs
  exact ⟨t, ht, hp, hker, hbij, hs, inferInstance⟩

/-- The smooth identity open retains its point and source/structure morphisms. -/
theorem exists_smoothIdentityOpen :
    ∃ (t : Ambient G a c) (ht : IsUnit (localizedAugmentation G a c ε hε (comparison G a c t))),
      IsUnit (specialAmbientCounit G a c ε hε t) ∧
      (∀ x ∈ RingHom.ker (comparison G a c).toRingHom, t * x = 0) ∧
      Function.Bijective (FiniteKernelNeighborhood.awayComparison (comparison G a c) t) ∧
      Algebra.Smooth A (IdentityOpen G a c t) ∧
      Algebra.FinitePresentation A (IdentityOpen G a c t) ∧
      AlgebraicGeometry.IsOpenImmersion (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap B (IdentityOpen G a c t)))) ∧
      AlgebraicGeometry.Smooth (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap A (IdentityOpen G a c t)))) ∧
      ∀ b : B, identityOpenCounit G a c ε hε t ht (algebraMap B (IdentityOpen G a c t) b) = ε b := by
  obtain ⟨t, ht, hp, hker, hbij, hs, hfp⟩ := exists_smoothIdentityNeighborhood G a c ε hε F hg
  have hscheme : AlgebraicGeometry.Smooth (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap A (IdentityOpen G a c t)))) := by
    apply (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr hs
  exact ⟨t, hp, ht, hker, hbij, hs, hfp, identityOpen_immersion G a c t, hscheme,
    identityOpenCounit_global_coefficient G a c ε hε t hp⟩

/-- All conclusions refer to the source ring/counit and selected open. -/
def IdentityNeighborhoodConclusion : Prop :=
  Algebra.FormallySmooth A (SpecialIdentity.PointRing ε) ∧
  Subsingleton (Algebra.H1Cotangent A (SpecialIdentity.PointRing ε)) ∧
  ∃ (t : Ambient G a c) (ht : IsUnit (localizedAugmentation G a c ε hε (comparison G a c t))),
    IsUnit (specialAmbientCounit G a c ε hε t) ∧
    (∀ x ∈ RingHom.ker (comparison G a c).toRingHom, t * x = 0) ∧
    Function.Bijective (FiniteKernelNeighborhood.awayComparison (comparison G a c) t) ∧
    Algebra.Smooth A (IdentityOpen G a c t) ∧
    Algebra.FinitePresentation A (IdentityOpen G a c t) ∧
    AlgebraicGeometry.IsOpenImmersion (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap B (IdentityOpen G a c t)))) ∧
    AlgebraicGeometry.Smooth (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap A (IdentityOpen G a c t)))) ∧
    ∀ b : B, identityOpenCounit G a c ε hε t ht (algebraMap B (IdentityOpen G a c t) b) = ε b

theorem identityNeighborhoodConclusion : IdentityNeighborhoodConclusion G a c ε hε :=
  ⟨globalIdentity_formallySmooth G a c ε hε F hg, globalIdentity_h1 G a c ε hε F hg,
    exists_smoothIdentityOpen G a c ε hε F hg⟩

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every zero-defect source constructs the global identity-local H1 and a smooth identity neighborhood. -/
theorem geometricDilatationStage_smoothIdentityNeighborhood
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
          SpecialIdentityConclusion G a c F (counit (A := A) B.carrier) hε ∧
          SpecialCompletionConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialCoordinateConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialParameterCompletionConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialSecondOrderConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialLiftedAdicConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialCompletedCoordinateConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialLocalKernelConclusion G a c (counit (A := A) B.carrier) hε F ∧
          IdentityNeighborhoodConclusion G a c (counit (A := A) B.carrier) hε := by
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
  obtain ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates, hparameters, hsecond, hlifted, hcompleted, hlocal⟩ :=
    L.geometricDilatationStage_specialIdentityKernel D m hz
  exact ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates, hparameters, hsecond, hlifted,
    hcompleted, hlocal, identityNeighborhoodConclusion _ _ _ _ hε F hkernel⟩

/-- Numerical termination constructs special-identity comparisons. -/
def geometricDilatationStage_smoothIdentityNeighborhood_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  L.geometricDilatationStage_smoothIdentityNeighborhood D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end LocalDensityMass.BasedLattice
