import LocalDensityMass.Geometry.Smoothening.GenericIdentitySmoothness
import LocalDensityMass.Geometry.Kernel.IdentityComponent.LocalIdentityKernel

/-! The entire kernel of the same generic rational-identity local comparison.
This does not identify the integral or special-identity comparison algebras. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
attribute [local instance] Algebra.TensorProduct.rightAlgebra
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable {n s : ℕ} (G : Algebra.Generators A B (Fin n))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin n)
variable (F : Type u) [Field F] [Algebra A F]
variable (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap G a (minorImage G a c))))

/-- Local formal smoothness, finite free ambient differentials and the
proved point injection derive zero entire generic local comparison kernel. -/
theorem genericLocalKernel_eq_bot
    (h : Algebra.FormallySmooth F (B ⊗[A] F))
    (hd : Function.Injective (genericLocalDifferential G a c F ε hε)) :
    RingHom.ker (genericLocalComparison G a c F ε hε).toRingHom = ⊥ := by
  letI := genericAmbient_smooth G a c F
  letI := genericAmbientIdentity_formallySmooth G a c F ε hε
  letI := genericIdentity_formallySmooth G a c F ε hε h
  letI := genericAmbientIdentity_noetherian G a c F ε hε
  letI := RationalIdentity.point_kaehler_finite (genericAmbientCounit G a c F ε hε)
  letI := RationalIdentity.point_kaehler_free (genericAmbientCounit G a c F ε hε)
  exact LocalIdentityKernel.kernel_eq_bot _ _ _
    (genericLocalComparison_point G a c F ε hε)
    (genericLocalComparison_surjective G a c F ε hε)
    (RationalIdentity.localCounit_kernel _) (RationalIdentity.localCounit_kernel _) hd

/-- The same generic local comparison is bijective, with its scalar maps. -/
theorem genericLocalComparison_bijective
    (h : Algebra.FormallySmooth F (B ⊗[A] F))
    (hd : Function.Injective (genericLocalDifferential G a c F ε hε)) :
    Function.Bijective (genericLocalComparison G a c F ε hε) :=
  ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (genericLocalKernel_eq_bot G a c F ε hε h hd),
    genericLocalComparison_surjective G a c F ε hε⟩

/-- The constructed F-algebra equivalence is the literal GENERIC identity-local map. -/
def genericLocalEquiv
    (h : Algebra.FormallySmooth F (B ⊗[A] F))
    (hd : Function.Injective (genericLocalDifferential G a c F ε hε)) :
    GenericAmbientIdentity G a c F ε hε ≃ₐ[F] GenericIdentity G a c F ε hε :=
  AlgEquiv.ofBijective (genericLocalComparison G a c F ε hε)
    (genericLocalComparison_bijective G a c F ε hε h hd)

theorem genericLocalEquiv_apply
    (h : Algebra.FormallySmooth F (B ⊗[A] F))
    (hd : Function.Injective (genericLocalDifferential G a c F ε hε))
    (z : GenericAmbientIdentity G a c F ε hε) :
    genericLocalEquiv G a c F ε hε h hd z = genericLocalComparison G a c F ε hε z := rfl

/-- The entire constructed generic identity equivalence retains the counits. -/
theorem genericLocalEquiv_point
    (h : Algebra.FormallySmooth F (B ⊗[A] F))
    (hd : Function.Injective (genericLocalDifferential G a c F ε hε)) :
    (RationalIdentity.localCounit (genericCounit G a c F ε hε)).comp
      (genericLocalEquiv G a c F ε hε h hd).toAlgHom =
      RationalIdentity.localCounit (genericAmbientCounit G a c F ε hε) :=
  genericLocalComparison_point G a c F ε hε

/-- The inverse retains every image of the generic local comparison. -/
theorem genericLocalEquiv_symm_image
    (h : Algebra.FormallySmooth F (B ⊗[A] F))
    (hd : Function.Injective (genericLocalDifferential G a c F ε hε))
    (z : GenericAmbientIdentity G a c F ε hε) :
    (genericLocalEquiv G a c F ε hε h hd).symm
      (genericLocalComparison G a c F ε hε z) = z :=
  (genericLocalEquiv G a c F ε hε h hd).symm_apply_apply z

/-- The generic local equivalence retains every tensor coefficient. -/
theorem genericLocalEquiv_coefficient
    (h : Algebra.FormallySmooth F (B ⊗[A] F))
    (hd : Function.Injective (genericLocalDifferential G a c F ε hε))
    (t : F) (r : Ambient G a c) :
    genericLocalEquiv G a c F ε hε h hd (algebraMap _ _ (t ⊗ₜ[A] r)) =
      algebraMap _ _ (t ⊗ₜ[A] comparison G a c r) := by
  rw [genericLocalEquiv_apply, genericLocalComparison, RationalIdentity.comparison_algebraMap]
  rfl

/-- Base-formal smoothness and zero generic local kernel at same witnesses. -/
def GenericLocalKernelConclusion : Prop :=
  Algebra.FormallySmooth F (GenericAmbientIdentity G a c F ε hε) ∧
  Algebra.FormallySmooth F (GenericIdentity G a c F ε hε) ∧
  IsNoetherianRing (GenericAmbientIdentity G a c F ε hε) ∧
  RingHom.ker (genericLocalComparison G a c F ε hε).toRingHom = ⊥ ∧
  Function.Bijective (genericLocalComparison G a c F ε hε)

/-- Retained generic smoothness and point comparisons construct all kernel facts. -/
theorem genericLocalKernelConclusion_of_generic
    (hs : Algebra.Smooth F (B ⊗[A] F))
    (hg : GenericIdentityConclusion G a c F ε hε) :
    GenericLocalKernelConclusion G a c F ε hε := by
  letI := hs
  have hd := hg.2.2.2.1.1
  exact ⟨genericAmbientIdentity_formallySmooth G a c F ε hε,
    genericIdentity_formallySmooth G a c F ε hε inferInstance,
    genericAmbientIdentity_noetherian G a c F ε hε,
    genericLocalKernel_eq_bot G a c F ε hε inferInstance hd,
    genericLocalComparison_bijective G a c F ε hε inferInstance hd⟩

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every zero-defect source derives zero entire generic identity-local kernel at same witnesses. -/
theorem geometricDilatationStage_genericIdentityKernel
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
          GenericLocalKernelConclusion G a c F (counit (A := A) B.carrier) hε := by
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
  obtain ⟨r, a, c, hε, hr, hbase, hgen, hsmooth⟩ :=
    L.geometricDilatationStage_genericIdentityComparison D m hz
  exact ⟨r, a, c, hε, hr, hbase, hgen, hsmooth,
    genericLocalKernelConclusion_of_generic _ _ _ F _ hε hsmooth hgen⟩

/-- Numerical termination constructs zero entire GENERIC identity-local comparison kernel. -/
def geometricDilatationStage_genericIdentityKernel_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  L.geometricDilatationStage_genericIdentityKernel D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end LocalDensityMass.BasedLattice
