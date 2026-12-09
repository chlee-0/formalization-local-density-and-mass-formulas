import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GenericIdentityLocalization
import LocalDensityMass.Geometry.Smoothening.AffineDilatationGenericFiber

/-! The same selected chart compared at its rational identity.
Local ring maps are surjective; cotangent maps are bijective at zero defect.
No local ring domain, dimension equality, or zero comparison kernel is asserted. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable {n s : ℕ} (G : Algebra.Generators A B (Fin n))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin n)
variable (F : Type u) [Field F] [Algebra A F]
variable (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap G a (minorImage G a c))))

/-- The selected ambient's counit, extended to the new field scalars. -/
def genericAmbientCounit : F ⊗[A] Ambient G a c →ₐ[F] F :=
  IdentityDifferential.tensorCounit (Ambient G a c)
    ((localizedAugmentation G a c ε hε).comp (comparison G a c)) F

/-- The minor-open has its same extended source counit. -/
def genericCounit : F ⊗[A] Initial G a c →ₐ[F] F :=
  IdentityDifferential.tensorCounit (Initial G a c)
    (localizedAugmentation G a c ε hε) F

/-- The scalar comparison retains the selected-equation quotient map. -/
def genericComparison : F ⊗[A] Ambient G a c →ₐ[F] F ⊗[A] Initial G a c :=
  IdentityDifferential.scalarComparison (Ambient G a c) F (comparison G a c)

theorem genericComparison_point :
    (genericCounit G a c F ε hε).comp (genericComparison G a c F) =
      genericAmbientCounit G a c F ε hε :=
  IdentityDifferential.scalarComparison_point _ _ _ _ _ rfl

abbrev GenericAmbientIdentity := RationalIdentity.PointRing (genericAmbientCounit G a c F ε hε)
abbrev GenericIdentity := RationalIdentity.PointRing (genericCounit G a c F ε hε)

/-- The generic comparison localized at both rational identities. -/
def genericLocalComparison : GenericAmbientIdentity G a c F ε hε →ₐ[F]
    GenericIdentity G a c F ε hε :=
  RationalIdentity.comparison _ _ _ (genericComparison_point G a c F ε hε)

/-- Algebra surjectivity survives field extension and both identity localizations. -/
theorem genericLocalComparison_surjective :
    Function.Surjective (genericLocalComparison G a c F ε hε) :=
  RationalIdentity.comparison_surjective _ _ _ _
    (IdentityDifferential.scalarComparison_surjective _ _ _ (comparison_surjective G a c))

/-- The entire rational-identity local comparison retains its counits. -/
theorem genericLocalComparison_point :
    (RationalIdentity.localCounit (genericCounit G a c F ε hε)).comp
      (genericLocalComparison G a c F ε hε) =
      RationalIdentity.localCounit (genericAmbientCounit G a c F ε hε) :=
  RationalIdentity.comparison_point _ _ _ _

/-- The augmented differential, including both identity localizations. -/
def genericLocalDifferential :=
  RationalIdentity.differential (genericAmbientCounit G a c F ε hε)
    (genericCounit G a c F ε hε) (genericComparison G a c F)
    (genericComparison_point G a c F ε hε)

/-- Identity comparison bijectivity retains the minor-open target. -/
theorem comparisonDifferential_bijective_of_chart
    (hb : Function.Bijective (chartDifferential G a c ε hε)) :
    Function.Bijective (comparisonDifferential G a c ε hε) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    apply hb.1
    exact congrArg (originalCotangentEquiv G a c ε hε) h
  · intro y
    obtain ⟨x, hx⟩ := hb.2 (originalCotangentEquiv G a c ε hε y)
    exact ⟨x, (originalCotangentEquiv G a c ε hε).injective hx⟩

/-- Old cotangent bijectivity transports through scalar and identity localizations. -/
theorem genericLocalDifferential_bijective
    (hb : Function.Bijective (chartDifferential G a c ε hε)) :
    Function.Bijective (genericLocalDifferential G a c F ε hε) :=
  RationalIdentity.differential_bijective _ _ _ _
    (IdentityDifferential.scalarDifferential_bijective _ _ _ _ _ rfl
      (comparisonDifferential_bijective_of_chart G a c ε hε hb))

/-- The same local map retains every integral tensor-coordinate differential. -/
theorem genericLocalDifferential_d (t : F) (r : Ambient G a c) :
    genericLocalDifferential G a c F ε hε
      (IdentityDifferential.d (GenericAmbientIdentity G a c F ε hε)
        (RationalIdentity.localCounit (genericAmbientCounit G a c F ε hε))
        (algebraMap _ _ (t ⊗ₜ[A] r))) =
      IdentityDifferential.d (GenericIdentity G a c F ε hε)
        (RationalIdentity.localCounit (genericCounit G a c F ε hε))
        (algebraMap _ _ (t ⊗ₜ[A] comparison G a c r)) := by
  rw [genericLocalDifferential, RationalIdentity.differential, IdentityDifferential.map_d,
    RationalIdentity.comparison_algebraMap]
  rfl

/-- Generic ambient smoothness is derived from the same submersive presentation. -/
theorem genericAmbient_smooth : Algebra.Smooth F (F ⊗[A] Ambient G a c) := by
  letI := ambient_smooth G a c
  infer_instance

/-- Constructed rational points/maps/smooth ambient/bijective identity differential.
This conclusion deliberately retains the open domain/dimension/kernel obligations. -/
def GenericIdentityConclusion : Prop :=
  (RationalIdentity.pointIdeal (genericAmbientCounit G a c F ε hε)).IsMaximal ∧
  (RationalIdentity.pointIdeal (genericCounit G a c F ε hε)).IsMaximal ∧
  Function.Surjective (genericLocalComparison G a c F ε hε) ∧
  Function.Bijective (genericLocalDifferential G a c F ε hε) ∧
  Algebra.Smooth F (F ⊗[A] Ambient G a c)

/-- All local comparison data are constructed from the proved OLD differential map. -/
theorem genericIdentityConclusion_of_bijective
    (hb : Function.Bijective (chartDifferential G a c ε hε)) :
    GenericIdentityConclusion G a c F ε hε :=
  ⟨RationalIdentity.pointIdeal_maximal _, RationalIdentity.pointIdeal_maximal _,
    genericLocalComparison_surjective G a c F ε hε,
    genericLocalDifferential_bijective G a c F ε hε hb, genericAmbient_smooth G a c F⟩

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every zero-defect source constructs generic rational-identity comparisons at same witnesses. -/
theorem geometricDilatationStage_genericIdentityComparison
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
          Algebra.Smooth F (B.carrier ⊗[A] F) := by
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
  obtain ⟨r, a, c, hε, hr, h⟩ := L.geometricDilatationStage_zeroDefectComparison D m hz
  have hbase := h
  obtain ⟨u, hu, d, j, v, hv, hvunit, hdiv, cfull, hfull, he,
    hret, hsquare, hsand, hcomp⟩ := h.2
  have hb : Function.Bijective (chartDifferential
      (SmoothCenterPresentation.finiteGenerators A B.carrier).2 a c
      (counit (A := A) B.carrier) hε) := hcomp.2.1
  exact ⟨r, a, c, hε, hr, hbase,
    genericIdentityConclusion_of_bijective _ _ _ F _ hε hb,
    L.geometricDilatationStage_genericAlgebra_smooth D m⟩

/-- Numerical termination constructs the generic identity comparisons. -/
def geometricDilatationStage_genericIdentityComparison_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  L.geometricDilatationStage_genericIdentityComparison D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end LocalDensityMass.BasedLattice
