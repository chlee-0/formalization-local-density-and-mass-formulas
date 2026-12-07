import LocalDensityMass.Geometry.Smoothening.GenericCotangentRank
import LocalDensityMass.Foundations.CommutativeAlgebra.AugmentationIdealGeneration
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GenericIdentityLocalization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! The cotangent-rank upper bound for local dimension. Local Nakayama and
Krull's height theorem bound the same rational-point local ring by its cotangent rank. No smoothness, regularity or completion dimension is assumed. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.CotangentKrullBound
open AffineEtaleReduction
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
variable (ε : R →ₐ[K] K) [IsLocalRing R] [IsNoetherianRing R]
  [Algebra.EssFiniteType K R]

/-- The finite cotangent basis lifts to generators of the whole maximal
ideal; height bounds use no dimension or regular-local certificate. -/
theorem local_krullDim_le_identityRank :
    ringKrullDim R ≤ (Module.finrank K (IdentityDifferential.Module R ε) : WithBot ENat) := by
  classical
  let I := IdentityDifferential.augmentationIdeal R ε
  letI : Module.Finite K (IdentityDifferential.Module R ε) := by
    unfold IdentityDifferential.Module
    infer_instance
  letI : Module.Finite K I.Cotangent :=
    Module.Finite.equiv (IdentityDifferential.cotangentEquiv R ε)
  let b := Module.finBasis K I.Cotangent
  let g (i : Fin (Module.finrank K I.Cotangent)) : I :=
    Classical.choose (Ideal.toCotangent_surjective I (b i))
  have hg (i) : b i = Ideal.toCotangent I (g i) :=
    (Classical.choose_spec (Ideal.toCotangent_surjective I (b i))).symm
  have hs : I = Ideal.span (Set.range (fun i => (g i : R))) :=
    AugmentationIdealGeneration.eq_span ε g b hg
  have hm : I = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective
      ε.toRingHom (RationalIdentity.counit_surjective ε))
  have hc : (Set.range (fun i => (g i : R))).ncard ≤ Module.finrank K I.Cotangent := by
    simpa using Set.ncard_image_le (f := fun i => (g i : R))
      (Set.finite_univ : (Set.univ : Set (Fin (Module.finrank K I.Cotangent))).Finite)
  have hr : I.spanFinrank ≤ Module.finrank K I.Cotangent := by
    nth_rw 1 [hs]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range _)).trans
      hc
  have ht : ringKrullDim R ≤ (Module.finrank K I.Cotangent : WithBot ENat) :=
    (ringKrullDim_le_spanFinrank_maximalIdeal R).trans (by
      rw [← hm]
      exact_mod_cast hr)
  rw [← (IdentityDifferential.cotangentEquiv R ε).finrank_eq] at ht
  exact ht
end LocalDensityMass.CotangentKrullBound

namespace LocalDensityMass.RationalIdentity
open AffineEtaleReduction
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
  [Algebra.FiniteType K R]

/-- The same counit-kernel localization has local dimension at most the
cotangent rank, with no smoothness hypothesis. -/
theorem point_krullDim_le_identityRank (ε : R →ₐ[K] K) :
    ringKrullDim (PointRing ε) ≤
      (Module.finrank K (IdentityDifferential.Module R ε) : WithBot ENat) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have h := CotangentKrullBound.local_krullDim_le_identityRank (localCounit ε)
  rw [(cotangentEquiv ε).finrank_eq] at h
  exact h
end LocalDensityMass.RationalIdentity

open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable {E : Type u} [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]

/-- Every generic field point has its local Krull upper bound.
The lower direction, pure scheme dimension and DVR specialization remain open. -/
theorem geometricDilatationSource_genericPoint_localKrullDim_le (m : ℕ)
    (x : affine (A := A) E ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    ringKrullDim (RationalIdentity.PointRing
      (pointEvaluation (L.geometricDilatationStage D m).carrier x)) ≤
        ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  letI : Algebra.FiniteType A (L.geometricDilatationStage D m).carrier := inferInstance
  have h := RationalIdentity.point_krullDim_le_identityRank
    (pointEvaluation (L.geometricDilatationStage D m).carrier x)
  rw [L.geometricDilatationSource_genericPointCotangent_finrank D m x] at h
  exact h
end LocalDensityMass.BasedLattice
