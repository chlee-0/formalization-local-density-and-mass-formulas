import LocalDensityMass.Manuscript.Section06.ExteriorCotangentEquivalence
import LocalDensityMass.Geometry.Smoothening.SmoothCotangentRank
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Basis and full span on the whole JL. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Matrix CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice

-- Thin composition of library APIs over an abstract carrier avoids unfolding the model.
private theorem originalBasis_fractionIndependent
    {BaseRing ScalarRing Ambient IndexType : Type*} [CommRing BaseRing] [CommRing ScalarRing] [Algebra BaseRing ScalarRing] [IsFractionRing BaseRing ScalarRing]
    [AddCommMonoid Ambient] [Module BaseRing Ambient] [Module ScalarRing Ambient] [IsScalarTower BaseRing ScalarRing Ambient]
    (S : Submodule BaseRing Ambient) (b : Module.Basis IndexType BaseRing S) :
    LinearIndependent ScalarRing (fun a => ((b a : S) : Ambient)) := by
  have hi : LinearIndependent BaseRing (S.subtype ∘ b) :=
    (S.subtype.linearIndependent_iff_of_injOn
      (Submodule.injective_subtype S).injOn).mpr b.linearIndependent
  have hi' : LinearIndependent BaseRing (fun a => ((b a : S) : Ambient)) := by
    simpa only [Function.comp_def,Submodule.subtype_apply] using hi
  exact hi'.localization ScalarRing (nonZeroDivisors BaseRing)

universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- Dual basis transported to whole JL. -/
def integralExteriorBasis :
    Module.Basis (Fin (n * (n-1) / 2)) A (L.integralExteriorLattice D) :=
  (L.geometricDilatationSource_integralIdentityBasis D m hm).dualBasis.map
    (L.integralExteriorCotangentEquiv D m hm).symm

/-- Every transported basis vector has the same full rho matrix. -/
theorem integralExteriorBasis_matrix (a : Fin (n * (n-1) / 2)) :
    L.exteriorLieMap (L.integralExteriorBasis D m hm a).val =
      L.identityDualFieldMatrix D m
        ((L.geometricDilatationSource_integralIdentityBasis D m hm).dualBasis a) := by
  exact L.integralExteriorCotangentEquiv_symm_matrix D m hm _

/-- JL coordinates are cotangent evaluations. -/
theorem integralExteriorBasis_repr (z : L.integralExteriorLattice D)
    (a : Fin (n * (n-1) / 2)) :
    (L.integralExteriorBasis D m hm).repr z a =
      (L.integralExteriorCotangentEquiv D m hm z)
        (L.geometricDilatationSource_integralIdentityBasis D m hm a) := by
  let b := L.geometricDilatationSource_integralIdentityBasis D m hm
  change b.dualBasis.repr (L.integralExteriorCotangentEquiv D m hm z) a = _
  exact b.dualBasis_repr _ a

/-- The exhibited basis makes the integral exterior lattice finite and free. -/
theorem integralExteriorLattice_finite_free :
    Module.Finite A (L.integralExteriorLattice D) ∧
      Module.Free A (L.integralExteriorLattice D) := by
  let m0 := L.geometricDilatationStage_identityDefect D 0
  let b0 := L.integralExteriorBasis D m0 (le_refl _)
  exact ⟨Module.Finite.of_basis b0,Module.Free.of_basis b0⟩

/-- Same integral basis is independent over the fraction field. -/
theorem integralExteriorBasis_fraction_linearIndependent :
    LinearIndependent F (fun a => (L.integralExteriorBasis D m hm a).val) := by
  exact originalBasis_fractionIndependent (BaseRing := A) (ScalarRing := F)
    (L.integralExteriorLattice D) (L.integralExteriorBasis D m hm)

/-- The whole JL has full F-span,including rank1 empty basis. -/
theorem integralExteriorBasis_span :
    Submodule.span F (Set.range (fun a => (L.integralExteriorBasis D m hm a).val)) = ⊤ := by
  apply (L.integralExteriorBasis_fraction_linearIndependent D m hm).span_eq_top_of_card_eq_finrank'
  simp only [Fintype.card_fin,exteriorPower.finrank_eq,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin,Nat.choose_two_right]

/-- The integral exterior lattice J_L spans the exterior space over the fraction field. -/
theorem integralExteriorLattice_full :
    Submodule.span F (L.integralExteriorLattice D : Set (⋀[F]^2 (Fin n → F))) = ⊤ := by
  let m0 := L.geometricDilatationStage_identityDefect D 0
  have hs := L.integralExteriorBasis_span D m0 (le_refl _)
  apply top_unique
  rw [← hs]
  apply Submodule.span_mono
  rintro _ ⟨a,rfl⟩
  exact (L.integralExteriorBasis D m0 (le_refl _) a).property

-- Fullness here uses the cotangent rank and fraction-field independence.
-- Finite cutoff/stabilization is still separate,as are Cho determinant/volume/N/density.
end LocalDensityMass.BasedLattice
