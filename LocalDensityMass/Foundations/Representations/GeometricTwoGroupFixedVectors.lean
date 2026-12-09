import LocalDensityMass.Foundations.FiniteGroups.FiniteFieldPointFamilies
import LocalDensityMass.Foundations.FiniteGroups.CyclicPrimeExclusion
import LocalDensityMass.Foundations.FiniteGroups.FiniteFixedSpaceCompactness
import LocalDensityMass.Foundations.Representations.TwoGroupFixedVectors

/-! Full common fixed vectors for affine groups over finite fields:
finite coefficient families, prime-field orbit counting and finite-dimensional
fixed-space detection. Scheme triangularization is a separate obligation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineTwoGroupFixedVectors
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [Fintype k] [CharP k 2]
  [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

/-- Every finite family shares a finite group through its coefficient field. -/
theorem finite_family_fixed {V : Type u} [AddCommGroup V] [Module K V] [Nontrivial V]
    (ρ : (AffineEtaleReduction.affine (A := k) K ⟶ G) →* Module.End K V)
    (hG : IsPGroup 2 (AffineEtaleReduction.affine (A := k) K ⟶ G))
    (s : Finset (AffineEtaleReduction.affine (A := k) K ⟶ G)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ s, ρ g v = v := by
  classical
  obtain ⟨E,hE,q,hq⟩ := AffineFiniteFieldPoints.factor_family G (fun i : s => i.val)
  letI : FiniteDimensional k E := hE
  letI : Finite E := Module.finite_of_finite k
  letI : Finite (AffineEtaleReduction.affine (A := k) E ⟶ G) := AffineFiniteFieldPoints.finite G E
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
  have hE2 : IsPGroup 2 (AffineEtaleReduction.affine (A := k) E ⟶ G) :=
    hG.of_injective (AffineFiniteFieldPoints.precompose G E.val)
      (AffineFiniteFieldPoints.precompose_injective G E.val Subtype.val_injective)
  obtain ⟨v,hv,hfix⟩ := TwoGroupFixedVectors.finite_group_fixed
    (ρ.comp (AffineFiniteFieldPoints.precompose G E.val)) hE2
  refine ⟨v,hv,?_⟩
  intro g hg
  have h := hfix (q ⟨g,hg⟩)
  change ρ (AffineEtaleReduction.affineMap E.val ≫ q ⟨g,hg⟩) v = v at h
  simpa only [hq] using h

/-- The entire point group has a nonzero common fixed vector in every
nonzero finite-dimensional representation. No invariant-space certificate. -/
theorem common_fixed {V : Type u} [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Nontrivial V]
    (ρ : (AffineEtaleReduction.affine (A := k) K ⟶ G) →* Module.End K V)
    (hG : IsPGroup 2 (AffineEtaleReduction.affine (A := k) K ⟶ G)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v :=
  TwoGroupFixedVectors.fixed_of_finite_fixed ρ (finite_family_fixed G ρ hG)
end LocalDensityMass.AffineTwoGroupFixedVectors

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance fixedSourceGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance fixedSourceAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance fixedSourceFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
variable (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]

/-- The same geometric U-point group is an 2-group. -/
theorem reducedKernelGeometricPoints_isTwoGroup :
    IsPGroup 2 (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact IsPGroup.iff_orderOf.mpr (L.residualReducedKernelPoint_order_two_pow D m hm K)

/-- Every nonzero finite-dimensional geometric U-representation has
an nonzero vector fixed by the entire geometric point group. -/
theorem reducedKernelGeometricRepresentation_common_fixed
    {V : Type u} [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    (ρ : (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) →* Module.End K V) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v :=
  AffineTwoGroupFixedVectors.common_fixed (L.residualReducedKernelObject D m hm) ρ
    (L.reducedKernelGeometricPoints_isTwoGroup D m hm K)

end LocalDensityMass.BasedLattice
