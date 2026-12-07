import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityCentralGraphKernelPair
import LocalDensityMass.Geometry.Kernel.SchemeKernel.DescendedKernelCharacterCocycle
import LocalDensityMass.Geometry.Smoothening.IdentityCentralGammaHopf

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {d : ℕ}
  (L : BasedLattice A F d) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance cocycleSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance cocycleSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance cocycleSourceCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance cocycleSourceIsoGroup : IsMonHom
    (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom :=
  (L.identityCentralElementaryGamma_group_iso D m hm).1
local instance cocycleSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
variable (R : Type u) [CommRing R] [Algebra κ R]
  [GrpObj (AffineEtaleReduction.affine (A := κ) R)]
  [Algebra R (L.identityCentralElementaryGamma D m hm)]
  [IsScalarTower κ R (L.identityCentralElementaryGamma D m hm)]
  [IsMonHom (AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm))]
  [Module.FaithfullyFlat R (L.identityCentralElementaryGamma D m hm)]
  {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (n : N ⟶ L.identityCentralElementaryObject D m hm) [IsMonHom n]
  (hk : IsPullback n (toUnit N)
    ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
      AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm))
    η[AffineEtaleReduction.affine (A := κ) R])
  (φ : N ⟶ AdditiveGroupScheme.object κ) [IsMonHom φ]

include hk in
/-- Same E supplies normalized regular coordinate and same descended
cocycle. TOP FF reflects H commutativity and all whole cocycle laws. -/
theorem identityCentralKernelCharacter_normalizedCocycle :
    IsCommMonObj (AffineEtaleReduction.affine (A := κ) R) ∧
      ∃ t : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
        η[L.identityCentralElementaryObject D m hm] ≫ t = η[AdditiveGroupScheme.object κ] ∧ n ≫ t = φ ∧
        ∃ c : AffineEtaleReduction.affine (A := κ) R ⊗ AffineEtaleReduction.affine (A := κ) R ⟶
            AdditiveGroupScheme.object κ,
          (((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
              AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm)) ⊗ₘ
            ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
              AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm))) ≫ c =
            KernelCharacterMultiplicationDefect.map t ∧ SchemeAdditiveCocycle.Normalized c := by
  obtain ⟨t,ht,hn,c,hc⟩ := L.identityCentralKernelCharacter_descendedDefect D m hm R n hk φ
  letI : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
    L.identityCentralElementary_isCommMonObj D m hm
  obtain ⟨hf,hs⟩ := AffineKernelCharacterQuotient.projection_flat_surjective (k := κ) R
    (L.identityCentralElementaryGamma D m hm)
  letI := hf
  letI := hs
  let e := ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)
  have hf' : Flat (e.hom ≫ AffineGaExtensionDescent.projection (k := κ) R
      (L.identityCentralElementaryGamma D m hm)).left := by
    change Flat (e.hom.left ≫ (AffineGaExtensionDescent.projection (k := κ) R _).left)
    infer_instance
  have hs' : Surjective (e.hom ≫ AffineGaExtensionDescent.projection (k := κ) R
      (L.identityCentralElementaryGamma D m hm)).left := by
    change Surjective (e.hom.left ≫ (AffineGaExtensionDescent.projection (k := κ) R _).left)
    infer_instance
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) R).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  exact ⟨AffineFaithfulFlatReflection.target_commutative _ hf' hs',t,ht,hn,c,hc,
    DescendedKernelCharacterCocycle.normalized _ t c hc hf' hs' ht⟩
end LocalDensityMass.BasedLattice
