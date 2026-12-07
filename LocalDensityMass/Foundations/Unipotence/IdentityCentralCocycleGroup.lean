import LocalDensityMass.Foundations.Unipotence.SchemeCocycleExtension
import LocalDensityMass.Foundations.Unipotence.IdentityCentralDescendedCocycle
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
local instance twistedSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance twistedSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance twistedSourceCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance twistedSourceIsoGroup : IsMonHom
    (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom :=
  (L.identityCentralElementaryGamma_group_iso D m hm).1
local instance twistedSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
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
/-- Normalized t/c construct the represented group on same H x Ga and
both q group diagrams. TOP quotient/N/kernel/FF/character remain explicit inputs. -/
theorem identityCentralKernelCharacter_groupExtension :
    let f := (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
      AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm)
    ∃ hH : IsCommMonObj (AffineEtaleReduction.affine (A := κ) R),
      letI : IsCommMonObj (AffineEtaleReduction.affine (A := κ) R) := hH
      ∃ t : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
        η[L.identityCentralElementaryObject D m hm] ≫ t = η[AdditiveGroupScheme.object κ] ∧ n ≫ t = φ ∧
        ∃ c : AffineEtaleReduction.affine (A := κ) R ⊗ AffineEtaleReduction.affine (A := κ) R ⟶
            AdditiveGroupScheme.object κ,
          (f ⊗ₘ f) ≫ c = KernelCharacterMultiplicationDefect.map t ∧
          ∃ hc : SchemeAdditiveCocycle.Normalized c,
            letI : GrpObj (AffineEtaleReduction.affine (A := κ) R ⊗ AdditiveGroupScheme.object κ) := SchemeCocycleGroup.groupObject c hc
            letI : MonObj (AffineEtaleReduction.affine (A := κ) R ⊗ AdditiveGroupScheme.object κ) := (SchemeCocycleGroup.groupObject c hc).toMonObj
            IsCommMonObj (AffineEtaleReduction.affine (A := κ) R ⊗ AdditiveGroupScheme.object κ) ∧
              IsMonHom (GaGraphQuotientScheme.map f t) ∧
              IsMonHom (fst (AffineEtaleReduction.affine (A := κ) R) (AdditiveGroupScheme.object κ)) ∧
              IsMonHom (SchemeCocycleGroup.inclusion (H := AffineEtaleReduction.affine (A := κ) R)) ∧
              IsPullback (SchemeCocycleGroup.inclusion (H := AffineEtaleReduction.affine (A := κ) R))
                (toUnit _) (fst (AffineEtaleReduction.affine (A := κ) R) (AdditiveGroupScheme.object κ))
                η[AffineEtaleReduction.affine (A := κ) R] ∧
              (NaiveOrthogonal.globalPullback (fst (AffineEtaleReduction.affine (A := κ) R)
                (AdditiveGroupScheme.object κ))).toRingHom.FaithfullyFlat ∧
              (NaiveOrthogonal.globalPullback (GaGraphQuotientScheme.map f t)).toRingHom.FaithfullyFlat ∧
              IsPullback (GaGraphPushout.graph n φ) (toUnit N) (GaGraphQuotientScheme.map f t)
                η[AffineEtaleReduction.affine (A := κ) R ⊗ AdditiveGroupScheme.object κ] ∧
              ProductQuotientWittFactor.right ≫ GaGraphQuotientScheme.map f t =
                SchemeCocycleGroup.inclusion (H := AffineEtaleReduction.affine (A := κ) R) := by
  let f := (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
    AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm)
  obtain ⟨hH,t,ht,hn,c,hd,hc⟩ :=
    L.identityCentralKernelCharacter_normalizedCocycle D m hm R n hk φ
  letI : IsCommMonObj (AffineEtaleReduction.affine (A := κ) R) := hH
  letI : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
    L.identityCentralElementary_isCommMonObj D m hm
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) R).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  have hq : (NaiveOrthogonal.globalPullback (GaGraphQuotientScheme.map f t)).toRingHom.FaithfullyFlat := by
    obtain ⟨hf,hs⟩ := AffineKernelCharacterQuotient.projection_flat_surjective (k := κ) R
      (L.identityCentralElementaryGamma D m hm)
    letI := hf
    letI := hs
    have hf' : Flat f.left := by
      change Flat ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom.left ≫
        (AffineGaExtensionDescent.projection (k := κ) R _).left)
      infer_instance
    have hs' : Surjective f.left := by
      change Surjective ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom.left ≫
        (AffineGaExtensionDescent.projection (k := κ) R _).left)
      infer_instance
    obtain ⟨hqf,hqs⟩ := GaGraphQuotientScheme.flat_surjective f t hf' hs'
    letI : IsAffine (L.identityCentralElementaryObject D m hm ⊗ AdditiveGroupScheme.object κ).left :=
      GaGraphQuotientScheme.product_affine
    letI : IsAffine (AffineEtaleReduction.affine (A := κ) R ⊗ AdditiveGroupScheme.object κ).left :=
      GaGraphQuotientScheme.product_affine
    exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp ⟨hqf,hqs⟩
  refine ⟨hH,t,ht,hn,c,hd,hc,?_⟩
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) R ⊗ AdditiveGroupScheme.object κ) := SchemeCocycleGroup.groupObject c hc
  letI : MonObj (AffineEtaleReduction.affine (A := κ) R ⊗ AdditiveGroupScheme.object κ) := (SchemeCocycleGroup.groupObject c hc).toMonObj
  exact ⟨SchemeCocycleGroup.isCommMonObj c hc,
    KernelCharacterCocycleGroup.map_isMonHom f t c hc hd ht,
    SchemeCocycleGroup.projection_isMonHom c hc,SchemeCocycleGroup.inclusion_isMonHom c hc,
    SchemeCocycleGroup.inclusion_isPullback,SchemeCocycleGroup.projection_gamma_faithfullyFlat,hq,
    KernelCharacterCocycleGroup.graph_isPullback f t c hc n hk φ hn,
    GaGraphQuotientScheme.right_triangle f t ht⟩
end LocalDensityMass.BasedLattice
