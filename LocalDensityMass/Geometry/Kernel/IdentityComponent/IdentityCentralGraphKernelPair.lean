import LocalDensityMass.Geometry.Kernel.Quotients.IdentityCentralKernelCharacterQuotient
import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelCharacterDefectDescent
import LocalDensityMass.Geometry.Kernel.Quotients.GaGraphQuotientKernelPair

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
local instance kernelPairSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance kernelPairSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance kernelPairSourceCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance kernelPairSourceIsoGroup : IsMonHom
    (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom :=
  (L.identityCentralElementaryGamma_group_iso D m hm).1
local instance kernelPairSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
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
/-- Own normalized t gives the whole negative-graph kernel pair and multiplication
 defect invariant on both top fibres of same E. No bottom group. -/
theorem identityCentralKernelCharacter_kernelPair :
    ∃ t : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
      η[L.identityCentralElementaryObject D m hm] ≫ t = η[AdditiveGroupScheme.object κ] ∧ n ≫ t = φ ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
        (p q : X ⟶ L.identityCentralElementaryObject D m hm ⊗ AdditiveGroupScheme.object κ),
        p ≫ GaGraphQuotientScheme.map
          ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
            AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm)) t =
        q ≫ GaGraphQuotientScheme.map
          ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
            AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm)) t ↔
          ∃! a : X ⟶ N, p*(a ≫ GaGraphPushout.graph n φ) = q) ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
        (p q : X ⟶ L.identityCentralElementaryObject D m hm) (a b : X ⟶ N),
        KernelCharacterMultiplicationDefect.point t (p*(a ≫ n)) (q*(b ≫ n)) =
          KernelCharacterMultiplicationDefect.point t p q) := by
  obtain ⟨t,ht,hn,ha⟩ := L.identityCentralKernelCharacter_regularMap D m hm R n hk φ
  letI : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
    L.identityCentralElementary_isCommMonObj D m hm
  exact ⟨t,ht,hn,fun _ p q => GaGraphQuotientKernelPair.equal_image_iff _ t n hk φ ha p q,
    fun _ p q a b => KernelCharacterMultiplicationDefect.point_translate t n φ ha p q a b⟩
include hk in
/-- The same E regular defect descends to the TOP quotient
square,using its top FF. No bottom group law/cocycle certificate is supplied. -/
theorem identityCentralKernelCharacter_descendedDefect :
    ∃ t : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
      η[L.identityCentralElementaryObject D m hm] ≫ t = η[AdditiveGroupScheme.object κ] ∧ n ≫ t = φ ∧
      ∃ c : AffineEtaleReduction.affine (A := κ) R ⊗ AffineEtaleReduction.affine (A := κ) R ⟶
          AdditiveGroupScheme.object κ,
        (((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
            AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm)) ⊗ₘ
          ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
            AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm))) ≫ c =
          KernelCharacterMultiplicationDefect.map t := by
  obtain ⟨t,ht,hn,ha⟩ := L.identityCentralKernelCharacter_regularMap D m hm R n hk φ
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
  obtain ⟨c,hc⟩ := AffineKernelCharacterDefectDescent.exists_defect _ t n hk φ ha hf' hs'
  exact ⟨t,ht,hn,c,hc⟩
end LocalDensityMass.BasedLattice
