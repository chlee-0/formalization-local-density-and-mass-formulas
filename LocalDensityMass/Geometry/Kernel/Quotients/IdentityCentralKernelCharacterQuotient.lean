import LocalDensityMass.Geometry.Kernel.Quotients.AffineKernelCharacterQuotient
import LocalDensityMass.Geometry.Smoothening.IdentityCentralGammaHopf

/-! Own regular kernel-character coordinate and explicit faithful-flat scheme
map for same E. The top quotient/kernel/FF remain inputs.
No bottom group structure or group splitting is asserted. -/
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
local instance kernelCharacterSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance kernelCharacterSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance kernelCharacterSourceCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance kernelCharacterSourceIsoGroup : IsMonHom
    (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom :=
  (L.identityCentralElementaryGamma_group_iso D m hm).1
local instance kernelCharacterSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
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
/-- Gamma iso of same E transports the kernel square;N may be nonreduced. -/
theorem identityCentralKernelCharacter_regularMap :
    ∃ t : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
      η[L.identityCentralElementaryObject D m hm] ≫ t = η[AdditiveGroupScheme.object κ] ∧ n ≫ t = φ ∧
      ∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
        (p : X ⟶ L.identityCentralElementaryObject D m hm) (a : X ⟶ N),
        (p*(a ≫ n)) ≫ t = (p ≫ t)*(a ≫ φ) := by
  let e := ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)
  have hkg : IsPullback (n ≫ e.hom) (toUnit N)
      (AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm))
      η[AffineEtaleReduction.affine (A := κ) R] :=
    hk.of_iso (Iso.refl N) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [e]) (by simp)
  obtain ⟨t,ht,hn,ha⟩ := AffineKernelCharacterCoordinate.exists_regularMap R
    (L.identityCentralElementaryGamma D m hm) (n ≫ e.hom) hkg φ
  refine ⟨e.hom ≫ t,?_,?_,?_⟩
  · rw [← Category.assoc,IsMonHom.one_hom,ht]
  · simpa only [Category.assoc] using hn
  · intro X p a
    have he := ha X (p ≫ e.hom) a
    change ((p*(a ≫ n)) ≫ e.hom) ≫ t = _
    rw [MonObj.mul_comp]
    simpa only [Category.assoc] using he

include hk in
/-- The E x Ga scheme map and its same Gamma faithful flatness are
constructed from top extension data. Bottom multiplication/group diagrams remain OPEN. -/
theorem identityCentralKernelCharacter_schemeMap :
    ∃ t : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
      η[L.identityCentralElementaryObject D m hm] ≫ t = η[AdditiveGroupScheme.object κ] ∧ n ≫ t = φ ∧
      IsPullback (GaGraphPushout.graph n φ) (toUnit N)
        (GaGraphQuotientScheme.map
          ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
            AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm)) t)
        η[AffineEtaleReduction.affine (A := κ) R ⊗ AdditiveGroupScheme.object κ] ∧
      ProductQuotientWittFactor.right ≫ GaGraphQuotientScheme.map
          ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
            AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm)) t =
        ProductQuotientWittFactor.right ∧
      (NaiveOrthogonal.globalPullback (GaGraphQuotientScheme.map
          ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
            AffineGaExtensionDescent.projection (k := κ) R (L.identityCentralElementaryGamma D m hm)) t)).toRingHom.FaithfullyFlat := by
  obtain ⟨t,ht,hn,_⟩ := L.identityCentralKernelCharacter_regularMap D m hm R n hk φ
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
  obtain ⟨hqf,hqs⟩ := GaGraphQuotientScheme.flat_surjective _ t hf' hs'
  refine ⟨t,ht,hn,GaGraphQuotientScheme.graph_isPullback _ t n hk φ hn,
    GaGraphQuotientScheme.right_triangle _ t ht,?_⟩
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) R).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI : IsAffine (L.identityCentralElementaryObject D m hm ⊗ AdditiveGroupScheme.object κ).left :=
    GaGraphQuotientScheme.product_affine
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) R ⊗ AdditiveGroupScheme.object κ).left :=
    GaGraphQuotientScheme.product_affine
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp ⟨hqf,hqs⟩
end LocalDensityMass.BasedLattice
