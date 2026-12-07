import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ProjectiveChartOpenOrbit

/-! Exact source-open restriction maps,retaining localizations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]

/-- The inverse source-open iso retains same inclusion. -/
theorem principalOpenIso_inv_fac (a : NaiveOrthogonal.globalRing E) :
    (principalOpenIso E a).inv ≫ (E.left.basicOpen a).ι =
      (localizationInclusion (k := k) a).left ≫ E.left.isoSpec.inv := by
  rw [← principalOpenIso_fac E a]
  simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp]

/-- Honest unit in the receiving localization specifies source-open containment. -/
theorem open_le_of_unit (a c : NaiveOrthogonal.globalRing E)
    (ha : IsUnit (algebraMap _ (Localization.Away c) a)) : E.left.basicOpen c ≤ E.left.basicOpen a := by
  rw [← Scheme.map_PrimeSpectrum_basicOpen_of_affine E.left c,
    ← Scheme.map_PrimeSpectrum_basicOpen_of_affine E.left a]
  exact E.left.isoSpec.hom.preimage_mono
    ((PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := Localization.Away c)).mpr ha)

/-- Canonical restriction of localizations. -/
def localizationMap (a c : NaiveOrthogonal.globalRing E)
    (ha : IsUnit (algebraMap _ (Localization.Away c) a)) :
    Localization.Away a →ₐ[k] Localization.Away c :=
  IsLocalization.Away.liftAlgHom a
    (f := IsScalarTower.toAlgHom k (NaiveOrthogonal.globalRing E) (Localization.Away c)) ha

theorem localizationMap_coefficient (a c x : NaiveOrthogonal.globalRing E)
    (ha : IsUnit (algebraMap _ (Localization.Away c) a)) :
    localizationMap E a c ha (algebraMap _ (Localization.Away a) x) =
      algebraMap _ (Localization.Away c) x := IsLocalization.Away.lift_eq a ha x

/-- Whole localization restriction/inclusion triangle. -/
theorem localizationMap_inclusion (a c : NaiveOrthogonal.globalRing E)
    (ha : IsUnit (algebraMap _ (Localization.Away c) a)) :
    affineMap (localizationMap E a c ha) ≫ localizationInclusion (k := k) a =
      localizationInclusion (k := k) c := by
  unfold localizationInclusion
  rw [← affineMap_comp]
  apply congrArg affineMap
  ext x
  exact localizationMap_coefficient E a c x ha

/-- Same localization map is the homOfLE source restriction. -/
theorem principalOpenIso_restriction (a c : NaiveOrthogonal.globalRing E)
    (ha : IsUnit (algebraMap _ (Localization.Away c) a)) :
    (principalOpenIso E c).hom ≫ (affineMap (localizationMap E a c ha)).left ≫
      (principalOpenIso E a).inv = E.left.homOfLE (open_le_of_unit E a c ha) := by
  let U : E.left.Opens := E.left.basicOpen a
  haveI : IsOpenImmersion U.ι := inferInstance
  haveI : Mono U.ι := inferInstance
  apply (cancel_mono U.ι).mp
  calc
    _ = (principalOpenIso E c).hom ≫ (affineMap (localizationMap E a c ha)).left ≫
        (localizationInclusion (k := k) a).left ≫ E.left.isoSpec.inv := by
      simp only [Category.assoc]
      exact congrArg (fun f => (principalOpenIso E c).hom ≫
        (affineMap (localizationMap E a c ha)).left ≫ f) (principalOpenIso_inv_fac E a)
    _ = (principalOpenIso E c).hom ≫ (localizationInclusion (k := k) c).left ≫
        E.left.isoSpec.inv := by
      have h : (affineMap (localizationMap E a c ha)).left ≫
          (localizationInclusion (k := k) a).left = (localizationInclusion (k := k) c).left :=
        congrArg (fun f : affine (A := k) (Localization.Away c) ⟶
          affine (A := k) (NaiveOrthogonal.globalRing E) => f.left)
          (localizationMap_inclusion E a c ha)
      simpa only [Category.assoc] using congrArg
        (fun f : (affine (A := k) (Localization.Away c)).left ⟶
          (affine (A := k) (NaiveOrthogonal.globalRing E)).left =>
          (principalOpenIso E c).hom ≫ f ≫ E.left.isoSpec.inv) h
    _ = (E.left.basicOpen c).ι := principalOpenIso_fac E c
    _ = _ := (Scheme.homOfLE_ι E.left (open_le_of_unit E a c ha)).symm

/-- Exact preimage of coefficient open through same source localization iso. -/
theorem principalOpenIso_preimage (a x : NaiveOrthogonal.globalRing E) :
    (principalOpenIso E a).hom ⁻¹ᵁ
      (PrimeSpectrum.basicOpen (algebraMap _ (Localization.Away a) x)) =
    (E.left.basicOpen a).ι ⁻¹ᵁ E.left.basicOpen x := by
  have hx : E.left.isoSpec.inv ⁻¹ᵁ E.left.basicOpen x = PrimeSpectrum.basicOpen x := by
    calc
      _ = E.left.isoSpec.inv ⁻¹ᵁ (E.left.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen x) :=
        congrArg (fun U : E.left.Opens => E.left.isoSpec.inv ⁻¹ᵁ U)
          (Scheme.map_PrimeSpectrum_basicOpen_of_affine E.left x).symm
      _ = (E.left.isoSpec.inv ≫ E.left.isoSpec.hom) ⁻¹ᵁ PrimeSpectrum.basicOpen x :=
        (Scheme.Hom.comp_preimage E.left.isoSpec.inv E.left.isoSpec.hom _).symm
      _ = _ := by rw [Iso.inv_hom_id];rfl
  have hf := congrArg (fun f => f ⁻¹ᵁ E.left.basicOpen x) (principalOpenIso_fac E a)
  simp only [Scheme.Hom.comp_preimage,hx] at hf
  exact hf

end LocalDensityMass.RepresentationProjectiveCharts
