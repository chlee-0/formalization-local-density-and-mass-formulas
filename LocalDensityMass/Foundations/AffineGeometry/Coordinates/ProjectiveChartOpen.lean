import LocalDensityMass.Foundations.Unipotence.ProjectiveChartCocycleOrbit

/-! Principal-open subschemes of the same quotient affine charts.
This identifies existing localizations and their inclusions, not Proj. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- Inclusion from the same principal localization. -/
def localizationInclusion {R : Type u} [CommRing R] [Algebra k R] (a : R) :
    affine (A := k) (Localization.Away a) ⟶ affine (A := k) R :=
  affineMap (IsScalarTower.toAlgHom k R (Localization.Away a))

/-- The localization inclusion is an open immersion, without geometry premises. -/
theorem localizationInclusion_isOpenImmersion {R : Type u} [CommRing R] [Algebra k R] (a : R) :
    IsOpenImmersion (localizationInclusion (k := k) a).left := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))))
  infer_instance

/-- Principal-open subscheme identification with the existing localization. -/
def localizationOpenIso {R : Type u} [CommRing R] [Algebra k R] (a : R) :
    Scheme.Opens.toScheme (X := Spec (CommRingCat.of R)) (PrimeSpectrum.basicOpen a) ≅
      (affine (A := k) (Localization.Away a)).left := basicOpenIsoSpecAway (R := CommRingCat.of R) a

/-- The identification retains the exact inclusion into Spec R. -/
theorem localizationOpenIso_fac {R : Type u} [CommRing R] [Algebra k R] (a : R) :
    (localizationOpenIso (k := k) a).hom ≫ (localizationInclusion (k := k) a).left =
      Scheme.Opens.ι (X := Spec (CommRingCat.of R)) (PrimeSpectrum.basicOpen a) :=
  basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R) a

theorem localizationOpenIso_inv_fac {R : Type u} [CommRing R] [Algebra k R] (a : R) :
    (localizationOpenIso (k := k) a).inv ≫
      Scheme.Opens.ι (X := Spec (CommRingCat.of R)) (PrimeSpectrum.basicOpen a) =
      (localizationInclusion (k := k) a).left := by
  rw [← localizationOpenIso_fac (k := k) a, Iso.inv_hom_id_assoc]

/-- The localization image is precisely D(a),including empty/zero cases. -/
theorem localizationInclusion_range {R : Type u} [CommRing R] [Algebra k R] (a : R) :
    Set.range (localizationInclusion (k := k) a).left =
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away a) a

variable {n : ℕ}

/-- Same pair localization is the coordinate principal open of same chart. -/
def overlapOpenIso (i j : Fin n) := localizationOpenIso (k := k) (coordinate (k := k) i j)

/-- Same triple localization is the product principal open of same chart. -/
def tripleOpenIso (t : Fin 3 → Fin n) (p : Fin 3) :=
  localizationOpenIso (k := k) (tripleDenominator (k := k) t p)

/-- Triple neighborhood lies in every appropriate prior pair neighborhood. -/
theorem tripleOpen_le_pair (t : Fin 3 → Fin n) (p q : Fin 3) :
    PrimeSpectrum.basicOpen (tripleDenominator (k := k) t p) ≤
      PrimeSpectrum.basicOpen (coordinate (k := k) (t p) (t q)) :=
  (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit
    (S := tripleRing (k := k) t p)).mpr (tripleCoordinate_unit t p q)

/-- The old whole restriction map retains the quotient-chart inclusion. -/
theorem tripleRestriction_inclusion (t : Fin 3 → Fin n) (p q : Fin 3) :
    affineMap (tripleRestrictOverlap (k := k) t p q) ≫
      localizationInclusion (k := k) (coordinate (k := k) (t p) (t q)) =
    localizationInclusion (k := k) (tripleDenominator (k := k) t p) := by
  unfold localizationInclusion
  rw [← affineMap_comp]
  apply congrArg affineMap
  apply chartHom_ext (k := k) (t p)
  intro l
  exact tripleRestrictOverlap_coordinate t p q l

/-- Exact open-inclusion square for the same old triple restriction. -/
theorem tripleOpen_restriction (t : Fin 3 → Fin n) (p q : Fin 3) :
    (tripleOpenIso (k := k) t p).inv ≫
      (Spec (CommRingCat.of (chartRing (k := k) (t p)))).homOfLE (tripleOpen_le_pair t p q) =
    (affineMap (tripleRestrictOverlap (k := k) t p q)).left ≫ (overlapOpenIso (t p) (t q)).inv := by
  let U : (Spec (CommRingCat.of (chartRing (k := k) (t p)))).Opens :=
    PrimeSpectrum.basicOpen (coordinate (k := k) (t p) (t q))
  haveI : IsOpenImmersion U.ι := inferInstance
  haveI : Mono U.ι := inferInstance
  apply (cancel_mono U.ι).mp
  calc
    _ = (tripleOpenIso (k := k) t p).inv ≫
        Scheme.Opens.ι (X := Spec (CommRingCat.of (chartRing (k := k) (t p))))
          (PrimeSpectrum.basicOpen (tripleDenominator (k := k) t p)) := by
      rw [Category.assoc]
      exact congrArg (fun f => (tripleOpenIso (k := k) t p).inv ≫ f)
        (Scheme.homOfLE_ι (Spec (CommRingCat.of (chartRing (k := k) (t p)))) (tripleOpen_le_pair t p q))
    _ = (localizationInclusion (k := k) (tripleDenominator (k := k) t p)).left :=
      localizationOpenIso_inv_fac (k := k) _
    _ = (affineMap (tripleRestrictOverlap (k := k) t p q)).left ≫
        (localizationInclusion (k := k) (coordinate (k := k) (t p) (t q))).left :=
      (congrArg (fun f => f.left) (tripleRestriction_inclusion (k := k) t p q)).symm
    _ = _ := by
      rw [Category.assoc]
      exact congrArg (fun f => (affineMap (tripleRestrictOverlap (k := k) t p q)).left ≫ f)
        (localizationOpenIso_inv_fac (k := k) (coordinate (k := k) (t p) (t q))).symm

end LocalDensityMass.RepresentationProjectiveCharts
