import LocalDensityMass.Foundations.AffineGeometry.Morphisms.UnitFibreScheme
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.RingHom.Flat

/-! Gamma rings and maps identify the whole Over unit pullback
and its unit stalk. No reducedness, flatness or dimension premise is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GroupGammaUnitFibre
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
variable (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]

/-- The unit as a point over the scalar algebra. -/
def unitPoint : AffineEtaleReduction.affine (A := k) k ⟶ G :=
  Over.homMk η[G].left (by
    change η[G].left ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap k k))
    rw [η[G].w]
    exact (Spec.map_id _).symm)

/-- Unit counit in the same global algebra. -/
def counit : NaiveOrthogonal.globalRing G →ₐ[k] k :=
  AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
    (unitPoint G ≫ (ComponentAffine.globalIso G).hom)

/-- The complete Spec counit is the unit followed by its affine iso. -/
theorem counit_spec : Spec.map (CommRingCat.ofHom (counit G).toRingHom) =
    η[G].left ≫ G.left.isoSpec.hom := by
  exact congrArg (fun g => g.left) (AffineEtaleReduction.affineMap_coordinates
    (NaiveOrthogonal.globalRing G) (unitPoint G ≫ (ComponentAffine.globalIso G).hom))

variable {G} {H : Over (NaiveOrthogonal.Base (A := k))}
  [GrpObj H] [IsAffine H.left] (f : G ⟶ H) [IsMonHom f]

/-- Gamma maps retain the entire scheme square. -/
theorem coordinate_square : G.left.isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (NaiveOrthogonal.globalPullback f).toRingHom) =
      f.left ≫ H.left.isoSpec.hom := Scheme.isoSpec_hom_naturality f.left

/-- Composition of a unit square and an affine coordinate square. -/
theorem unitCoordinateSquare {S X Y X' Y' : Scheme.{u}}
    (a : S ⟶ X) (b : S ⟶ Y) (g : X ⟶ Y) (x : X ⟶ X') (y : Y ⟶ Y') (φ : X' ⟶ Y')
    (hu : a ≫ g = b) (hc : x ≫ φ = g ≫ y) : (a ≫ x) ≫ φ = b ≫ y := by
  rw [Category.assoc, hc, ← Category.assoc, hu]

/-- The units give the whole Gamma counit equation. -/
theorem counit_natural : (counit G).comp (NaiveOrthogonal.globalPullback f) = counit H := by
  let φ : CommRingCat.of (NaiveOrthogonal.globalRing H) ⟶
      CommRingCat.of (NaiveOrthogonal.globalRing G) :=
    CommRingCat.ofHom (NaiveOrthogonal.globalPullback f).toRingHom
  let cG : CommRingCat.of (NaiveOrthogonal.globalRing G) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (counit G).toRingHom
  let cH : CommRingCat.of (NaiveOrthogonal.globalRing H) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (counit H).toRingHom
  have hu : η[G].left ≫ f.left = η[H].left :=
    congrArg (fun g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ H => g.left)
      (IsMonHom.one_hom f)
  have hG : Spec.map cG = η[G].left ≫ G.left.isoSpec.hom := counit_spec G
  have hH : Spec.map cH = η[H].left ≫ H.left.isoSpec.hom := counit_spec H
  have hφ : G.left.isoSpec.hom ≫ Spec.map φ = f.left ≫ H.left.isoSpec.hom := coordinate_square f
  have h : Spec.map (φ ≫ cG) = Spec.map cH := calc
    Spec.map (φ ≫ cG) = Spec.map cG ≫ Spec.map φ := Spec.map_comp φ cG
    _ = (η[G].left ≫ G.left.isoSpec.hom) ≫ Spec.map φ :=
      congrArg (fun g : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (NaiveOrthogonal.globalRing G)) =>
        g ≫ Spec.map φ) hG
    _ = η[H].left ≫ H.left.isoSpec.hom :=
      unitCoordinateSquare η[G].left η[H].left f.left G.left.isoSpec.hom H.left.isoSpec.hom
        (Spec.map φ) hu hφ
    _ = Spec.map cH := hH.symm
  have hh : φ ≫ cG = cH := Spec.map_injective h
  apply AlgHom.ext
  intro c
  exact congrArg (fun g : CommRingCat.of (NaiveOrthogonal.globalRing H) ⟶ CommRingCat.of k => g c) hh

/-- Exactly the literal expression defining GroupSchemeKernel.object f. -/
abbrev kernel := pullback f η[H]

/-- Unit square after both Gamma-Spec isos. -/
theorem kernel_gamma_isPullback :
    IsPullback ((pullback.fst f η[H]).left ≫ G.left.isoSpec.hom)
      (pullback.snd f η[H]).left
      (Spec.map (CommRingCat.ofHom (NaiveOrthogonal.globalPullback f).toRingHom))
      (Spec.map (CommRingCat.ofHom (counit H).toRingHom)) := by
  have h : IsPullback (pullback.fst f η[H]).left (pullback.snd f η[H]).left f.left η[H].left :=
    (IsPullback.of_hasPullback f η[H]).map (Over.forget _)
  exact h.of_iso (Iso.refl _) G.left.isoSpec (Iso.refl _) H.left.isoSpec
    (by simp only [Iso.refl_hom, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    (coordinate_square f).symm
    (by simp only [Iso.refl_hom, Category.id_comp]; exact (counit_spec H).symm)

abbrev coordinateIdeal := UnitFibreScheme.Ideal (counit H) (NaiveOrthogonal.globalPullback f)
abbrev coordinateRing := UnitFibreScheme.Ring (counit H) (NaiveOrthogonal.globalPullback f)

/-- The whole quotient is the Over kernel, not its reduction. -/
def kernelIso : Spec (CommRingCat.of (coordinateRing f)) ≅ (kernel f).left :=
  UnitFibreScheme.comparisonIso (counit H) (NaiveOrthogonal.globalPullback f)
    ((pullback.fst f η[H]).left ≫ G.left.isoSpec.hom) (pullback.snd f η[H]).left
    (kernel_gamma_isPullback f)

/-- Forward inclusion retains the source scheme and affine inverse. -/
@[reassoc] theorem kernelIso_hom_inclusion : (kernelIso f).hom ≫ (pullback.fst f η[H]).left =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (coordinateIdeal f))) ≫ G.left.isoSpec.inv := by
  have h := UnitFibreScheme.comparisonIso_hom_fst (counit H) (NaiveOrthogonal.globalPullback f)
    ((pullback.fst f η[H]).left ≫ G.left.isoSpec.hom) (pullback.snd f η[H]).left
    (kernel_gamma_isPullback f)
  have hh := congrArg (fun g => g ≫ G.left.isoSpec.inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hh
  change (kernelIso f).hom ≫ (pullback.fst f η[H]).left =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (coordinateIdeal f))) ≫ G.left.isoSpec.inv at hh
  exact hh

/-- The second projection is the base-projection. -/
@[reassoc] theorem kernelIso_hom_base : (kernelIso f).hom ≫ (pullback.snd f η[H]).left =
    Spec.map (CommRingCat.ofHom (algebraMap k (coordinateRing f))) :=
  UnitFibreScheme.comparisonIso_hom_snd (counit H) (NaiveOrthogonal.globalPullback f)
    ((pullback.fst f η[H]).left ≫ G.left.isoSpec.hom) (pullback.snd f η[H]).left
    (kernel_gamma_isPullback f)

/-- The inverse retains the entire inclusion as well. -/
@[reassoc] theorem kernelIso_inv_inclusion : (kernelIso f).inv ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (coordinateIdeal f))) ≫ G.left.isoSpec.inv =
      (pullback.fst f η[H]).left := by
  rw [← kernelIso_hom_inclusion, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The inverse retains the entire base-projection. -/
@[reassoc] theorem kernelIso_inv_base : (kernelIso f).inv ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (coordinateRing f))) =
      (pullback.snd f η[H]).left := by
  rw [← kernelIso_hom_base, Iso.inv_hom_id_assoc]

/-- The canonical kernel unit is constructed from group units. -/
def kernelUnit : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ kernel f :=
  pullback.lift η[G] (𝟙 _) (by simpa only [Category.id_comp] using IsMonHom.one_hom f)

omit [IsAffine G.left] [IsAffine H.left] in
@[reassoc] theorem kernelUnit_inclusion : kernelUnit f ≫ pullback.fst f η[H] = η[G] :=
  pullback.lift_fst _ _ _

omit [IsAffine G.left] [IsAffine H.left] in
@[reassoc] theorem kernelUnit_base : kernelUnit f ≫ pullback.snd f η[H] = 𝟙 _ :=
  pullback.lift_snd _ _ _

omit [IsAffine G.left] [IsAffine H.left] in
/-- Any retained unit with its two projections is exactly the same canonical unit. -/
theorem kernelUnit_unique (v : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ kernel f)
    (hi : v ≫ pullback.fst f η[H] = η[G]) (hb : v ≫ pullback.snd f η[H] = 𝟙 _) :
    v = kernelUnit f := by
  apply pullback.hom_ext
  · exact hi.trans (kernelUnit_inclusion f).symm
  · exact hb.trans (kernelUnit_base f).symm

/-- The unit retains its entire Gamma counit on the first projection. -/
theorem kernelUnit_gamma : (kernelUnit f).left ≫
    ((pullback.fst f η[H]).left ≫ G.left.isoSpec.hom) =
      Spec.map (CommRingCat.ofHom (counit G).toRingHom) := by
  rw [← Category.assoc]
  have h := congrArg (fun g => g.left) (kernelUnit_inclusion f)
  change (kernelUnit f).left ≫ (pullback.fst f η[H]).left = η[G].left at h
  rw [h]
  exact (counit_spec G).symm

/-- The second unit projection is the whole scalar identity. -/
theorem kernelUnit_scalar : (kernelUnit f).left ≫ (pullback.snd f η[H]).left = 𝟙 _ :=
  congrArg (fun g => g.left) (kernelUnit_base f)

/-- The same local comparison, with exact Gamma counits/actions. -/
abbrev localComparison := RationalIdentity.comparison (counit H) (counit G)
  (NaiveOrthogonal.globalPullback f) (counit_natural f)

/-- The scheme flatness supplies its same global coordinate map. -/
theorem globalPullback_flat (hflat : Flat f.left) :
    (NaiveOrthogonal.globalPullback f).toRingHom.Flat := by
  letI := hflat
  exact f.left.flat_appTop

/-- The counit-localized Gamma map is a local ring homomorphism. -/
theorem localComparison_isLocalHom : IsLocalHom (localComparison f).toRingHom :=
  Localization.isLocalHom_localRingHom (RationalIdentity.pointIdeal (counit H))
    (RationalIdentity.pointIdeal (counit G)) (NaiveOrthogonal.globalPullback f).toRingHom
    (RationalIdentity.pointIdeal_comap (counit H) (counit G)
      (NaiveOrthogonal.globalPullback f) (counit_natural f))

/-- Scheme flatness localizes at the exact unit counit ideals. -/
theorem localComparison_flat (hflat : Flat f.left) : (localComparison f).toRingHom.Flat :=
  (globalPullback_flat f hflat).localRingHom (RationalIdentity.pointIdeal (counit G))
    (RationalIdentity.pointIdeal (counit H))
    (RationalIdentity.pointIdeal_comap (counit H) (counit G)
      (NaiveOrthogonal.globalPullback f) (counit_natural f))

/-- Whole extended TARGET ideal quotient equals the kernel-unit stalk.
Affineness and the group morphism supply all geometric diagram inputs. -/
def kernelUnitStalkEquiv :
    (RationalIdentity.PointRing (counit G) ⧸
      (IsLocalRing.maximalIdeal (RationalIdentity.PointRing (counit H))).map
        (localComparison f).toRingHom) ≃+*
      (kernel f).left.presheaf.stalk ((kernelUnit f).left (UnitFibreScheme.fieldPoint (k := k))) :=
  UnitFibreScheme.retainedUnitStalkEquiv (counit H) (NaiveOrthogonal.globalPullback f)
    (counit G) (counit_natural f)
    ((pullback.fst f η[H]).left ≫ G.left.isoSpec.hom) (pullback.snd f η[H]).left
    (kernel_gamma_isPullback f) (kernelUnit f).left (kernelUnit_gamma f) (kernelUnit_scalar f)

end LocalDensityMass.GroupGammaUnitFibre
