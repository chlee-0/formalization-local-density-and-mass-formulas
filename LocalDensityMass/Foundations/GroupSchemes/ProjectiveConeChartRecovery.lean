import LocalDensityMass.Foundations.LatticeTheory.ProjectiveConeNormalization
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveDomainRestriction
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic

/-! Whole old source-chart recovery, using same localization
iso and both Gamma-Spec maps over the base. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- The affine Gamma-Spec map has the identity whole coordinate hom. -/
theorem globalIso_coordinate_identity (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] :
    NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing E) E
      (ComponentAffine.globalIso E).hom = AlgHom.id k (NaiveOrthogonal.globalRing E) := by
  apply AlgHom.ext
  intro x
  change (NaiveOrthogonal.globalHomEquiv E.left (NaiveOrthogonal.globalRing E) E.left.isoSpec.hom) x = x
  rw [NaiveOrthogonal.globalHomEquiv_eq]
  change ((Scheme.ΓSpecIso (NaiveOrthogonal.globalRing E)).inv ≫ E.left.toSpecΓ.appTop) x = x
  rw [Scheme.toSpecΓ_appTop,Iso.inv_hom_id]
  rfl

/-- Every scheme map retains its exact global pullback through Gamma-Spec. -/
theorem globalIso_coordinates (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left]
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ E) :
    NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing E) X
      (q ≫ (ComponentAffine.globalIso E).hom) = NaiveOrthogonal.globalPullback q := by
  rw [NaiveOrthogonal.affineOverHomEquiv_comp,globalIso_coordinate_identity,AlgHom.comp_id]

variable {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
  (b : Basis (Fin n) k V) (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b) (v : Fin n → k) [IsAffine E.left]

/-- The same old source-open localization iso is over the base. -/
def orbitSourceIso (i : Fin n) :
    orbitCoordinateSource b E r v i ≅ affine (A := k) (coordinateLocalization E b r v i) :=
  Over.isoMk (orbitSourceOpenIso E b r v i) (by
    have h := congrArg (fun f => f ≫ E.hom) (orbitSourceOpenIso_fac E b r v i)
    have hw := Over.w ((localizationInclusion (k := k)
      (RepresentationOrbit.coefficients E b r v i)) ≫ (ComponentAffine.globalIso E).inv)
    change (localizationInclusion (k := k) (RepresentationOrbit.coefficients E b r v i)).left ≫
      E.left.isoSpec.inv ≫ E.hom = _ at hw
    change (orbitSourceOpenIso E b r v i).hom ≫
      (affine (A := k) (Localization.Away (RepresentationOrbit.coefficients E b r v i))).hom =
        (orbitSourceOpen E b r v i).ι ≫ E.hom
    simpa only [Category.assoc,hw] using h)

/-- The full inclusion agrees with the localization map. -/
theorem orbitSourceIso_triangle (i : Fin n) :
    (orbitSourceIso b E r v i).hom ≫
      localizationInclusion (k := k) (RepresentationOrbit.coefficients E b r v i) ≫
        (ComponentAffine.globalIso E).inv = orbitCoordinateInclusion b E r v i := by
  apply Over.OverMorphism.ext
  exact orbitSourceOpenIso_fac E b r v i

/-- Both inverse maps retain the exact inclusion. -/
theorem orbitSourceIso_inverse_triangle (i : Fin n) :
    (orbitSourceIso b E r v i).inv ≫ orbitCoordinateInclusion b E r v i =
      localizationInclusion (k := k) (RepresentationOrbit.coefficients E b r v i) ≫
        (ComponentAffine.globalIso E).inv := by
  rw [← orbitSourceIso_triangle,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

/-- Every whole global section retains its localized value. -/
theorem orbitSourceIso_global_coordinate (i : Fin n) (x : NaiveOrthogonal.globalRing E) :
    NaiveOrthogonal.globalPullback
      ((orbitSourceIso b E r v i).inv ≫ orbitCoordinateInclusion b E r v i) x =
    NaiveOrthogonal.affineOverHomEquiv (coordinateLocalization E b r v i)
      (affine (A := k) (coordinateLocalization E b r v i)) (𝟙 _)
        (algebraMap _ (coordinateLocalization E b r v i) x) := by
  rw [← globalIso_coordinates E]
  rw [orbitSourceIso_inverse_triangle,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  change NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing E) _
    (affineMap (IsScalarTower.toAlgHom k (NaiveOrthogonal.globalRing E)
      (coordinateLocalization E b r v i))) x = _
  have he := ComponentAffine.coordinates_spec_comp (NaiveOrthogonal.globalRing E)
    (coordinateLocalization E b r v i) (affine (A := k) (coordinateLocalization E b r v i))
    (𝟙 _) (IsScalarTower.toAlgHom k (NaiveOrthogonal.globalRing E) (coordinateLocalization E b r v i))
  rw [Category.id_comp] at he
  rw [he]
  rfl

/-- Entire orbit coordinates through the exact localization iso. -/
theorem orbitSourceIso_orbit_coordinates (i : Fin n) :
    coneCoordinates b
      (((orbitSourceIso b E r v i).inv ≫ orbitCoordinateInclusion b E r v i) ≫
        coneOrbit b E r v) =
    NaiveOrthogonal.affineOverHomEquiv (coordinateLocalization E b r v i)
      (affine (A := k) (coordinateLocalization E b r v i)) (𝟙 _) ∘
        (fun j => algebraMap _ (coordinateLocalization E b r v i)
          (RepresentationOrbit.coefficients E b r v j)) := by
  rw [coneCoordinates_precompose]
  have he := coneOrbit_coordinates b E r v E (𝟙 E)
  rw [Category.id_comp] at he
  change coneCoordinates b (coneOrbit b E r v) = RepresentationOrbit.coefficients E b r v at he
  rw [he]
  funext j
  exact orbitSourceIso_global_coordinate b E r v i _

/-- Whole previous chart is recovered after the inverse same iso. -/
theorem orbitNormalization_recover (i : Fin n) :
    (orbitSourceIso b E r v i).inv ≫
      (orbitCoordinateRestriction b E r v i ≫ coneNormalize b i ≫ snd _ _) =
        orbitChartMorphism E b r v i := by
  have htri : (orbitSourceIso b E r v i).inv ≫
      (orbitCoordinateRestriction b E r v i ≫ coneCoordinateInclusion b i) =
      ((orbitSourceIso b E r v i).inv ≫ orbitCoordinateInclusion b E r v i) ≫
        coneOrbit b E r v := by
    rw [orbitCoordinateRestriction_triangle,Category.assoc]
  rw [coneNormalize_chart,normalizeCone_precompose]
  apply normalizedHom_ext i
  rw [normalizeCone_coordinates]
  have hcoord := congrArg (coneCoordinates b) htri
  have he := orbitSourceIso_orbit_coordinates b E r v i
  have hv := hcoord.trans he
  let T := coordinateLocalization E b r v i
  let φ := NaiveOrthogonal.affineOverHomEquiv T (affine (A := k) T) (𝟙 _)
  let w : Fin n → T := fun j => algebraMap _ T (RepresentationOrbit.coefficients E b r v j)
  have hw : IsUnit (w i) := IsLocalization.Away.algebraMap_isUnit _
  have hn : normalizedCoordinates i (orbitChartMorphism E b r v i) =
      φ ∘ ratios w i hw := by
    funext j
    change NaiveOrthogonal.affineOverHomEquiv _ _ ((𝟙 _) ≫
      affineMap (orbitChartEvaluation E b r v i)) (coordinate i j) = _
    rw [ComponentAffine.coordinates_spec_comp]
    change φ (evaluate w i hw (coordinate i j)) = _
    rw [evaluate_coordinate]
    rfl
  rw [hn]
  have hf := ratios_map φ.toRingHom w i hw
  have ht : ∀ (u z : Fin n → NaiveOrthogonal.globalRing (affine (A := k) T))
      (hu : IsUnit (u i)) (hz : IsUnit (z i)),u=z → ratios u i hu = ratios z i hz := by
    intro u z hu hz h
    cases h
    rfl
  exact (ht _ _ _ _ hv).trans hf

/-- The normalized source-open map is EXACTLY the same old whole scheme map. -/
theorem orbitNormalization_eq_old (i : Fin n) :
    (orbitCoordinateRestriction b E r v i ≫ coneNormalize b i ≫ snd _ _).left =
      orbitSourceOpenChart E b r v i := by
  have h := congrArg (fun f : affine (A := k) (coordinateLocalization E b r v i) ⟶
      affine (A := k) (chartRing (k := k) i) => f.left) (orbitNormalization_recover b E r v i)
  change (orbitSourceOpenIso E b r v i).inv ≫ _ = _ at h
  apply (cancel_epi (orbitSourceOpenIso E b r v i).inv).mp
  rw [h,orbitSourceOpenChart,Iso.inv_hom_id_assoc]

section LocalScalarQuotient
local instance coordinateScalarGroup : GrpObj (Unitriangular.glObject k 1) :=
  NaiveOrthogonal.groupObject 0

/-- The EXISTING regular scalar action restricts to same D(X_i). -/
def coordinateScalarAction (i : Fin n) : Unitriangular.glObject k 1 ⊗ coneCoordinateChart b i ⟶
    coneCoordinateChart b i :=
  coneCoordinateLift b
    (lift (fst _ _) (snd _ _ ≫ coneCoordinateInclusion b i) ≫ regularScalarConeAction b) i (by
      rw [regularScalarConeAction_on_tests,coneRescale_coordinates]
      exact (scalarUnitEquiv _ (fst _ _)).isUnit.mul (coneCoordinateTest_isUnit b i (snd _ _)))

/-- Exact same whole cone-action triangle on every scheme. -/
theorem coordinateScalarAction_on_tests (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (s : X ⟶ Unitriangular.glObject k 1)
    (q : X ⟶ coneCoordinateChart b i) :
    (lift s q ≫ coordinateScalarAction b i) ≫ coneCoordinateInclusion b i =
      coneRescale b (scalarUnitEquiv X s).val (q ≫ coneCoordinateInclusion b i) := by
  rw [Category.assoc,coordinateScalarAction,coneCoordinateLift_fac,← Category.assoc,comp_lift,lift_fst]
  simp only [lift_snd_assoc]
  exact regularScalarConeAction_on_tests b s _

theorem coordinateScalarAction_one (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ coneCoordinateChart b i) :
    lift (1 : X ⟶ Unitriangular.glObject k 1) q ≫ coordinateScalarAction b i = q := by
  apply (cancel_mono (coneCoordinateInclusion b i)).mp
  rw [coordinateScalarAction_on_tests,map_one,Units.val_one,coneRescale_one]

theorem coordinateScalarAction_associative (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (s t : X ⟶ Unitriangular.glObject k 1)
    (q : X ⟶ coneCoordinateChart b i) :
    lift (s*t) q ≫ coordinateScalarAction b i =
      lift s (lift t q ≫ coordinateScalarAction b i) ≫ coordinateScalarAction b i := by
  apply (cancel_mono (coneCoordinateInclusion b i)).mp
  simp only [coordinateScalarAction_on_tests,map_mul,Units.val_mul,coneRescale_mul]

theorem coordinateScalarAction_inverse (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (s : X ⟶ Unitriangular.glObject k 1)
    (q : X ⟶ coneCoordinateChart b i) :
    (lift s (lift s⁻¹ q ≫ coordinateScalarAction b i) ≫ coordinateScalarAction b i = q) ∧
    (lift s⁻¹ (lift s q ≫ coordinateScalarAction b i) ≫ coordinateScalarAction b i = q) := by
  constructor <;> rw [← coordinateScalarAction_associative]
  · rw [mul_inv_cancel,coordinateScalarAction_one]
  · rw [inv_mul_cancel,coordinateScalarAction_one]

/-- Normalization intertwines the scalar action with multiplication on the GL1 factor. -/
theorem coordinateScalarAction_normalize (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (s : X ⟶ Unitriangular.glObject k 1)
    (q : X ⟶ coneCoordinateChart b i) :
    (lift s q ≫ coordinateScalarAction b i) ≫ coneNormalize b i =
      lift (s * (q ≫ coneNormalize b i ≫ fst _ _)) (q ≫ coneNormalize b i ≫ snd _ _) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply (scalarUnitEquiv _).injective
    rw [Category.assoc,coneNormalize_unit,lift_fst,map_mul,coneNormalize_unit]
    apply Units.ext
    rw [coneCoordinateUnit_val,coordinateScalarAction_on_tests,coneRescale_coordinates,
      Units.val_mul,coneCoordinateUnit_val]
    rfl
  · rw [Category.assoc,coneNormalize_chart,lift_snd,coneNormalize_chart]
    have ht : ∀ (u z : X ⟶ symmetricCone (k := k) (V := V))
        (hu : IsUnit (coneCoordinates b u i)) (hz : IsUnit (coneCoordinates b z i)),
        u=z → normalizeCone b u i hu = normalizeCone b z i hz := by
      intro u z hu hz h
      cases h
      rfl
    have hs : IsUnit (coneCoordinates b
        (coneRescale b (scalarUnitEquiv X s).val (q ≫ coneCoordinateInclusion b i)) i) := by
      rw [coneRescale_coordinates]
      exact (scalarUnitEquiv X s).isUnit.mul (coneCoordinateTest_isUnit b i q)
    refine (ht _ _ _ hs (coordinateScalarAction_on_tests b i s q)).trans ?_
    exact normalizeCone_rescale b (q ≫ coneCoordinateInclusion b i) i
      (coneCoordinateTest_isUnit b i q) (scalarUnitEquiv X s)

/-- Projection to the same old chart. No replacement quotient scheme. -/
def coordinateProjection (i : Fin n) : coneCoordinateChart b i ⟶
    affine (A := k) (chartRing (k := k) i) := coneNormalize b i ≫ snd _ _

/-- The coordinate-one section is the unit slice of the same inverse iso. -/
def coordinateSection (i : Fin n) : affine (A := k) (chartRing (k := k) i) ⟶ coneCoordinateChart b i :=
  lift (1 : affine (A := k) (chartRing (k := k) i) ⟶ Unitriangular.glObject k 1) (𝟙 _) ≫
    coneDenormalize b i

theorem coordinateSection_normalize (i : Fin n) :
    coordinateSection b i ≫ coneNormalize b i =
      lift (1 : affine (A := k) (chartRing (k := k) i) ⟶ Unitriangular.glObject k 1) (𝟙 _) := by
  rw [coordinateSection,Category.assoc,coneDenormalize_normalize,Category.comp_id]

theorem coordinateSection_projection (i : Fin n) :
    coordinateSection b i ≫ coordinateProjection b i = 𝟙 _ := by
  rw [coordinateProjection,← Category.assoc,coordinateSection_normalize,lift_snd]

/-- Exact invariant projection equation as universal-product morphisms. -/
theorem coordinateProjection_invariant (i : Fin n) :
    coordinateScalarAction b i ≫ coordinateProjection b i =
      snd (Unitriangular.glObject k 1) (coneCoordinateChart b i) ≫ coordinateProjection b i := by
  have h := congrArg (fun f => f ≫ snd _ _)
    (coordinateScalarAction_normalize b i (fst _ _) (snd _ _))
  simpa only [coordinateProjection,lift_fst_snd,Category.id_comp,Category.assoc,lift_snd] using h

/-- Inverse-coordinate correction is the coordinate-one section of the projection. -/
theorem coordinateScalarAction_normalizing (i : Fin n) :
    lift ((coneNormalize b i ≫ fst _ _)⁻¹) (𝟙 (coneCoordinateChart b i)) ≫
      coordinateScalarAction b i = coordinateProjection b i ≫ coordinateSection b i := by
  haveI : Mono (coneNormalize b i) := by
    change Mono (coneCoordinateNormalizationIso b i).hom
    infer_instance
  apply (cancel_mono (coneNormalize b i)).mp
  rw [coordinateScalarAction_normalize,Category.id_comp,inv_mul_cancel,Category.assoc,
    coordinateSection_normalize,comp_lift,MonObj.comp_one,Category.comp_id]
  rfl

/-- The same local chart projection has the categorical quotient universal property
for maps to every scheme over k. Only the invariance equation is a premise. -/
theorem coordinateProjection_quotient (i : Fin n)
    (Z : Over (NaiveOrthogonal.Base (A := k))) (f : coneCoordinateChart b i ⟶ Z)
    (hf : coordinateScalarAction b i ≫ f =
      snd (Unitriangular.glObject k 1) (coneCoordinateChart b i) ≫ f) :
    ∃! g : affine (A := k) (chartRing (k := k) i) ⟶ Z,coordinateProjection b i ≫ g = f := by
  refine ⟨coordinateSection b i ≫ f,?_,?_⟩
  · have h := congrArg (fun g =>
      lift ((coneNormalize b i ≫ fst _ _)⁻¹) (𝟙 (coneCoordinateChart b i)) ≫ g) hf
    rw [← Category.assoc,coordinateScalarAction_normalizing,← Category.assoc,lift_snd,
      Category.id_comp] at h
    simpa only [Category.assoc] using h
  · intro g hg
    have h := congrArg (fun t => coordinateSection b i ≫ t) hg
    simpa only [← Category.assoc,coordinateSection_projection,Category.id_comp] using h
end LocalScalarQuotient

end LocalDensityMass.RepresentationProjectiveCharts
