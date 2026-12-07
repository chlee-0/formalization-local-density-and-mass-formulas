import LocalDensityMass.Foundations.Representations.ProjectiveSaturatedOrbitAction
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveConeChartRecovery

/-! Literal coordinate-one slices of an invariant subobject of the punctured cone.
The ambient action triangle constructs the restriction; no slice or product
decomposition certificate is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u}
  [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
local instance sliceGLGroup : GrpObj (Unitriangular.glObject k 1) :=
  NaiveOrthogonal.groupObject 0

/-- Same coordinate open, now mapped into the punctured cone. -/
def coordinateToPunctured (i : Fin n) : coneCoordinateChart b i ⟶ puncturedCone b :=
  OpenFactor.lift (coneCoordinateInclusion b i) (puncturedConeOpen b) (by
    rintro _ ⟨x,rfl⟩
    exact (le_iSup (fun j => PrimeSpectrum.basicOpen (dualSymmetricCoordinate b j)) i) x.property)

theorem coordinateToPunctured_inclusion (i : Fin n) :
    coordinateToPunctured b i ≫ puncturedConeInclusion b = coneCoordinateInclusion b i :=
  OpenFactor.lift_inclusion _ _ _

instance coordinateToPunctured_mono (i : Fin n) : Mono (coordinateToPunctured b i) := by
  constructor
  intro X f g h
  apply (cancel_mono (coneCoordinateInclusion b i)).mp
  simpa only [Category.assoc,coordinateToPunctured_inclusion] using
    congrArg (fun q => q ≫ puncturedConeInclusion b) h

instance coordinateSection_mono (i : Fin n) : Mono (coordinateSection b i) := by
  constructor
  intro X f g h
  simpa only [Category.assoc,coordinateSection_projection,Category.comp_id] using
    congrArg (fun q => q ≫ coordinateProjection b i) h

variable {O : Over (NaiveOrthogonal.Base (A := k))}
  (d : O ⟶ puncturedCone b) [Mono d]

/-- O×_U Ui, retaining the same punctured target. -/
abbrev orbitCoordinate (i : Fin n) := pullback d (coordinateToPunctured b i)

/-- Literal coordinate-one pullback, with the OLD chart as its second projection. -/
abbrev orbitSlice (i : Fin n) := pullback
  (pullback.snd d (coordinateToPunctured b i)) (coordinateSection b i)

def orbitSliceToChart (i : Fin n) : orbitSlice b d i ⟶
    AffineEtaleReduction.affine (A := k) (chartRing (k := k) i) :=
  pullback.snd _ _

instance orbitSliceToChart_mono (i : Fin n) : Mono (orbitSliceToChart b d i) := by
  dsimp only [orbitSliceToChart]
  infer_instance

def orbitSliceToOrbit (i : Fin n) : orbitSlice b d i ⟶ O :=
  pullback.fst _ _ ≫ pullback.fst _ _

instance orbitSliceToOrbit_mono (i : Fin n) : Mono (orbitSliceToOrbit b d i) := by
  dsimp only [orbitSliceToOrbit]
  infer_instance

theorem orbitSlice_triangle (i : Fin n) :
    orbitSliceToOrbit b d i ≫ d =
      orbitSliceToChart b d i ≫ coordinateSection b i ≫ coordinateToPunctured b i := by
  rw [orbitSliceToOrbit,Category.assoc,pullback.condition,← Category.assoc,
    pullback.condition]
  rfl

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b)
  (a : (Unitriangular.glObject k 1 ⊗ E) ⊗ O ⟶ O)
  (ha : ∀ (X : Over (NaiveOrthogonal.Base (A := k)))
    (g : X ⟶ Unitriangular.glObject k 1 ⊗ E) (q : X ⟶ O),
    (lift g q ≫ a) ≫ (d ≫ puncturedConeInclusion b) =
      lift g (q ≫ d ≫ puncturedConeInclusion b) ≫ saturatedConeAction b E r)

include ha in
theorem orbitScalar_square {X : Over (NaiveOrthogonal.Base (A := k))}
    (s : X ⟶ Unitriangular.glObject k 1) (q : X ⟶ orbitCoordinate b d i) :
    (lift (lift s (1 : X ⟶ E)) (q ≫ pullback.fst _ _) ≫ a) ≫ d =
      (lift s (q ≫ pullback.snd _ _) ≫ coordinateScalarAction b i) ≫
        coordinateToPunctured b i := by
  apply (cancel_mono (puncturedConeInclusion b)).mp
  rw [Category.assoc,ha]
  simp only [Category.assoc,coordinateToPunctured_inclusion]
  rw [saturatedConeAction_on_tests,saturatedPointAction,conePointAction_one]
  conv_rhs => rw [← Category.assoc,coordinateScalarAction_on_tests]
  apply congrArg (coneRescale b (scalarUnitEquiv X s).val)
  have h := congrArg (fun f => q ≫ f ≫ puncturedConeInclusion b)
    (pullback.condition (f := d) (g := coordinateToPunctured b i))
  simpa only [Category.assoc,coordinateToPunctured_inclusion] using h

/-- Whole scalar action on the orbit coordinate pullback. -/
def orbitCoordinateScalar (i : Fin n) :
    Unitriangular.glObject k 1 ⊗ orbitCoordinate b d i ⟶ orbitCoordinate b d i :=
  pullback.lift
    (lift (lift (fst _ _) (1 : Unitriangular.glObject k 1 ⊗ orbitCoordinate b d i ⟶ E))
      (snd _ _ ≫ pullback.fst _ _) ≫ a)
    (lift (fst _ _) (snd _ _ ≫ pullback.snd _ _) ≫ coordinateScalarAction b i)
    (orbitScalar_square b d E r a ha (fst _ _) (snd _ _))

theorem orbitCoordinateScalar_projection (i : Fin n) :
    orbitCoordinateScalar b d E r a ha i ≫ pullback.snd d (coordinateToPunctured b i) =
      lift (fst _ _) (snd _ _ ≫ pullback.snd d (coordinateToPunctured b i)) ≫
        coordinateScalarAction b i := pullback.lift_snd _ _ _

theorem orbitCoordinateScalar_orbit (i : Fin n) :
    orbitCoordinateScalar b d E r a ha i ≫ pullback.fst d (coordinateToPunctured b i) =
      lift (lift (fst _ _) (1 : Unitriangular.glObject k 1 ⊗ orbitCoordinate b d i ⟶ E))
        (snd _ _ ≫ pullback.fst _ _) ≫ a := pullback.lift_fst _ _ _

theorem orbitCoordinateScalar_on_tests (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (s : X ⟶ Unitriangular.glObject k 1) (q : X ⟶ orbitCoordinate b d i) :
    (lift s q ≫ orbitCoordinateScalar b d E r a ha i) ≫ pullback.snd _ _ =
      lift s (q ≫ pullback.snd _ _) ≫ coordinateScalarAction b i := by
  rw [Category.assoc,orbitCoordinateScalar_projection,← Category.assoc,comp_lift]
  simp only [← Category.assoc,lift_fst,lift_snd]

theorem orbitCoordinateScalar_one (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ orbitCoordinate b d i) :
    lift (1 : X ⟶ Unitriangular.glObject k 1) q ≫ orbitCoordinateScalar b d E r a ha i = q := by
  apply (cancel_mono (pullback.snd d (coordinateToPunctured b i))).mp
  rw [orbitCoordinateScalar_on_tests,coordinateScalarAction_one]

theorem orbitCoordinateScalar_mul (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (s t : X ⟶ Unitriangular.glObject k 1) (q : X ⟶ orbitCoordinate b d i) :
    lift (s*t) q ≫ orbitCoordinateScalar b d E r a ha i =
      lift s (lift t q ≫ orbitCoordinateScalar b d E r a ha i) ≫
        orbitCoordinateScalar b d E r a ha i := by
  apply (cancel_mono (pullback.snd d (coordinateToPunctured b i))).mp
  rw [orbitCoordinateScalar_on_tests,orbitCoordinateScalar_on_tests,
    orbitCoordinateScalar_on_tests,coordinateScalarAction_associative]

theorem orbitCoordinateScalar_inverse (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (s : X ⟶ Unitriangular.glObject k 1) (q : X ⟶ orbitCoordinate b d i) :
    lift s (lift s⁻¹ q ≫ orbitCoordinateScalar b d E r a ha i) ≫
      orbitCoordinateScalar b d E r a ha i = q ∧
    lift s⁻¹ (lift s q ≫ orbitCoordinateScalar b d E r a ha i) ≫
      orbitCoordinateScalar b d E r a ha i = q := by
  constructor <;> rw [← orbitCoordinateScalar_mul]
  · rw [mul_inv_cancel,orbitCoordinateScalar_one]
  · rw [inv_mul_cancel,orbitCoordinateScalar_one]

def orbitCoordinateUnit (i : Fin n) : orbitCoordinate b d i ⟶ Unitriangular.glObject k 1 :=
  pullback.snd _ _ ≫ coneNormalize b i ≫ fst _ _

def orbitCoordinateProjection (i : Fin n) : orbitCoordinate b d i ⟶
    AffineEtaleReduction.affine (A := k) (chartRing (k := k) i) :=
  pullback.snd _ _ ≫ coordinateProjection b i

/-- The variable inverse scalar is a morphism into EXISTING GL1. -/
def orbitCoordinateNormalize (i : Fin n) : orbitCoordinate b d i ⟶ orbitSlice b d i :=
  pullback.lift
    (lift ((orbitCoordinateUnit b d i)⁻¹) (𝟙 _) ≫ orbitCoordinateScalar b d E r a ha i)
    (orbitCoordinateProjection b d i) (by
      rw [orbitCoordinateScalar_on_tests,Category.id_comp]
      change lift ((pullback.snd d (coordinateToPunctured b i) ≫ coneNormalize b i ≫ fst _ _)⁻¹)
        (pullback.snd d (coordinateToPunctured b i)) ≫ coordinateScalarAction b i = _
      have h := congrArg (fun f => pullback.snd d (coordinateToPunctured b i) ≫ f)
        (coordinateScalarAction_normalizing b i)
      simpa only [← Category.assoc,comp_lift,GrpObj.comp_inv,Category.comp_id,
        orbitCoordinateProjection] using h)

theorem orbitCoordinateNormalize_projection (i : Fin n) :
    orbitCoordinateNormalize b d E r a ha i ≫ orbitSliceToChart b d i =
      orbitCoordinateProjection b d i := pullback.lift_snd _ _ _

/-- Scalar-times-coordinate-one reconstruction on the same pullbacks. -/
def orbitCoordinateDenormalize (i : Fin n) :
    Unitriangular.glObject k 1 ⊗ orbitSlice b d i ⟶ orbitCoordinate b d i :=
  lift (fst _ _) (snd _ _ ≫ pullback.fst _ _) ≫ orbitCoordinateScalar b d E r a ha i

theorem orbitCoordinateDenormalize_projection (i : Fin n) :
    orbitCoordinateDenormalize b d E r a ha i ≫ pullback.snd d (coordinateToPunctured b i) =
      lift (fst _ _) (snd _ _ ≫ orbitSliceToChart b d i) ≫ coneDenormalize b i := by
  rw [orbitCoordinateDenormalize,orbitCoordinateScalar_on_tests]
  have hs : (pullback.fst (pullback.snd d (coordinateToPunctured b i)) (coordinateSection b i)) ≫
      pullback.snd d (coordinateToPunctured b i) =
        orbitSliceToChart b d i ≫ coordinateSection b i := pullback.condition
  rw [Category.assoc,hs]
  haveI : Mono (coneNormalize b i) := inferInstanceAs (Mono (coneCoordinateNormalizationIso b i).hom)
  apply (cancel_mono (coneNormalize b i)).mp
  rw [coordinateScalarAction_normalize]
  have hs1 : coordinateSection b i ≫ coneNormalize b i ≫ fst _ _ = 1 := by
    rw [← Category.assoc,coordinateSection_normalize,lift_fst]
  have hs2 : coordinateSection b i ≫ coneNormalize b i ≫ snd _ _ = 𝟙 _ := by
    rw [← Category.assoc,coordinateSection_normalize,lift_snd]
  conv_rhs => rw [Category.assoc,coneDenormalize_normalize,Category.comp_id]
  simp only [Category.assoc,hs1,hs2,MonObj.comp_one,mul_one,Category.comp_id]

def orbitCoordinateNormalizationIso (i : Fin n) :
    orbitCoordinate b d i ≅ Unitriangular.glObject k 1 ⊗ orbitSlice b d i where
  hom := lift (orbitCoordinateUnit b d i) (orbitCoordinateNormalize b d E r a ha i)
  inv := orbitCoordinateDenormalize b d E r a ha i
  hom_inv_id := by
    apply (cancel_mono (pullback.snd d (coordinateToPunctured b i))).mp
    rw [Category.assoc,orbitCoordinateDenormalize_projection,← Category.assoc,comp_lift]
    simp only [← Category.assoc,lift_fst,lift_snd]
    rw [orbitCoordinateNormalize_projection]
    change lift (pullback.snd d (coordinateToPunctured b i) ≫ coneNormalize b i ≫ fst _ _)
      (pullback.snd d (coordinateToPunctured b i) ≫ coneNormalize b i ≫ snd _ _) ≫
        coneDenormalize b i = _
    rw [← comp_lift,← comp_lift,lift_fst_snd,Category.comp_id,Category.assoc,
      coneNormalize_denormalize,Category.comp_id,Category.id_comp]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,lift_fst,orbitCoordinateUnit]
      rw [← Category.assoc,← Category.assoc,orbitCoordinateDenormalize_projection]
      simp only [Category.assoc,coneDenormalize_normalize,Category.comp_id,lift_fst,Category.id_comp]
    · apply (cancel_mono (orbitSliceToChart b d i)).mp
      simp only [Category.assoc,lift_snd,orbitCoordinateNormalize_projection,
        orbitCoordinateProjection]
      rw [← Category.assoc,orbitCoordinateDenormalize_projection]
      have hd : coneDenormalize b i ≫ coneNormalize b i ≫ snd _ _ = snd _ _ := by
        rw [← Category.assoc,coneDenormalize_normalize,Category.id_comp]
      simp only [coordinateProjection,Category.assoc,hd,lift_snd,Category.id_comp]

end LocalDensityMass.RepresentationProjectiveCharts
