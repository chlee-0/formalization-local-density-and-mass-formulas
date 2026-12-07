import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSlice
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPair
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPairLocalized

/-! The inverse-coordinate source correction into the orbit slice.
Every triangle is a whole morphism over the base. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u}
  [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)
local instance sliceSourceGLGroup : GrpObj (Unitriangular.glObject k 1) :=
  NaiveOrthogonal.groupObject 0

theorem coordinateCorrection_on_tests (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ coneCoordinateChart b i) :
    lift ((q ≫ coneNormalize b i ≫ fst _ _)⁻¹) q ≫ coordinateScalarAction b i =
      q ≫ coordinateProjection b i ≫ coordinateSection b i := by
  have h := congrArg (fun f => q ≫ f) (coordinateScalarAction_normalizing b i)
  simpa only [← Category.assoc,comp_lift,GrpObj.comp_inv,Category.comp_id] using h

/-- The scalar is the inverse of the OLD receiving coordinate unit. -/
def orbitSourceCorrection (i : Fin n) : orbitCoordinateSource b E r v i ⟶
    Unitriangular.glObject k 1 ⊗ E :=
  lift ((orbitCoordinateRestriction b E r v i ≫ coneNormalize b i ≫ fst _ _)⁻¹)
    (orbitCoordinateInclusion b E r v i)

theorem orbitSourceCorrection_projections (i : Fin n) :
    orbitSourceCorrection b E r v i ≫ fst _ _ =
      (orbitCoordinateRestriction b E r v i ≫ coneNormalize b i ≫ fst _ _)⁻¹ ∧
    orbitSourceCorrection b E r v i ≫ snd _ _ = orbitCoordinateInclusion b E r v i :=
  ⟨lift_fst _ _,lift_snd _ _⟩

theorem orbitSourceCorrection_unit (i : Fin n) :
    scalarUnitEquiv _ (orbitSourceCorrection b E r v i ≫ fst _ _) =
      (coneCoordinateUnit b i (orbitCoordinateRestriction b E r v i))⁻¹ := by
  rw [(orbitSourceCorrection_projections b E r v i).1,map_inv,coneNormalize_unit]

variable {O : Over (NaiveOrthogonal.Base (A := k))}
  (d : O ⟶ puncturedCone b) [Mono d]
  (p : Unitriangular.glObject k 1 ⊗ E ⟶ O)
  (hp : p ≫ d ≫ puncturedConeInclusion b = saturatedConeOrbit b E r v)

include hp in
theorem orbitSourceCorrection_cone (i : Fin n) :
    (orbitSourceCorrection b E r v i ≫ p) ≫ d ≫ puncturedConeInclusion b =
      (orbitCoordinateRestriction b E r v i ≫ coordinateProjection b i ≫
        coordinateSection b i) ≫ coneCoordinateInclusion b i := by
  rw [Category.assoc,hp,orbitSourceCorrection,saturatedConeOrbit_on_tests]
  rw [← orbitCoordinateRestriction_triangle]
  exact (coordinateScalarAction_on_tests b i _ _).symm.trans
    (congrArg (fun q => q ≫ coneCoordinateInclusion b i)
      (coordinateCorrection_on_tests b i (orbitCoordinateRestriction b E r v i)))

include hp in
theorem orbitSourceCorrection_punctured (i : Fin n) :
    (orbitSourceCorrection b E r v i ≫ p) ≫ d =
      (orbitCoordinateRestriction b E r v i ≫ coordinateProjection b i ≫
        coordinateSection b i) ≫ coordinateToPunctured b i := by
  apply (cancel_mono (puncturedConeInclusion b)).mp
  simpa only [Category.assoc,coordinateToPunctured_inclusion] using
    orbitSourceCorrection_cone b E r v d p hp i

def orbitSourceCorrectedCoordinate (i : Fin n) : orbitCoordinateSource b E r v i ⟶
    orbitCoordinate b d i :=
  pullback.lift (orbitSourceCorrection b E r v i ≫ p)
    (orbitCoordinateRestriction b E r v i ≫ coordinateProjection b i ≫ coordinateSection b i)
    (orbitSourceCorrection_punctured b E r v d p hp i)

/-- Map to Zi, rather than a map merely to its ambient Ci. -/
def orbitSourceToSlice (i : Fin n) : orbitCoordinateSource b E r v i ⟶ orbitSlice b d i :=
  pullback.lift (orbitSourceCorrectedCoordinate b E r v d p hp i)
    (orbitCoordinateRestriction b E r v i ≫ coordinateProjection b i)
    (pullback.lift_snd _ _ _)

theorem orbitSourceToSlice_chart (i : Fin n) :
    orbitSourceToSlice b E r v d p hp i ≫ orbitSliceToChart b d i =
      orbitCoordinateRestriction b E r v i ≫ coordinateProjection b i :=
  pullback.lift_snd _ _ _

theorem orbitSourceToSlice_first (i : Fin n) :
    orbitSourceToSlice b E r v d p hp i ≫ pullback.fst _ _ =
      orbitSourceCorrectedCoordinate b E r v d p hp i := pullback.lift_fst _ _ _

theorem orbitSourceToSlice_triangle (i : Fin n) :
    orbitSourceToSlice b E r v d p hp i ≫ orbitSliceToOrbit b d i =
      orbitSourceCorrection b E r v i ≫ p := by
  rw [orbitSliceToOrbit,← Category.assoc,orbitSourceToSlice_first]
  exact pullback.lift_fst _ _ _

theorem coordinateSection_coordinate (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ AffineEtaleReduction.affine (A := k) (chartRing (k := k) i)) :
    coneCoordinates b ((q ≫ coordinateSection b i) ≫ coneCoordinateInclusion b i) i = 1 := by
  have hq : q ≫ coordinateSection b i = lift (1 : X ⟶ Unitriangular.glObject k 1) q ≫
      coneDenormalize b i := by
    simp only [coordinateSection,← Category.assoc,comp_lift,MonObj.comp_one,Category.comp_id]
  rw [hq,coneDenormalize_coordinates]
  simp only [Pi.smul_apply,smul_eq_mul,normalizedCoordinates_self,mul_one,map_one,Units.val_one]

include hp in
/-- The universal slice equation is in the entire receiving ring. -/
theorem orbitSlice_source_equation (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ Unitriangular.glObject k 1 ⊗ E) (z : X ⟶ orbitSlice b d i)
    (he : g ≫ p = z ≫ orbitSliceToOrbit b d i) :
    (scalarUnitEquiv X (g ≫ fst _ _)).val *
      coneCoordinates b ((g ≫ snd _ _) ≫ coneOrbit b E r v) i = 1 := by
  have hs : orbitSliceToOrbit b d i ≫ d ≫ puncturedConeInclusion b =
      orbitSliceToChart b d i ≫ coordinateSection b i ≫ coneCoordinateInclusion b i := by
    simpa only [Category.assoc,coordinateToPunctured_inclusion] using
      congrArg (fun f => f ≫ puncturedConeInclusion b) (orbitSlice_triangle b d i)
  have hf := congrArg (fun f => f ≫ d ≫ puncturedConeInclusion b) he
  simp only [Category.assoc,hp,hs] at hf
  have hg : lift (g ≫ fst _ _) (g ≫ snd _ _) = g := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [lift_fst,lift_snd]
  have h := congrArg (fun f => coneCoordinates b f i) hf
  rw [← hg,saturatedConeOrbit_on_tests,coneRescale_coordinates] at h
  change _ = _ at h
  have hv := coordinateSection_coordinate b i (z ≫ orbitSliceToChart b d i)
  simpa only [Category.assoc,Pi.smul_apply,smul_eq_mul,lift_fst,lift_snd] using h.trans hv

include hp in
theorem orbitSlice_source_unit (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ Unitriangular.glObject k 1 ⊗ E) (z : X ⟶ orbitSlice b d i)
    (he : g ≫ p = z ≫ orbitSliceToOrbit b d i) :
    IsUnit (coneCoordinates b ((g ≫ snd _ _) ≫ coneOrbit b E r v) i) := by
  exact isUnit_iff_exists_inv.mpr ⟨(scalarUnitEquiv X (g ≫ fst _ _)).val,
    (mul_comm _ _).trans (orbitSlice_source_equation b E r v d p hp i g z he)⟩

def orbitSliceSourceLift (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ Unitriangular.glObject k 1 ⊗ E) (z : X ⟶ orbitSlice b d i)
    (he : g ≫ p = z ≫ orbitSliceToOrbit b d i) : X ⟶ orbitCoordinateSource b E r v i :=
  OpenFactor.lift (g ≫ snd _ _) (orbitSourceOpen E b r v i) (by
    have hpre : (g ≫ snd _ _).left ⁻¹ᵁ orbitSourceOpen E b r v i = ⊤ := by
      rw [← coneOrbit_preimage_coordinate b E r v i]
      change (g ≫ snd _ _).left ⁻¹ᵁ ((coneOrbit b E r v).left ⁻¹ᵁ coneCoordinateOpen b i) = ⊤
      rw [← Scheme.Hom.comp_preimage]
      change ((g ≫ snd _ _) ≫ coneOrbit b E r v).left ⁻¹ᵁ coneCoordinateOpen b i = ⊤
      rw [coneCoordinateOpen,coneCoordinateOpen_preimage]
      exact X.left.basicOpen_of_isUnit (orbitSlice_source_unit b E r v d p hp i g z he)
    rintro _ ⟨x,rfl⟩
    change x ∈ (g ≫ snd _ _).left ⁻¹ᵁ orbitSourceOpen E b r v i
    rw [hpre]
    trivial)

theorem orbitSliceSourceLift_inclusion (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ Unitriangular.glObject k 1 ⊗ E) (z : X ⟶ orbitSlice b d i)
    (he : g ≫ p = z ≫ orbitSliceToOrbit b d i) :
    orbitSliceSourceLift b E r v d p hp i g z he ≫ orbitCoordinateInclusion b E r v i =
      g ≫ snd _ _ := OpenFactor.lift_inclusion _ _ _

theorem orbitSliceSourceLift_correction (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ Unitriangular.glObject k 1 ⊗ E) (z : X ⟶ orbitSlice b d i)
    (he : g ≫ p = z ≫ orbitSliceToOrbit b d i) :
    orbitSliceSourceLift b E r v d p hp i g z he ≫ orbitSourceCorrection b E r v i = g := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [orbitSourceCorrection,comp_lift,lift_fst,GrpObj.comp_inv,Category.assoc]
    apply (scalarUnitEquiv X).injective
    rw [map_inv]
    have hc : scalarUnitEquiv X
        (orbitSliceSourceLift b E r v d p hp i g z he ≫
          orbitCoordinateRestriction b E r v i ≫ coneNormalize b i ≫ fst _ _) =
        (scalarUnitEquiv X (g ≫ fst _ _))⁻¹ := by
      rw [← Category.assoc,coneNormalize_unit]
      apply Units.ext
      rw [coneCoordinateUnit_val,Category.assoc,orbitCoordinateRestriction_triangle,
        ← Category.assoc,orbitSliceSourceLift_inclusion]
      let u := scalarUnitEquiv X (g ≫ fst _ _)
      have h := orbitSlice_source_equation b E r v d p hp i g z he
      change _ = (u⁻¹).val
      calc
        _ = ((u⁻¹).val * u.val) * coneCoordinates b ((g ≫ snd _ _) ≫ coneOrbit b E r v) i := by
          rw [Units.inv_mul,one_mul]
        _ = (u⁻¹).val * 1 := by rw [mul_assoc,h]
        _ = _ := mul_one _
    rw [hc,inv_inv]
  · simp only [orbitSourceCorrection,comp_lift,lift_snd]
    exact orbitSliceSourceLift_inclusion b E r v d p hp i g z he

theorem orbitSliceSourceLift_slice (i : Fin n)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ Unitriangular.glObject k 1 ⊗ E) (z : X ⟶ orbitSlice b d i)
    (he : g ≫ p = z ≫ orbitSliceToOrbit b d i) :
    orbitSliceSourceLift b E r v d p hp i g z he ≫ orbitSourceToSlice b E r v d p hp i = z := by
  apply (cancel_mono (orbitSliceToOrbit b d i)).mp
  rw [Category.assoc,orbitSourceToSlice_triangle,← Category.assoc,
    orbitSliceSourceLift_correction,he]

/-- Both inverse fields on the Over pullback, not just point bijectivity. -/
def orbitSliceSourcePullbackIso (i : Fin n) : orbitCoordinateSource b E r v i ≅
    pullback p (orbitSliceToOrbit b d i) where
  hom := pullback.lift (orbitSourceCorrection b E r v i)
    (orbitSourceToSlice b E r v d p hp i) (orbitSourceToSlice_triangle b E r v d p hp i).symm
  inv := orbitSliceSourceLift b E r v d p hp i (pullback.fst _ _) (pullback.snd _ _)
    pullback.condition
  hom_inv_id := by
    letI := orbitCoordinateInclusion_mono b E r v i
    apply (cancel_mono (orbitCoordinateInclusion b E r v i)).mp
    rw [Category.assoc,orbitSliceSourceLift_inclusion,← Category.assoc,pullback.lift_fst]
    exact (orbitSourceCorrection_projections b E r v i).2.trans (Category.id_comp _).symm
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,orbitSliceSourceLift_correction,Category.id_comp]
    · rw [Category.assoc,pullback.lift_snd,orbitSliceSourceLift_slice,Category.id_comp]

theorem orbitSliceSourcePullbackIso_hom_projections (i : Fin n) :
    (orbitSliceSourcePullbackIso b E r v d p hp i).hom ≫ pullback.fst _ _ =
      orbitSourceCorrection b E r v i ∧
    (orbitSliceSourcePullbackIso b E r v d p hp i).hom ≫ pullback.snd _ _ =
      orbitSourceToSlice b E r v d p hp i := ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

theorem orbitSliceSourcePullbackIso_inv_projections (i : Fin n) :
    (orbitSliceSourcePullbackIso b E r v d p hp i).inv ≫ orbitSourceCorrection b E r v i =
      pullback.fst p (orbitSliceToOrbit b d i) ∧
    (orbitSliceSourcePullbackIso b E r v d p hp i).inv ≫ orbitSourceToSlice b E r v d p hp i =
      pullback.snd p (orbitSliceToOrbit b d i) :=
  ⟨orbitSliceSourceLift_correction b E r v d p hp i (pullback.fst _ _)
      (pullback.snd _ _) pullback.condition,
    orbitSliceSourceLift_slice b E r v d p hp i (pullback.fst _ _)
      (pullback.snd _ _) pullback.condition⟩

/-- The same square is cartesian in schemes, with both underlying projections. -/
theorem orbitSliceSource_scheme_square (i : Fin n) :
    IsPullback (orbitSourceCorrection b E r v i).left
      (orbitSourceToSlice b E r v d p hp i).left p.left (orbitSliceToOrbit b d i).left := by
  have h : IsPullback (orbitSourceCorrection b E r v i)
      (orbitSourceToSlice b E r v d p hp i) p (orbitSliceToOrbit b d i) :=
    (IsPullback.of_hasPullback p (orbitSliceToOrbit b d i)).of_iso
    (orbitSliceSourcePullbackIso b E r v d p hp i).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simpa using (orbitSliceSourcePullbackIso_inv_projections b E r v d p hp i).1.symm)
    (by simpa using (orbitSliceSourcePullbackIso_inv_projections b E r v d p hp i).2.symm)
    (by simp) (by simp)
  exact h.map (Over.forget _)

/-- Geometry transfers only after the whole cartesian square. -/
theorem orbitSourceToSlice_fppf (i : Fin n) [IsAffineHom p.left] [Flat p.left]
    [Surjective p.left] [LocallyOfFinitePresentation p.left] :
    IsAffineHom (orbitSourceToSlice b E r v d p hp i).left ∧
    Flat (orbitSourceToSlice b E r v d p hp i).left ∧
    Surjective (orbitSourceToSlice b E r v d p hp i).left ∧
    LocallyOfFinitePresentation (orbitSourceToSlice b E r v d p hp i).left :=
  ⟨MorphismProperty.of_isPullback (P := @IsAffineHom) (orbitSliceSource_scheme_square b E r v d p hp i) inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) (orbitSliceSource_scheme_square b E r v d p hp i) inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) (orbitSliceSource_scheme_square b E r v d p hp i) inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) (orbitSliceSource_scheme_square b E r v d p hp i) inferInstance⟩

/-- Same old chart kernel pair, by cancellation of the slice Mono. -/
def orbitSliceKernelPairComparison (i : Fin n) :
    pullback (orbitSourceToSlice b E r v d p hp i) (orbitSourceToSlice b E r v d p hp i) ≅
      pullback (orbitChart b E r v i) (orbitChart b E r v i) :=
  OrbitChartKernelPair.monoTargetIso _ _ (orbitSliceToChart b d i)
    (orbitSourceToSlice_chart b E r v d p hp i)

theorem orbitSliceKernelPairComparison_hom_projections (i : Fin n) :
    (orbitSliceKernelPairComparison b E r v d p hp i).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitSliceKernelPairComparison b E r v d p hp i).hom ≫ pullback.snd _ _ = pullback.snd _ _ :=
  OrbitChartKernelPair.monoTargetIso_hom_projections _ _ _ _

theorem orbitSliceKernelPairComparison_inv_projections (i : Fin n) :
    (orbitSliceKernelPairComparison b E r v d p hp i).inv ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitSliceKernelPairComparison b E r v d p hp i).inv ≫ pullback.snd _ _ = pullback.snd _ _ :=
  OrbitChartKernelPair.monoTargetIso_inv_projections _ _ _ _

end LocalDensityMass.RepresentationProjectiveCharts
