import LocalDensityMass.Geometry.Kernel.Quotients.QuotientWholeKernelFiniteEtaleSmoothness
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientKernelCentrality
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisComparison
import LocalDensityMass.Foundations.GroupCentres.AffineCenterGroup

/-! The same whole Q-kernel maps to the whole centre over kappa.
Whole conjugation is first detected on the reduced Q-times-K source. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance wholeCentreQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance wholeCentreHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance wholeCentreKGroup : GrpObj (L.quotientResidualIdentityKernelObject D m hm) := L.quotientResidualIdentityKernelGroup D m hm
local instance wholeCentreQAffine : IsAffine (L.identityRightInvariantObject D m hm).left := (L.identityRightInvariantObject_geometry D m hm).1
local instance wholeCentreQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom := (L.identityRightInvariantObject_geometry D m hm).2
local instance wholeCentreQSmooth : Smooth (L.identityRightInvariantObject D m hm).hom := L.identityRightInvariantObject_smooth D m hm
local instance wholeCentreKAffine : IsAffine (L.quotientResidualIdentityKernelObject D m hm).left := (L.quotientResidualIdentityKernel_geometry D m hm).1
local instance wholeCentreKFT : LocallyOfFiniteType (L.quotientResidualIdentityKernelObject D m hm).hom := (L.quotientResidualIdentityKernel_geometry D m hm).2
local instance wholeCentreqHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance wholeCentreInclusionHom : IsMonHom (L.quotientResidualIdentityKernelInclusion D m hm) := GroupSchemeKernel.inclusion_isMonHom _

/-- Entire conjugation on Q times its whole kernel. -/
theorem quotientWholeKernel_conjugation_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    let Q := L.identityRightInvariantObject D m hm
    let K := L.quotientResidualIdentityKernelObject D m hm
    let i := L.quotientResidualIdentityKernelInclusion D m hm
    fst Q K * (snd Q K ≫ i) * (fst Q K)⁻¹ = snd Q K ≫ i := by
  let Q := L.identityRightInvariantObject D m hm
  let K := L.quotientResidualIdentityKernelObject D m hm
  let H := L.residualIdentityObject D
  let i := L.quotientResidualIdentityKernelInclusion D m hm
  let q := L.identityRightInvariantResidualIdentityFactor D m hm
  letI : Smooth K.hom := L.quotientWholeKernel_smooth_of_smoothness D m hm Smoothness
  letI : IsAffineHom Q.hom := isAffineHom_of_isAffine Q.hom
  letI : IsAffine (Q ⊗ K).left := by
    change IsAffine (pullback Q.hom K.hom : Scheme)
    infer_instance
  letI : Smooth (Q ⊗ K).hom := by
    change Smooth (pullback.fst Q.hom K.hom ≫ Q.hom)
    infer_instance
  letI : LocallyOfFiniteType (Q ⊗ K).hom := inferInstance
  letI : IsReduced (Q ⊗ K).left := AffineReducedField.smooth_reduced _
  apply AffineGeometricFinite.reduced_maps_ext
  intro p
  rw [MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv]
  let d := GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)
  let B := Over.pullback d
  letI : GrpObj (B.obj Q) := Functor.grpObjObj
  letI : GrpObj (B.obj H) := Functor.grpObjObj
  let e := ScalarFiber.pointsMulEquiv d Q
  let y : Over.mk d ⟶ Q := p ≫ snd Q K ≫ i
  let g : Over.mk d ⟶ Q := p ≫ fst Q K
  have hi : i ≫ q = 1 := GroupSchemeKernel.inclusion_identity q
  have hy : y ≫ q = 1 := by
    change ((p ≫ snd Q K) ≫ i) ≫ q = 1
    rw [Category.assoc,hi,MonObj.comp_one]
  have hyB : e.symm y ≫ B.map q = 1 := by
    exact (ComponentGalois.comparison_point_lift Q H q y).symm.trans
      ((congrArg (ScalarFiber.pointsMulEquiv d H).symm hy).trans
        (map_one (ScalarFiber.pointsMulEquiv d H).symm))
  let X := 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ)))
  letI : IsReduced X.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of (AlgebraicClosure κ))))
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing X) := inferInstance
  obtain ⟨a,ha,_⟩ := L.quotientReducedKernelField_kernel_unique_lift D m hm
    (AlgebraicClosure κ) X (e.symm y) hyB
  have hc := L.quotientGeometricReducedKernel_allScheme_central D m hm X (e.symm g) a
  rw [ha] at hc
  have h : Commute g y := by
    change g*y = y*g
    apply e.symm.injective
    simpa only [map_mul] using hc.eq
  exact h.mul_inv_cancel

/-- Every scheme test sees the whole kernel as central. -/
theorem quotientWholeKernel_allScheme_central_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (g : X ⟶ L.identityRightInvariantObject D m hm)
    (y : X ⟶ L.quotientResidualIdentityKernelObject D m hm) :
    Commute g (y ≫ L.quotientResidualIdentityKernelInclusion D m hm) := by
  have h := congrArg (fun f => lift g y ≫ f) (L.quotientWholeKernel_conjugation_of_smoothness D m hm Smoothness)
  rw [MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv,lift_fst,← Category.assoc,lift_snd] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- The whole kernel map to the canonical whole centre of Q. -/
def quotientWholeKernelToWholeCentreOfSmoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    L.quotientResidualIdentityKernelObject D m hm ⟶
      AffineCenter.centerObject (L.identityRightInvariantObject D m hm) :=
  AffineCenter.centerUniversalLift _ _ (L.quotientResidualIdentityKernelInclusion D m hm)
    (fun Y f q => (L.quotientWholeKernel_allScheme_central_of_smoothness D m hm Smoothness Y q f).symm)

/-- Entire inclusion triangle. The centre has not been reduced. -/
theorem quotientWholeKernelToWholeCentre_triangle_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    L.quotientWholeKernelToWholeCentreOfSmoothness D m hm Smoothness ≫
      AffineCenter.centerInclusion (L.identityRightInvariantObject D m hm) =
      L.quotientResidualIdentityKernelInclusion D m hm :=
  AffineCenter.centerUniversalLift_comp _ _ _ _

/-- The same central factor preserves the group law. -/
theorem quotientWholeKernelToWholeCentre_isMonHom_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    letI : GrpObj (AffineCenter.centerObject (L.identityRightInvariantObject D m hm)) :=
      AffineCenter.centerGroup _
    IsMonHom (L.quotientWholeKernelToWholeCentreOfSmoothness D m hm Smoothness) := by
  let Q := L.identityRightInvariantObject D m hm
  letI : GrpObj (AffineCenter.centerObject Q) := AffineCenter.centerGroup Q
  letI := AffineCenter.centerInclusion_closed Q
  letI : Mono (AffineCenter.centerInclusion Q) := Over.mono_of_mono_left _
  letI := AffineCenter.centerInclusion_isMonHom Q
  exact GroupSchemeKernel.factor_isMonHom (AffineCenter.centerInclusion Q)
    (L.quotientResidualIdentityKernelInclusion D m hm) _
    (L.quotientWholeKernelToWholeCentre_triangle_of_smoothness D m hm Smoothness)

/-- Every base-scheme change retains the whole central triangle. -/
theorem quotientWholeKernelToWholeCentre_scalar_triangle_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    {S : Scheme.{u}} (b : S ⟶ NaiveOrthogonal.Base (A := κ)) :
    (Over.pullback b).map (L.quotientWholeKernelToWholeCentreOfSmoothness D m hm Smoothness) ≫
      (Over.pullback b).map (AffineCenter.centerInclusion (L.identityRightInvariantObject D m hm)) =
      (Over.pullback b).map (L.quotientResidualIdentityKernelInclusion D m hm) := by
  rw [← Functor.map_comp,quotientWholeKernelToWholeCentre_triangle_of_smoothness]
end LocalDensityMass.BasedLattice

