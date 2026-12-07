import LocalDensityMass.Geometry.Residual.ResidualRegularPoint

/-! Base-reduced q-kernel triviality and every-field whole kernel
points, descended from the source spectral construction. The whole
possibly nonreduced finite kernel scheme is deliberately retained. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance trivialQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance trivialHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance trivialNGroup : GrpObj (L.quotientReducedKernelObject D m hm) := L.quotientReducedKernelGroup D m hm
local instance trivialQAffine : IsAffine (L.identityRightInvariantObject D m hm).left := (L.identityRightInvariantObject_geometry D m hm).1
local instance trivialNAffine : IsAffine (L.quotientReducedKernelObject D m hm).left := (L.quotientReducedKernel_geometry D m hm).1
local instance trivialNFinite : IsFinite (L.quotientReducedKernelObject D m hm).hom := (L.quotientReducedKernel_geometry D m hm).2.1
local instance trivialNFT : LocallyOfFiniteType (L.quotientReducedKernelObject D m hm).hom := inferInstance
local instance trivialNReduced : IsReduced (L.quotientReducedKernelObject D m hm).left := (L.quotientReducedKernel_geometry D m hm).2.2.2
local instance trivialInclusionHom : IsMonHom (L.quotientReducedKernelInclusion D m hm) := L.quotientReducedKernelInclusion_isMonHom D m hm

/-- Scalar point projections and reduced-map detection
reflect the entire canonical geometric unit inclusion to residue field. -/
theorem quotientReducedKernel_eq_one : L.quotientReducedKernelInclusion D m hm = 1 := by
  apply AffineGeometricFinite.reduced_maps_ext
  intro p
  rw [MonObj.comp_one]
  let N := L.quotientReducedKernelObject D m hm
  let Q := L.identityRightInvariantObject D m hm
  let i := L.quotientReducedKernelInclusion D m hm
  let d := GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)
  let F := Over.pullback d
  letI : GrpObj (F.obj N) := Functor.grpObjObj
  letI : GrpObj (F.obj Q) := Functor.grpObjObj
  let z := (ScalarFiber.pointsMulEquiv d N).symm p
  have hz : z ≫ F.map i = 1 := by
    rw [show F.map i = 1 from (L.quotientGeometricReducedKernel_eq_one D m hm).1,MonObj.comp_one]
  have hnat : ScalarFiber.pointToBase d Q (z ≫ F.map i) = ScalarFiber.pointToBase d N z ≫ i := by
    apply Over.OverMorphism.ext
    change (z.left ≫ (F.map i).left) ≫ pullback.fst Q.hom d = (z.left ≫ pullback.fst N.hom d) ≫ i.left
    have hmap : (F.map i).left ≫ pullback.fst Q.hom d =
        pullback.fst N.hom d ≫ i.left := by
      exact pullback.lift_fst _ _ _
    rw [Category.assoc,hmap,Category.assoc]
  have h := congrArg (ScalarFiber.pointsMulEquiv d Q) hz
  rw [map_one] at h
  change ScalarFiber.pointToBase d Q (z ≫ F.map i) = 1 at h
  rw [hnat] at h
  have hp : ScalarFiber.pointToBase d N z = p := (ScalarFiber.pointsMulEquiv d N).apply_symm_apply p
  rwa [hp] at h

/-- Every residue field scheme test sees the entire trivial reduced inclusion. -/
theorem quotientReducedKernel_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.quotientReducedKernelObject D m hm) :
    p ≫ L.quotientReducedKernelInclusion D m hm = 1 := by
  rw [L.quotientReducedKernel_eq_one D m hm,MonObj.comp_one]

/-- The same reduced subgroup is the unit scheme, with its
group unit as inverse. No finite subgroup connectedness assumption. -/
def quotientReducedKernelUnitIso :
    L.quotientReducedKernelObject D m hm ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := κ))) := by
  let i := L.quotientReducedKernelInclusion D m hm
  letI := L.quotientReducedKernelInclusion_closed D m hm
  letI : Mono i := Over.mono_of_mono_left _
  refine ⟨toUnit _,η[_],?_,Subsingleton.elim _ _⟩
  apply (cancel_mono i).mp
  rw [show i = 1 from L.quotientReducedKernel_eq_one D m hm,MonObj.comp_one,Category.id_comp]

variable (K : Type u) [Field K] [Algebra κ K]
local instance trivialFieldQGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance trivialFieldHGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.residualIdentityObject D)) := Functor.grpObjObj
local instance trivialFieldNGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)) := Functor.grpObjObj

/-- Every receiving field and every reduced-global-section test has trivial
whole q_K kernel points. Arbitrary nonreduced tests remain excluded. -/
theorem quotientFieldKernel_reducedTest_eq_one
    (X : Over (NaiveOrthogonal.Base (A := K))) [_root_.IsReduced (NaiveOrthogonal.globalRing X)]
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))
    (hp : p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.identityRightInvariantResidualIdentityFactor D m hm) = 1) : p = 1 := by
  obtain ⟨a,ha,_⟩ := L.quotientReducedKernelField_kernel_unique_lift D m hm K X p hp
  rw [L.quotientReducedKernel_eq_one D m hm,Functor.map_one,MonObj.comp_one] at ha
  exact ha.symm

/-- In particular, all field-valued whole q-kernel points over every receiving
field are the unit, with no algebraicity or closedness assumption. -/
theorem quotientFieldKernelPoint_eq_one
    (p : AffineEtaleReduction.affine (A := K) K ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))
    (hp : p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.identityRightInvariantResidualIdentityFactor D m hm) = 1) : p = 1 := by
  let X := AffineEtaleReduction.affine (A := K) K
  letI : IsReduced X.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of K)))
  exact L.quotientFieldKernel_reducedTest_eq_one D m hm K X p hp

end LocalDensityMass.BasedLattice
