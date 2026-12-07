import LocalDensityMass.Foundations.FlagVarieties.Families.FlagStabilizer
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift
import LocalDensityMass.Geometry.Kernel.SchemeKernel.SolvableRepresentationKernel

/-! The same Chevalley representation need not be faithful. Its
entire kernel is a closed subgroup of same Borel; its point
groups on every scheme are solvable. Other flag images remain a separate step. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance representationKernelCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance representationKernelCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance representationKernelCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
variable (K : Type u) [Field K] [Algebra κ K]
local instance representationKernelFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance representationKernelFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance representationKernelFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2
variable [IsAlgClosed K]
local instance representationKernelGLGroup : GrpObj
    (Unitriangular.glObject K (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  NaiveOrthogonal.groupObject 0

/-- Identity in the represented GL gives a UNIQUE Borel lift
on every scheme. This uses the same line and the whole identity equation. -/
theorem quotientFieldBorelRepresentation_kernel_lift
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (hp : p ≫ (L.quotientFieldBorelLineRepresentation D m hm K).morphism = 1) :
    ∃! h : X ⟶ (L.quotientFieldBorel D m hm K).object,
      h ≫ (L.quotientFieldBorel D m hm K).inclusion = p := by
  apply (L.quotientFieldBorelLine_stabilizer_allScheme D m hm K X p).mp
  refine ⟨1,?_⟩
  rw [hp,map_one]
  simp only [NaiveOrthogonal.Point.one_matrix,Matrix.one_mulVec,one_smul]

/-- Entire unit pullback of the representation. -/
abbrev quotientFieldBorelRepresentationKernel :=
  GroupSchemeKernel.object (L.quotientFieldBorelLineRepresentation D m hm K).morphism

local instance representationKernelGroup : GrpObj
    (L.quotientFieldBorelRepresentationKernel D m hm K) :=
  GroupSchemeKernel.groupObject (L.quotientFieldBorelLineRepresentation D m hm K).morphism

/-- The whole kernel universal point gives a regular map to same Borel. -/
def quotientFieldBorelRepresentationKernelToBorel :
    L.quotientFieldBorelRepresentationKernel D m hm K ⟶
      (L.quotientFieldBorel D m hm K).object :=
  Classical.choose (L.quotientFieldBorelRepresentation_kernel_lift D m hm K _
    (GroupSchemeKernel.inclusion (L.quotientFieldBorelLineRepresentation D m hm K).morphism)
    (GroupSchemeKernel.inclusion_identity _))

theorem quotientFieldBorelRepresentationKernelToBorel_triangle :
    L.quotientFieldBorelRepresentationKernelToBorel D m hm K ≫
      (L.quotientFieldBorel D m hm K).inclusion =
    GroupSchemeKernel.inclusion (L.quotientFieldBorelLineRepresentation D m hm K).morphism :=
  (Classical.choose_spec (L.quotientFieldBorelRepresentation_kernel_lift D m hm K _
    (GroupSchemeKernel.inclusion (L.quotientFieldBorelLineRepresentation D m hm K).morphism)
    (GroupSchemeKernel.inclusion_identity _))).1

theorem quotientFieldBorelRepresentationKernelToBorel_group :
    IsMonHom (L.quotientFieldBorelRepresentationKernelToBorel D m hm K) := by
  letI := GroupSchemeKernel.inclusion_isMonHom
    (L.quotientFieldBorelLineRepresentation D m hm K).morphism
  letI : Mono (L.quotientFieldBorel D m hm K).inclusion :=
    Over.mono_of_mono_left _
  exact GroupSchemeKernel.factor_isMonHom _ _ _
    (L.quotientFieldBorelRepresentationKernelToBorel_triangle D m hm K)

theorem quotientFieldBorelRepresentationKernelToBorel_closed :
    IsClosedImmersion (L.quotientFieldBorelRepresentationKernelToBorel D m hm K).left := by
  have he := congrArg (fun q => q.left)
    (L.quotientFieldBorelRepresentationKernelToBorel_triangle D m hm K)
  change (L.quotientFieldBorelRepresentationKernelToBorel D m hm K).left ≫
    (L.quotientFieldBorel D m hm K).inclusion.left = _ at he
  haveI : IsClosedImmersion
      ((L.quotientFieldBorelRepresentationKernelToBorel D m hm K).left ≫
        (L.quotientFieldBorel D m hm K).inclusion.left) := by
    rw [he]
    exact GroupSchemeKernel.inclusion_closed _
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (L.quotientFieldBorelRepresentationKernelToBorel D m hm K).left
    (L.quotientFieldBorel D m hm K).inclusion.left

/-- No smoothness or reducedness is asserted for this whole kernel. -/
theorem quotientFieldBorelRepresentationKernel_geometry :
    IsAffine (L.quotientFieldBorelRepresentationKernel D m hm K).left ∧
    LocallyOfFiniteType (L.quotientFieldBorelRepresentationKernel D m hm K).hom :=
  GroupSchemeKernel.geometry _

/-- Kernel-point embedding into Borel points, using the
entire kernel and its regular group factorization. -/
def quotientFieldBorelRepresentationKernelPointHom
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    (SchemeLinear.testPoints _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) X).ker →*
      (X ⟶ (L.quotientFieldBorel D m hm K).object) := by
  letI := L.quotientFieldBorelRepresentationKernelToBorel_group D m hm K
  exact (GroupSchemeKernel.pointHom
    (L.quotientFieldBorelRepresentationKernelToBorel D m hm K) X).comp
      (GroupSchemeKernel.pointsMulEquiv
        (L.quotientFieldBorelLineRepresentation D m hm K).morphism X).symm.toMonoidHom

theorem quotientFieldBorelRepresentationKernelPointHom_triangle
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : (SchemeLinear.testPoints _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) X).ker) :
    L.quotientFieldBorelRepresentationKernelPointHom D m hm K X p ≫
      (L.quotientFieldBorel D m hm K).inclusion = p.val := by
  change (_ ≫ L.quotientFieldBorelRepresentationKernelToBorel D m hm K) ≫ _ = _
  rw [Category.assoc,L.quotientFieldBorelRepresentationKernelToBorel_triangle]
  exact congrArg Subtype.val ((GroupSchemeKernel.pointsMulEquiv
    (L.quotientFieldBorelLineRepresentation D m hm K).morphism X).apply_symm_apply p)

theorem quotientFieldBorelRepresentationKernelPointHom_injective
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    Function.Injective (L.quotientFieldBorelRepresentationKernelPointHom D m hm K X) := by
  intro p q h
  apply Subtype.ext
  rw [← L.quotientFieldBorelRepresentationKernelPointHom_triangle D m hm K X p,
    ← L.quotientFieldBorelRepresentationKernelPointHom_triangle D m hm K X q,h]

/-- Every scheme-test representation kernel group is solvable, even when
the kernel or test is nonreduced. This does not assert kernel smoothness. -/
theorem quotientFieldBorelRepresentation_pointKernel_solvable
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    Group.IsSolvable (SchemeLinear.testPoints _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) X).ker := by
  letI := (L.quotientFieldBorel D m hm K).series.points X
  exact Group.isSolvable_of_isSolvable_injective
    (L.quotientFieldBorelRepresentationKernelPointHom_injective D m hm K X)

theorem quotientFieldBorelRepresentationKernel_points_solvable
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    Group.IsSolvable (X ⟶ L.quotientFieldBorelRepresentationKernel D m hm K) := by
  letI : Group.IsSolvable (GroupSchemeKernel.pointHom
      (L.quotientFieldBorelLineRepresentation D m hm K).morphism X).ker :=
    L.quotientFieldBorelRepresentation_pointKernel_solvable D m hm K X
  exact Group.isSolvable_of_isSolvable_injective
    (f := (GroupSchemeKernel.pointsMulEquiv
      (L.quotientFieldBorelLineRepresentation D m hm K).morphism X).toMonoidHom)
    (GroupSchemeKernel.pointsMulEquiv
      (L.quotientFieldBorelLineRepresentation D m hm K).morphism X).injective

/-- For any point subgroup, only its represented IMAGE needs
solvability. This is explicitly conditional on that image, not faithfulness. -/
theorem quotientFieldBorelRepresentation_subgroup_solvable_of_image
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (H : Subgroup (X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)))
    [Group.IsSolvable (H.map (SchemeLinear.testPoints _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) X))] : Group.IsSolvable H := by
  letI := L.quotientFieldBorelRepresentation_pointKernel_solvable D m hm K X
  exact SolvableRepresentationKernel.subgroup_solvable
    (SchemeLinear.testPoints _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) X) H

/-- Both inclusions commute also as underlying Scheme morphisms. -/
theorem quotientFieldBorelRepresentationKernelToBorel_scheme_triangle :
    (L.quotientFieldBorelRepresentationKernelToBorel D m hm K).left ≫
      (L.quotientFieldBorel D m hm K).inclusion.left =
    (GroupSchemeKernel.inclusion (L.quotientFieldBorelLineRepresentation D m hm K).morphism).left :=
  congrArg (fun q => q.left)
    (L.quotientFieldBorelRepresentationKernelToBorel_triangle D m hm K)

theorem quotientFieldBorelRepresentationKernelToBorel_mono :
    Mono (L.quotientFieldBorelRepresentationKernelToBorel D m hm K) := by
  letI := L.quotientFieldBorelRepresentationKernelToBorel_closed D m hm K
  exact Over.mono_of_mono_left _

theorem quotientFieldBorelRepresentationKernelToBorel_unique
    (q : L.quotientFieldBorelRepresentationKernel D m hm K ⟶
      (L.quotientFieldBorel D m hm K).object)
    (hq : q ≫ (L.quotientFieldBorel D m hm K).inclusion =
      GroupSchemeKernel.inclusion (L.quotientFieldBorelLineRepresentation D m hm K).morphism) :
    q = L.quotientFieldBorelRepresentationKernelToBorel D m hm K := by
  letI : Mono (L.quotientFieldBorel D m hm K).inclusion := Over.mono_of_mono_left _
  apply (cancel_mono (L.quotientFieldBorel D m hm K).inclusion).mp
  rw [hq,L.quotientFieldBorelRepresentationKernelToBorel_triangle]

end LocalDensityMass.BasedLattice
