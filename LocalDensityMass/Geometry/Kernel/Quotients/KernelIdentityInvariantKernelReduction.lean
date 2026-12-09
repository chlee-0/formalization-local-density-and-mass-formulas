import LocalDensityMass.Geometry.Kernel.Quotients.KernelIdentityInvariantKernel
import LocalDensityMass.Foundations.Unipotence.FiniteFieldSchemeUnipotence
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnipotenceBasic

/-! Reduced pi-kernel and closed group comparisons
U⁰ -> (ker pi)_red -> J, retaining both whole triangles.
Neither comparison is asserted to be an isomorphism. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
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
local instance invariantKernelReductionG0Group : GrpObj (L.identityKernelObject D m) :=
  L.identityKernelGroup D m
local instance invariantKernelReductionWholeGroup : GrpObj (L.identityRightInvariantKernelObject D m hm) :=
  L.identityRightInvariantKernelGroup D m hm
local instance invariantKernelReductionWholeAffine : IsAffine (L.identityRightInvariantKernelObject D m hm).left :=
  (L.identityRightInvariantKernel_geometry D m hm).1
local instance invariantKernelReductionWholeFinite : LocallyOfFiniteType (L.identityRightInvariantKernelObject D m hm).hom :=
  (L.identityRightInvariantKernel_geometry D m hm).2

/-- Nilradical quotient of the entire pi-kernel, over residue field. -/
def identityRightInvariantReducedKernelObject :=
  AffineGroupReduction.object (L.identityRightInvariantKernelObject D m hm)
def identityRightInvariantReducedKernelGroup :
    GrpObj (L.identityRightInvariantReducedKernelObject D m hm) :=
  AffineGroupReduction.groupObject (L.identityRightInvariantKernelObject D m hm)
def identityRightInvariantReducedKernelInclusion :
    L.identityRightInvariantReducedKernelObject D m hm ⟶ L.identityRightInvariantKernelObject D m hm :=
  AffineGroupReduction.inclusion (L.identityRightInvariantKernelObject D m hm)
local instance invariantKernelReductionOwnGroup : GrpObj (L.identityRightInvariantReducedKernelObject D m hm) :=
  L.identityRightInvariantReducedKernelGroup D m hm

theorem identityRightInvariantReducedKernel_geometry :
    IsAffine (L.identityRightInvariantReducedKernelObject D m hm).left ∧
      LocallyOfFiniteType (L.identityRightInvariantReducedKernelObject D m hm).hom ∧
      IsReduced (L.identityRightInvariantReducedKernelObject D m hm).left :=
  AffineGroupReduction.geometry _
local instance invariantKernelReductionOwnAffine : IsAffine (L.identityRightInvariantReducedKernelObject D m hm).left :=
  (L.identityRightInvariantReducedKernel_geometry D m hm).1
local instance invariantKernelReductionOwnFinite : LocallyOfFiniteType (L.identityRightInvariantReducedKernelObject D m hm).hom :=
  (L.identityRightInvariantReducedKernel_geometry D m hm).2.1
local instance invariantKernelReductionOwnReduced : IsReduced (L.identityRightInvariantReducedKernelObject D m hm).left :=
  (L.identityRightInvariantReducedKernel_geometry D m hm).2.2

/-- Finite-field reduced affine group geometry derives Smoothness. -/
theorem identityRightInvariantReducedKernel_smooth :
    Smooth (L.identityRightInvariantReducedKernelObject D m hm).hom :=
  FiniteFieldReducedGroupSmooth.smooth _
theorem identityRightInvariantReducedKernelInclusion_isMonHom :
    IsMonHom (L.identityRightInvariantReducedKernelInclusion D m hm) :=
  AffineGroupReduction.inclusion_isMonHom _
theorem identityRightInvariantReducedKernelInclusion_closed :
    IsClosedImmersion (L.identityRightInvariantReducedKernelInclusion D m hm).left :=
  AffineGroupReduction.inclusion_closed _
local instance invariantKernelReductionOwnInclusionHom : IsMonHom (L.identityRightInvariantReducedKernelInclusion D m hm) :=
  L.identityRightInvariantReducedKernelInclusion_isMonHom D m hm
local instance invariantKernelReductionOwnInclusionClosed : IsClosedImmersion (L.identityRightInvariantReducedKernelInclusion D m hm).left :=
  L.identityRightInvariantReducedKernelInclusion_closed D m hm
local instance invariantKernelReductionOwnInclusionMono : Mono (L.identityRightInvariantReducedKernelInclusion D m hm) :=
  Over.mono_of_mono_left _
local instance invariantKernelReductionWholeInclusionHom : IsMonHom (L.identityRightInvariantKernelInclusion D m hm) :=
  L.identityRightInvariantKernelInclusion_isMonHom D m hm
local instance invariantKernelReductionWholeInclusionClosed : IsClosedImmersion (L.identityRightInvariantKernelInclusion D m hm).left :=
  L.identityRightInvariantKernelInclusion_closed D m hm
local instance invariantKernelReductionJGroup : GrpObj (L.reducedKernelIdentityIntersection D m hm) :=
  L.reducedKernelIdentityIntersectionGroup D m hm
local instance invariantKernelReductionJHom : IsMonHom (L.reducedKernelIdentityIntersectionToIdentity D m hm) :=
  L.reducedKernelIdentityIntersectionToIdentity_isMonHom D m hm

/-- Derived reducedness supplies the test hypothesis internally. -/
def identityRightInvariantReducedKernelToIntersection :
    L.identityRightInvariantReducedKernelObject D m hm ⟶ L.reducedKernelIdentityIntersection D m hm :=
  Classical.choose (L.identityRightInvariantKernel_reduced_test_lift D m hm _
    (L.identityRightInvariantReducedKernelInclusion D m hm))
theorem identityRightInvariantReducedKernelToIntersection_triangle :
    L.identityRightInvariantReducedKernelToIntersection D m hm ≫
      L.reducedKernelIdentityIntersectionToIdentity D m hm =
    L.identityRightInvariantReducedKernelInclusion D m hm ≫ L.identityRightInvariantKernelInclusion D m hm :=
  (Classical.choose_spec (L.identityRightInvariantKernel_reduced_test_lift D m hm _
    (L.identityRightInvariantReducedKernelInclusion D m hm))).1

local instance invariantKernelReductionJClosed : IsClosedImmersion (L.reducedKernelIdentityIntersectionToIdentity D m hm).left := by
  letI := L.identityKernelInclusion_closed D m
  letI := L.reducedKernelIdentityIntersectionInclusion_closed D m hm
  letI := L.residualReducedKernelSourceInclusion_closed D m hm
  have he : (L.reducedKernelIdentityIntersectionToIdentity D m hm).left ≫
      (L.identityKernelInclusion D m).left =
      (L.reducedKernelIdentityIntersectionInclusion D m hm).left ≫
        (L.residualReducedKernelSourceInclusion D m hm).left :=
    congrArg (fun q => q.left) (L.reducedKernelIdentityIntersection_triangle D m hm)
  haveI : IsClosedImmersion ((L.reducedKernelIdentityIntersectionToIdentity D m hm).left ≫
      (L.identityKernelInclusion D m).left) := by rw [he]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (L.reducedKernelIdentityIntersectionToIdentity D m hm).left (L.identityKernelInclusion D m).left
local instance invariantKernelReductionJMono : Mono (L.reducedKernelIdentityIntersectionToIdentity D m hm) :=
  Over.mono_of_mono_left _

theorem identityRightInvariantReducedKernelToIntersection_isMonHom :
    IsMonHom (L.identityRightInvariantReducedKernelToIntersection D m hm) := by
  let p := L.identityRightInvariantReducedKernelInclusion D m hm ≫ L.identityRightInvariantKernelInclusion D m hm
  letI : IsMonHom p := CategoryTheory.instIsMonHomComp _ _
  exact GroupSchemeKernel.factor_isMonHom _ p _
    (L.identityRightInvariantReducedKernelToIntersection_triangle D m hm)
theorem identityRightInvariantReducedKernelToIntersection_closed :
    IsClosedImmersion (L.identityRightInvariantReducedKernelToIntersection D m hm).left := by
  have he : (L.identityRightInvariantReducedKernelToIntersection D m hm).left ≫
      (L.reducedKernelIdentityIntersectionToIdentity D m hm).left =
      (L.identityRightInvariantReducedKernelInclusion D m hm).left ≫
        (L.identityRightInvariantKernelInclusion D m hm).left :=
    congrArg (fun q => q.left) (L.identityRightInvariantReducedKernelToIntersection_triangle D m hm)
  haveI : IsClosedImmersion ((L.identityRightInvariantReducedKernelToIntersection D m hm).left ≫
      (L.reducedKernelIdentityIntersectionToIdentity D m hm).left) := by rw [he]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (L.identityRightInvariantReducedKernelToIntersection D m hm).left
    (L.reducedKernelIdentityIntersectionToIdentity D m hm).left

local instance invariantKernelReductionU0Group : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance invariantKernelReductionU0Reduced : IsReduced (L.reducedKernelIdentityObject D m hm).left :=
  L.reducedKernelIdentity_reduced D m hm
local instance invariantKernelReductionU0Hom : IsMonHom (L.reducedKernelIdentityToInvariantKernel D m hm) :=
  L.reducedKernelIdentityToInvariantKernel_isMonHom D m hm

/-- U⁰ reducedness constructs its lift to the reduced pi-kernel. -/
def reducedKernelIdentityToInvariantReducedKernel : L.reducedKernelIdentityObject D m hm ⟶
    L.identityRightInvariantReducedKernelObject D m hm :=
  Classical.choose ((AffineGroupReduction.pointHom_bijective (L.identityRightInvariantKernelObject D m hm) _).2
    (L.reducedKernelIdentityToInvariantKernel D m hm))
theorem reducedKernelIdentityToInvariantReducedKernel_triangle :
    L.reducedKernelIdentityToInvariantReducedKernel D m hm ≫
      L.identityRightInvariantReducedKernelInclusion D m hm = L.reducedKernelIdentityToInvariantKernel D m hm :=
  Classical.choose_spec ((AffineGroupReduction.pointHom_bijective (L.identityRightInvariantKernelObject D m hm) _).2
    (L.reducedKernelIdentityToInvariantKernel D m hm))
theorem reducedKernelIdentityToInvariantReducedKernel_isMonHom :
    IsMonHom (L.reducedKernelIdentityToInvariantReducedKernel D m hm) :=
  GroupSchemeKernel.factor_isMonHom _ _ _ (L.reducedKernelIdentityToInvariantReducedKernel_triangle D m hm)
theorem reducedKernelIdentityToInvariantReducedKernel_closed :
    IsClosedImmersion (L.reducedKernelIdentityToInvariantReducedKernel D m hm).left := by
  letI := L.reducedKernelIdentityToInvariantKernel_closed D m hm
  have he : (L.reducedKernelIdentityToInvariantReducedKernel D m hm).left ≫
      (L.identityRightInvariantReducedKernelInclusion D m hm).left =
      (L.reducedKernelIdentityToInvariantKernel D m hm).left :=
    congrArg (fun q => q.left) (L.reducedKernelIdentityToInvariantReducedKernel_triangle D m hm)
  haveI : IsClosedImmersion ((L.reducedKernelIdentityToInvariantReducedKernel D m hm).left ≫
      (L.identityRightInvariantReducedKernelInclusion D m hm).left) := by rw [he]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (L.reducedKernelIdentityToInvariantReducedKernel D m hm).left
    (L.identityRightInvariantReducedKernelInclusion D m hm).left

/-- The complete comparison chain retains the same prior positive U⁰-to-J map. -/
theorem reducedKernelIdentityToInvariantReducedKernel_intersection :
    L.reducedKernelIdentityToInvariantReducedKernel D m hm ≫
      L.identityRightInvariantReducedKernelToIntersection D m hm = L.reducedKernelIdentityToIntersection D m hm := by
  apply (cancel_mono (L.reducedKernelIdentityIntersectionToIdentity D m hm)).mp
  rw [Category.assoc, L.identityRightInvariantReducedKernelToIntersection_triangle,
    ← Category.assoc, L.reducedKernelIdentityToInvariantReducedKernel_triangle,
    L.reducedKernelIdentityToInvariantKernel_triangle, L.reducedKernelIdentityToIntersection_snd]

/-- The closed inclusion in same J restricts its residue field embedding. -/
theorem identityRightInvariantReducedKernel_unitriangular :
    Unitriangular.HasClosedGroupEmbedding (L.identityRightInvariantReducedKernelObject D m hm) := by
  obtain ⟨N, f, hf, hg⟩ := L.reducedKernelIdentityIntersection_unitriangular D m hm
  letI := Unitriangular.groupObject κ N
  letI := hg
  letI := hf
  letI := L.identityRightInvariantReducedKernelToIntersection_isMonHom D m hm
  letI := L.identityRightInvariantReducedKernelToIntersection_closed D m hm
  refine ⟨N, L.identityRightInvariantReducedKernelToIntersection D m hm ≫ f, ?_,
    CategoryTheory.instIsMonHomComp _ _⟩
  change IsClosedImmersion (_ ≫ _)
  infer_instance

/-- Reduced pi-kernel is universally rationally unipotent; connectedness is not asserted. -/
theorem identityRightInvariantReducedKernel_unipotent :
    SchemeLinear.IsUnipotent (L.identityRightInvariantReducedKernelObject D m hm) :=
  SchemeLinear.unipotent_of_unitriangular _ (L.identityRightInvariantReducedKernel_unitriangular D m hm)

end LocalDensityMass.BasedLattice
