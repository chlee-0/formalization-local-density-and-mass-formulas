import LocalDensityMass.Geometry.Kernel.Unipotence.UnipotentClosedEmbeddingBasic
import LocalDensityMass.Geometry.Residual.ResidualKappaUnitriangular
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnipotenceBasic

noncomputable section
open CategoryTheory AlgebraicGeometry Module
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
local instance identityUnipotenceUGroupUnitriangular : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance identityUnipotenceOwnGroupUnitriangular : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance identityUnipotenceOwnInclusionHomUnitriangular : IsMonHom (L.reducedKernelIdentityInclusion D m hm) :=
  L.reducedKernelIdentityInclusion_isMonHom D m hm
local instance identityUnipotenceUAffineUnitriangular : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance identityUnipotenceUFiniteUnitriangular : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

local instance identityUnipotenceOwnClosedUnitriangular : IsClosedImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_closed D m hm
local instance identityUnipotenceOwnMonoUnitriangular : Mono (L.reducedKernelIdentityInclusion D m hm) := Over.mono_of_mono_left _
local instance identityUnipotenceOwnAffineUnitriangular : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance identityUnipotenceOwnFiniteUnitriangular : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  have he : (L.reducedKernelIdentityInclusion D m hm).left ≫
      (L.residualReducedKernelObject D m hm).hom = (L.reducedKernelIdentityObject D m hm).hom :=
    (L.reducedKernelIdentityInclusion D m hm).w
  rw [← he]
  infer_instance
local instance identityUnipotenceUreducedUnitriangular : IsReduced (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).2.2
local instance identityUnipotenceOwnOpenUnitriangular : IsOpenImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_open D m hm

local instance identityUnitriangularCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) :=
  AffineCoordinateModel.coordinateGroup κ _
local instance identityUnitriangularCoordinateFinite : Algebra.FiniteType κ
    (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm)) :=
  AffineCoordinateModel.coordinateFinite κ _
local instance identityUnitriangularSelfGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ)
      (κ ⊗[κ] NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) :=
  LeftTensorGroup.groupObject (k := κ) _ κ

/-- Restrict the residue field closed unitriangular group embedding to U⁰. -/
theorem reducedKernelIdentity_unitriangular :
    Unitriangular.HasClosedGroupEmbedding (L.reducedKernelIdentityObject D m hm) := by
  obtain ⟨N,f,hf,hg⟩ := L.reducedKernel_unitriangular D m hm
  letI := Unitriangular.groupObject κ N
  letI := hg
  letI := hf
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  refine ⟨N,L.reducedKernelIdentityInclusion D m hm ≫ f,?_,CategoryTheory.instIsMonHomComp _ _⟩
  change IsClosedImmersion (_ ≫ _)
  infer_instance

/-- Residue field U-circ has a closed unitriangular group factor
with its entire coordinate triangle. Unipotence is derived for same U-circ. -/
theorem reducedKernelIdentityUnitriangular_closed_group_factor :
    ∃ N : ℕ, ∃ b : Basis (Fin N) κ
      (AffineCoordinateModel.space κ (L.reducedKernelIdentityObject D m hm)),
      ∃ f : L.reducedKernelIdentityObject D m hm ⟶ Unitriangular.object κ N,
      IsClosedImmersion f.left ∧
      (letI := Unitriangular.groupObject κ N; IsMonHom f) ∧
      f ≫ Unitriangular.inclusion κ N =
        (ComponentAffine.globalIso (L.reducedKernelIdentityObject D m hm)).hom ≫
          (LeftTensorGroup.selfIso (k := κ)
            (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))).hom ≫
          AffineEtaleReduction.affineMap (NaiveOrthogonal.lift 0
            (AffineFiniteCoordinate.geometricGLPoint (k := κ)
              (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm)) κ (b.baseChange κ))) :=
  SchemeLinear.unipotent_closed_group_factor κ (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

/-- Same identity quotient is Smooth and has its base field
closed unitriangular group embedding. No geometric embedding certificate is input. -/
theorem reducedKernelIdentity_smooth_unitriangular :
    Smooth (L.reducedKernelIdentityObject D m hm).hom ∧
      Unitriangular.HasClosedGroupEmbedding (L.reducedKernelIdentityObject D m hm) := by
  obtain ⟨N,b,f,hf,hg,_⟩ := L.reducedKernelIdentityUnitriangular_closed_group_factor D m hm
  exact ⟨L.reducedKernelIdentity_smooth D m hm,⟨N,f,hf,hg⟩⟩
end LocalDensityMass.BasedLattice
