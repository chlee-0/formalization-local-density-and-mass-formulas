import LocalDensityMass.Foundations.FlatDescent.SelfTensorGroup
import LocalDensityMass.Geometry.Kernel.SchemeKernel.KernelCoordinateFlags
import LocalDensityMass.Foundations.Unipotence.UnitriangularEmbeddingCriterionBasic
import LocalDensityMass.Foundations.HopfAlgebras.CoactionTriangularMatrices
import LocalDensityMass.Foundations.Unipotence.GeometricUnitriangularGroupFactor

/-! Residue field coaction flag/basis gives a CLOSED group
embedding of same U into the represented unitriangular group. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance kappaUnitriangularSourceGroupTail : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance kappaUnitriangularSourceAffineTail : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance kappaUnitriangularSourceFiniteTail : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance kappaUnitriangularCoordinateGroupTail : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm))) :=
  AffineCoordinateModel.coordinateGroup κ _
local instance kappaUnitriangularCoordinateFiniteTail : Algebra.FiniteType κ
    (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) :=
  AffineCoordinateModel.coordinateFinite κ _
local instance kappaUnitriangularSelfGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (κ ⊗[κ] NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm))) :=
  LeftTensorGroup.groupObject (k := κ) _ κ

/-- Residue field basis gives the both-array universal unitriangular data.
The self-tensor basis cancellation is explicit, not a field descent shortcut. -/
theorem reducedKernelUnitriangularData :
    ∃ N : ℕ, ∃ b : Basis (Fin N) κ (L.reducedKernelCoordinateSpace D m hm),
      Unitriangular.entries (AffineFiniteCoordinate.geometricGLPoint (k := κ)
        (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) κ (b.baseChange κ)).matrix ∧
      Unitriangular.entries (AffineFiniteCoordinate.geometricGLPoint (k := κ)
        (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) κ (b.baseChange κ)).inverse := by
  obtain ⟨N,b,hb⟩ := L.reducedKernelCoordinateCoaction_adapted_basis D m hm
  exact ⟨N,b,AffineFiniteCoordinate.coaction_self_tensor_entries (k := κ)
    (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) b hb⟩

/-- Same U has an residue field CLOSED group factor
with exact old universal GL square. No scalar closure, basis, entry, group
compatibility, surjectivity, embedding or unipotence certificate is supplied. -/
theorem reducedKernelUnitriangular_closed_group_factor :
    ∃ N : ℕ, ∃ b : Basis (Fin N) κ (L.reducedKernelCoordinateSpace D m hm),
      ∃ f : L.residualReducedKernelObject D m hm ⟶ Unitriangular.object κ N,
      IsClosedImmersion f.left ∧
      (letI := Unitriangular.groupObject κ N; IsMonHom f) ∧
      f ≫ Unitriangular.inclusion κ N =
        (ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom ≫
          (LeftTensorGroup.selfIso (k := κ)
            (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm))).hom ≫
          AffineEtaleReduction.affineMap (NaiveOrthogonal.lift 0
            (AffineFiniteCoordinate.geometricGLPoint (k := κ)
              (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) κ (b.baseChange κ))) := by
  obtain ⟨N,b,h⟩ := L.reducedKernelUnitriangularData D m hm
  let E := L.residualReducedKernelObject D m hm
  let R := NaiveOrthogonal.globalRing E
  let e := (ComponentAffine.globalIso E).trans (LeftTensorGroup.selfIso (k := κ) R)
  let f := AffineFiniteCoordinate.unitriangularMorphism (k := κ) R κ (b.baseChange κ) h
  letI := Unitriangular.groupObject κ N
  refine ⟨N,b,e.hom ≫ f,?_,?_,?_⟩
  · letI := AffineFiniteCoordinate.unitriangularMorphism_closed (k := κ) R κ (b.baseChange κ) h
    change IsClosedImmersion (_ ≫ _)
    infer_instance
  · letI : IsMonHom (ComponentAffine.globalIso E).hom := CategoryTheory.isMonHom_ofIso _
    letI := LeftTensorGroup.selfIso_isMonHom (k := κ) R
    letI : IsMonHom e.hom := CategoryTheory.instIsMonHomComp _ _
    letI := AffineFiniteCoordinate.unitriangularMorphism_isMonHom (k := κ) R κ (b.baseChange κ) h
    exact CategoryTheory.instIsMonHomComp _ _
  · rw [Category.assoc,AffineFiniteCoordinate.unitriangularMorphism_factor]
    rfl

/-- Residue field closed unitriangular subgroup criterion, constructed from
coaction/flag/basis/full equations and scheme group maps. -/
theorem reducedKernel_unitriangular :
    Unitriangular.HasClosedGroupEmbedding (L.residualReducedKernelObject D m hm) := by
  obtain ⟨N,b,f,hf,hg,he⟩ := L.reducedKernelUnitriangular_closed_group_factor D m hm
  exact ⟨N,f,hf,hg⟩

/-- Base-Smooth AND the base-closed unitriangular
group embedding criterion, without any geometric criterion as an input. -/
theorem reducedKernel_smooth_unitriangular :
    Smooth (L.residualReducedKernelObject D m hm).hom ∧
      Unitriangular.HasClosedGroupEmbedding (L.residualReducedKernelObject D m hm) :=
  ⟨L.residualReducedKernelProjection_smooth D m hm,L.reducedKernel_unitriangular D m hm⟩
end LocalDensityMass.BasedLattice
