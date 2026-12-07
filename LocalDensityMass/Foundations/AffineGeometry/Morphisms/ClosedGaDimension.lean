import LocalDensityMass.Foundations.Unipotence.AdditiveGroupDimension
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ClosedGaKernel
import LocalDensityMass.Foundations.FiniteGroups.FiniteFieldInvariantQuotient

/-! Exact dimension drop for a given closed normal Ga quotient.
Finite natural dimensions are obtained before cancellation; no kernel dimension
or finiteness certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.ClosedGa
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
local instance continuationGaGroup : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance continuationGaAffine : IsAffine (AdditiveGroupScheme.object κ).left := inferInstanceAs (IsAffine (Spec _))
variable {G : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G]
  [IsAffine G.left] [Smooth G.hom]
  (jGa : AdditiveGroupScheme.object κ ⟶ G) [IsMonHom jGa] [IsClosedImmersion jGa.left]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := κ)), (GroupSchemeKernel.pointHom jGa X).range.Normal)
local instance continuationFinite : LocallyOfFiniteType G.hom := inferInstance
local instance continuationQGroup : GrpObj (quotientObject jGa hN) := quotientGroup jGa hN
local instance continuationProjectionHom : IsMonHom (projection jGa hN) := projection_isMonHom jGa hN
local instance continuationQAffine : IsAffine (quotientObject jGa hN).left := inferInstanceAs (IsAffine (Spec _))

local instance dimensionGGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance dimensionQGroup : GrpObj ((quotientObject jGa hN)) :=
  (quotientGroup jGa hN)
local instance dimensionProjectionHom : IsMonHom ((projection jGa hN)) :=
  (projection_isMonHom jGa hN)
local instance dimensionGAffine : IsAffine (G).left :=
  inferInstance
local instance dimensionQAffine : IsAffine ((quotientObject jGa hN)).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance dimensionGSmooth : Smooth (G).hom :=
  (inferInstance : Smooth G.hom)
local instance dimensionGFiniteType : LocallyOfFiniteType (G).hom :=
  inferInstance

include hN

/-- Finite type and faithful flatness of the invariant inclusion. -/
theorem cokernel_finiteType_faithfullyFlat :
    Algebra.FiniteType κ (RightInvariantAffine.invariants jGa) ∧
      (RightInvariantAffine.invariants jGa).val.toRingHom.FaithfullyFlat :=
  FiniteFieldInvariantQuotient.finiteType_faithfullyFlat jGa hN

theorem cokernel_flat_surjective :
    Flat (projection jGa hN).left ∧ Surjective (projection jGa hN).left :=
  FiniteFieldInvariantQuotient.flat_surjective jGa hN

/-- Dimension one is transported to the entire kernel by the iso. -/
theorem cokernelKernel_dimension_one :
    topologicalKrullDim ((kernelObject jGa hN)).left = 1 := by
  let e := (cokernelKernelIso (jGa := jGa) (hN := hN))
  have he := e.hom.left.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom.left
  exact he.symm.trans (AdditiveGroupScheme.dimension_one κ)

/-- Finite dimensions of the given source and quotient differ by one. -/
theorem cokernel_nat_dimension_drop :
    ∃ g h : ℕ,
      topologicalKrullDim (G).left = (g : WithBot ENat) ∧
      topologicalKrullDim ((quotientObject jGa hN)).left = (h : WithBot ENat) ∧
      g = h + 1 ∧ h < g := by
  letI : LocallyOfFiniteType ((quotientObject jGa hN)).hom :=
    (FaithfulAffineEqualizer.geometry κ ((RightInvariantAffine.invariants jGa))
      ((cokernel_finiteType_faithfullyFlat (jGa := jGa) (hN := hN))).1).2
  obtain ⟨g,h,t,hg,hh,ht,hgt⟩ := GroupSchemeKernel.nat_dimensions
    ((projection jGa hN))
    ((cokernel_flat_surjective (jGa := jGa) (hN := hN))).1
  have ht' : (t : WithBot ENat) = 1 :=
    ht.symm.trans (cokernelKernel_dimension_one (jGa := jGa) (hN := hN))
  have ht1 : t = 1 := by exact_mod_cast ht'
  refine ⟨g,h,hg,hh,?_,?_⟩ <;> omega

/-- Exact dimension addition and strict decrease for the same quotient. -/
theorem cokernel_dimension_drop :
    topologicalKrullDim (G).left =
      topologicalKrullDim ((quotientObject jGa hN)).left + 1 ∧
    topologicalKrullDim ((quotientObject jGa hN)).left <
      topologicalKrullDim (G).left := by
  obtain ⟨g,h,hg,hh,hgt,hlt⟩ := cokernel_nat_dimension_drop (jGa := jGa) (hN := hN)
  rw [hg,hh]
  constructor
  · exact_mod_cast hgt
  · exact_mod_cast hlt

end LocalDensityMass.ClosedGa
