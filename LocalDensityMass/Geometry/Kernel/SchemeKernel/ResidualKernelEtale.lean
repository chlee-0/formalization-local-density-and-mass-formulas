import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeGlobalCoordinates
import LocalDensityMass.Foundations.Smoothness.EtaleReductionGroupMaps
import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeGlobalFinite
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualReducedKernelGroup

/-! Finite-etale target maps of same full phi kernel and U are equivalent. Target finiteness/etaleness are geometric conditions;
no extension, component quotient, group-compatibility or exactness certificate. -/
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
local instance kernelEtaleFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance kernelEtaleReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance kernelEtaleFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance kernelEtaleFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2

local instance kernelEtaleSourceGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance kernelEtaleFullInclusionHom : IsMonHom (L.residualKernelInclusion D m hm) :=
  L.residualKernelInclusion_isMonHom D m hm
local instance kernelEtaleReducedSourceHom : IsMonHom (L.residualReducedKernelSourceInclusion D m hm) :=
  L.residualReducedKernelSourceInclusion_isMonHom D m hm

variable (T : Over (NaiveOrthogonal.Base (A := κ))) [IsFinite T.hom]
  (hT : ∀ {U : (Spec (CommRingCat.of κ)).Opens} (_ : IsAffineOpen U)
    {V : T.left.Opens} (_ : IsAffineOpen V) (e : V ≤ T.hom ⁻¹ᵁ U),
    (T.hom.appLE U V e).hom.Etale)

include hT

/-- Every map from U to a finite-etale scheme target extends
uniquely to same full ker(phi), over residue field. -/
theorem residualKernelFiniteEtale_extension
    (χ : L.residualReducedKernelObject D m hm ⟶ T) :
    ∃! f : L.residualKernelObject D m hm ⟶ T,
      L.residualReducedKernelInclusion D m hm ≫ f = χ := by
  letI : IsAffine T.left := ComponentAffine.finiteScheme_isAffine T
  letI : Algebra.Etale κ (NaiveOrthogonal.globalRing T) := ComponentAffine.scheme_globalEtale T hT
  obtain ⟨f,hf⟩ := (EtaleReduction.scheme_maps_bijective (L.residualKernelObject D m hm) T).surjective χ
  exact ⟨f,hf,fun g hg => EtaleReduction.scheme_hom_ext _ T g f (hg.trans hf.symm)⟩

/-- Every U -> finite-etale group scheme map extends uniquely
as a full-kernel group morphism; whole multiplication/unit are proved. -/
theorem residualKernelFiniteEtale_groupExtension [GrpObj T]
    (χ : L.residualReducedKernelObject D m hm ⟶ T) [IsMonHom χ] :
    ∃! f : L.residualKernelObject D m hm ⟶ T,
      L.residualReducedKernelInclusion D m hm ≫ f = χ ∧ IsMonHom f := by
  letI : IsAffine T.left := ComponentAffine.finiteScheme_isAffine T
  letI : Algebra.Etale κ (NaiveOrthogonal.globalRing T) := ComponentAffine.scheme_globalEtale T hT
  exact @EtaleReduction.groupMap_existsUnique κ _ _ (L.residualKernelObject D m hm)
    _ _ _ T _ _ _ χ ‹IsMonHom χ›

/-- The finite-etale extension preserves the whole old inclusion triangle into
same source: every group map restricts by those maps. -/
theorem residualKernelFiniteEtale_sourceTriangle [GrpObj T]
    (χ : L.componentResidueObject D m ⟶ T)
    (hχ : letI := L.componentResidueGroupObject D m; IsMonHom χ) :
    letI := L.componentResidueGroupObject D m
    ∃! f : L.residualKernelObject D m hm ⟶ T,
      L.residualReducedKernelInclusion D m hm ≫ f =
        L.residualReducedKernelSourceInclusion D m hm ≫ χ ∧ IsMonHom f := by
  letI := L.componentResidueGroupObject D m
  letI : IsMonHom χ := hχ
  letI := L.residualReducedKernelSourceInclusion_isMonHom D m hm
  exact L.residualKernelFiniteEtale_groupExtension D m hm T hT
    (L.residualReducedKernelSourceInclusion D m hm ≫ χ)

/-- The finite-etale group target Hom formulation agrees for same full kernel and U, with restriction as forward map. -/
def residualKernelFiniteEtaleGroupMapsEquiv [GrpObj T] :
    {f : L.residualKernelObject D m hm ⟶ T // IsMonHom f} ≃
      {χ : L.residualReducedKernelObject D m hm ⟶ T // IsMonHom χ} := by
  letI : IsAffine T.left := ComponentAffine.finiteScheme_isAffine T
  letI : Algebra.Etale κ (NaiveOrthogonal.globalRing T) := ComponentAffine.scheme_globalEtale T hT
  exact EtaleReduction.groupMapsEquiv (L.residualKernelObject D m hm) T

/-- The entire canonical extension square retains the OLD source
map, and not only its geometric point or component values. -/
theorem residualKernelFiniteEtale_canonicalSourceTriangle [GrpObj T]
    (χ : L.componentResidueObject D m ⟶ T) [IsMonHom χ] :
    ((L.residualKernelFiniteEtaleGroupMapsEquiv D m hm T hT).symm
      ⟨L.residualReducedKernelSourceInclusion D m hm ≫ χ,inferInstance⟩).val =
        L.residualKernelInclusion D m hm ≫ χ := by
  letI : IsAffine T.left := ComponentAffine.finiteScheme_isAffine T
  letI : Algebra.Etale κ (NaiveOrthogonal.globalRing T) := ComponentAffine.scheme_globalEtale T hT
  let e := L.residualKernelFiniteEtaleGroupMapsEquiv D m hm T hT
  apply EtaleReduction.scheme_hom_ext (L.residualKernelObject D m hm) T
  have h := congrArg Subtype.val (e.apply_symm_apply
    ⟨L.residualReducedKernelSourceInclusion D m hm ≫ χ,inferInstance⟩)
  change L.residualReducedKernelInclusion D m hm ≫
      (e.symm ⟨L.residualReducedKernelSourceInclusion D m hm ≫ χ,inferInstance⟩).val =
        L.residualReducedKernelSourceInclusion D m hm ≫ χ at h
  change L.residualReducedKernelInclusion D m hm ≫
      (e.symm ⟨L.residualReducedKernelSourceInclusion D m hm ≫ χ,inferInstance⟩).val =
        L.residualReducedKernelInclusion D m hm ≫ (L.residualKernelInclusion D m hm ≫ χ)
  rw [h]
  exact Category.assoc _ _ _

end LocalDensityMass.BasedLattice
