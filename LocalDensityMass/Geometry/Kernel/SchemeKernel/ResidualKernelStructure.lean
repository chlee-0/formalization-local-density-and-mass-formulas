import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelFinitePoints
import LocalDensityMass.Foundations.FiniteGroups.FiniteFieldPointSupport

/-! Same reduced phi kernel is normal on all scheme tests through its universal conjugation factor; finite-field supports give finite order. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CartesianMonoidalCategory
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance residualKernelStructureSourceGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance residualKernelStructureTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance residualKernelStructureReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance residualKernelStructureReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance residualKernelStructureReducedFiniteType :
    LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- The universal source-U conjugation morphism factors through U;
this preserves the source multiplication/inverse and both projections. -/
theorem residualReducedKernel_conjugation_factor :
    ∃ c : L.componentResidueObject D m ⊗ L.residualReducedKernelObject D m hm ⟶
      L.residualReducedKernelObject D m hm,
      c ≫ L.residualReducedKernelSourceInclusion D m hm =
        fst _ _ * (snd _ _ ≫ L.residualReducedKernelSourceInclusion D m hm) * (fst _ _)⁻¹ := by
  let G := L.componentResidueObject D m
  let U := L.residualReducedKernelObject D m hm
  let T := G ⊗ U
  letI : IsAffine G.left := (L.componentResidue_geometry D m).1
  letI : IsReduced U.left := (L.residualReducedKernel_geometry D m hm).2.2
  letI : _root_.IsReduced (L.componentResidueRing D m) := L.componentResidueRing_reduced D m hm
  letI : IsReduced G.left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (L.componentResidueRing D m))))
  letI : IsReduced T.left := FiniteReducedProduct.binary_reduced κ G U
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing T) := inferInstance
  let u : T ⟶ G := snd G U ≫ L.residualReducedKernelSourceInclusion D m hm
  have hu : u ∈ (L.residualProductPointHom D m hm T).ker := by
    change (snd G U ≫ (L.residualReducedKernelInclusion D m hm ≫
      L.residualKernelInclusion D m hm)) ≫ L.residualProductMap D m hm = 1
    letI := L.residualProductMap_isMonHom D m hm
    rw [Category.assoc,Category.assoc,L.residualKernelInclusion_identity,MonObj.comp_one,MonObj.comp_one]
  let z := fst G U * u * (fst G U)⁻¹
  have hz : z ∈ (L.residualProductPointHom D m hm T).ker :=
    (L.residualKernelPoints_normal D m hm T).conj_mem u hu (fst G U)
  let e := L.residualReducedKernelPointsMulEquiv D m hm T
  let c := e.symm ⟨z,hz⟩
  refine ⟨c,?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  rw [L.residualReducedKernelPointsMulEquiv_apply] at h
  exact h

/-- U point image is normal even for nonreduced/nonaffine scheme tests;
no reduction/smoothness of their global sections is assumed. -/
theorem residualReducedKernelSourcePointHom_range_normal
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (L.residualReducedKernelSourcePointHom D m hm X).range.Normal := by
  constructor
  intro u hu g
  obtain ⟨q,hq⟩ := hu
  obtain ⟨c,hc⟩ := L.residualReducedKernel_conjugation_factor D m hm
  let G := L.componentResidueObject D m
  let U := L.residualReducedKernelObject D m hm
  let v : X ⟶ G ⊗ U := lift g q
  let τ : (G ⊗ U ⟶ G) →* (X ⟶ G) :=
    { toFun p := v ≫ p
      map_one' := MonObj.comp_one _
      map_mul' _ _ := MonObj.comp_mul _ _ _ }
  have h := congrArg τ hc
  rw [τ.map_mul,τ.map_mul,τ.map_inv] at h
  have hf : τ (fst G U) = g := by
    exact lift_fst g q
  have hs : τ (snd G U ≫ L.residualReducedKernelSourceInclusion D m hm) = u := by
    change v ≫ (snd G U ≫ L.residualReducedKernelSourceInclusion D m hm) = u
    rw [← Category.assoc,lift_snd]
    exact hq
  rw [hf,hs] at h
  refine ⟨v ≫ c,?_⟩
  change (v ≫ c) ≫ L.residualReducedKernelSourceInclusion D m hm = _
  rw [Category.assoc]
  exact h


end LocalDensityMass.BasedLattice
