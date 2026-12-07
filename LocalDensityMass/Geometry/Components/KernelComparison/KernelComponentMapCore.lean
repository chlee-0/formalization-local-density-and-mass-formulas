import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityIntersection
import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentUniversal

/-! The same component group arrow is constructed by the retained
finite-etale quotient. Its triangle and group laws are retained.
The intersection-dependent injectivity theorem is kept in a separate module. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentKernelMap
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {E P H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj P] [GrpObj H]

/-- Flat-surjective source covers descend the trivial-kernel equation.
No arbitrary-test surjectivity of the projection is assumed. -/
theorem mono_of_source_kernel (π : E ⟶ P) [IsMonHom π]
    (a : P ⟶ H) [IsMonHom a] (hf : Flat π.left) (hs : Surjective π.left)
    (hker : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E),
      p ≫ (π ≫ a) = 1 → p ≫ π = 1) : Mono a := by
  have hk (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ P)
      (hp : p ≫ a = 1) : p = 1 := by
    let s := GroupKernelPair.coverMap π p
    let g := GroupKernelPair.coverLift π p
    letI : Flat s.left := MorphismProperty.of_isPullback (P := @Flat)
      (GroupKernelPair.cover_isPullback π p) hf
    letI : Surjective s.left := MorphismProperty.of_isPullback (P := @Surjective)
      (GroupKernelPair.cover_isPullback π p) hs
    letI : Epi s.left := AlgebraicGeometry.Flat.epi_of_flat_of_surjective s.left
    letI : Epi s := Over.epi_of_epi_left s
    have hg : g ≫ π = 1 := hker _ g (by
      rw [← Category.assoc,GroupKernelPair.cover_triangle,Category.assoc,hp,MonObj.comp_one])
    apply (cancel_epi s).mp
    rw [MonObj.comp_one,← GroupKernelPair.cover_triangle,hg]
  refine ⟨fun {X} p q h => ?_⟩
  apply inv_mul_eq_one.mp
  apply hk
  change GroupSchemeKernel.pointHom a X (p⁻¹*q) = 1
  rw [map_mul,map_inv]
  change (p ≫ a)⁻¹ * (q ≫ a) = 1
  rw [h,inv_mul_cancel]

end LocalDensityMass.ComponentKernelMap
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance componentInjectionUGroup : GrpObj (L.residualReducedKernelObject D m hm) := L.residualReducedKernelGroup D m hm
local instance componentInjectionU0Group : GrpObj (L.reducedKernelIdentityObject D m hm) := L.reducedKernelIdentityGroup D m hm
local instance componentInjectionJGroup : GrpObj (L.reducedKernelIdentityIntersection D m hm) := L.reducedKernelIdentityIntersectionGroup D m hm
local instance componentInjectionTargetGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm
local instance componentInjectionAmbientGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance componentInjectionAmbientAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) := L.componentTargetGroup D m
local instance componentInjectionAmbientFinite : Module.Finite κ (L.invariantComponentAlgebra D m) := (L.invariantComponentAlgebra_finiteEtale D m).1
local instance componentInjectionAmbientEtale : Algebra.Etale κ (L.invariantComponentAlgebra D m) := (L.invariantComponentAlgebra_finiteEtale D m).2
local instance componentInjectionProjectionHom : IsMonHom (L.reducedKernelComponentProjection D m hm) := L.reducedKernelComponentProjection_isMonHom D m hm
local instance componentInjectionSourceRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance componentInjectionSourceAlgebra : Algebra κ (L.componentResidueRing D m) := L.componentResidueRingAlgebra D m
local instance componentInjectionSourceGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance componentInjectionSourceAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
local instance componentInjectionAmbientHom : IsMonHom (L.reducedKernelAmbientComponentMap D m hm) := by
  letI := L.componentResidueGroupObject D m
  letI := L.residualReducedKernelSourceInclusion_isMonHom D m hm
  letI : IsMonHom (L.identityPi D m) := L.residueComponentGroupMap_isMonHom D m
  exact CategoryTheory.instIsMonHomComp _ _
local instance componentInjectionUAffine : IsAffine (L.residualReducedKernelObject D m hm).left := (L.residualReducedKernel_geometry D m hm).1
local instance componentInjectionUFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom := (L.residualReducedKernel_geometry D m hm).2.1

/-- Coordinates give Flat on the same component projection. -/
theorem reducedKernelComponentProjection_flat :
    Flat (L.reducedKernelComponentProjection D m hm).left := by
  change Flat ((ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom.left ≫
    Spec.map (CommRingCat.ofHom (ComponentGalois.descendedCoordinates (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm)).toRingHom))
  haveI : Flat (Spec.map (CommRingCat.ofHom (ComponentGalois.descendedCoordinates (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm)).toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (ComponentGalois.descendedCoordinates_flat _)
  infer_instance

/-- Same finite-etale component factor, with the universal formulation's
group installed explicitly. Both group structures unfold to same U. -/
private theorem componentInjectionFactorExists :
    ∃! a : L.reducedKernelComponentInvariantScheme D m hm ⟶ L.componentTargetObject D m,
      L.reducedKernelComponentProjection D m hm ≫ a =
        L.reducedKernelAmbientComponentMap D m hm ∧ IsMonHom a := by
  letI : GrpObj (L.residualReducedKernelObject D m hm) := L.universalReducedGroup D m hm
  let f : L.residualReducedKernelObject D m hm ⟶
      AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m) :=
    L.reducedKernelAmbientComponentMap D m hm
  letI : IsMonHom f := L.componentInjectionAmbientHom D m hm
  exact L.reducedKernelComponentAffine_group_existsUnique
    (T := L.invariantComponentAlgebra D m) D m hm f

/-- Residue field component group map, constructed by the retained
universal finite-etale quotient of same U. -/
def reducedKernelComponentsToAmbient :
    L.reducedKernelComponentInvariantScheme D m hm ⟶ L.componentTargetObject D m :=
  Classical.choose (L.componentInjectionFactorExists D m hm)

theorem reducedKernelComponentsToAmbient_triangle :
    L.reducedKernelComponentProjection D m hm ≫ L.reducedKernelComponentsToAmbient D m hm =
      L.reducedKernelAmbientComponentMap D m hm :=
  (Classical.choose_spec (L.componentInjectionFactorExists D m hm)).1.1

theorem reducedKernelComponentsToAmbient_isMonHom :
    IsMonHom (L.reducedKernelComponentsToAmbient D m hm) :=
  (Classical.choose_spec (L.componentInjectionFactorExists D m hm)).1.2

local instance componentInjectionMapHom : IsMonHom (L.reducedKernelComponentsToAmbient D m hm) := L.reducedKernelComponentsToAmbient_isMonHom D m hm

/-- Every scheme test has the injective component group map. -/
def reducedKernelComponentPointsToAmbient
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.reducedKernelComponentInvariantScheme D m hm) →*
      (X ⟶ L.componentTargetObject D m) :=
  GroupSchemeKernel.pointHom (L.reducedKernelComponentsToAmbient D m hm) X

theorem reducedKernelComponentPointsToAmbient_source
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.residualReducedKernelObject D m hm) :
    L.reducedKernelComponentPointsToAmbient D m hm X
      (p ≫ L.reducedKernelComponentProjection D m hm) =
        p ≫ L.reducedKernelAmbientComponentMap D m hm := by
  change (p ≫ _) ≫ _ = p ≫ _
  rw [Category.assoc,L.reducedKernelComponentsToAmbient_triangle]

theorem reducedKernelComponentPointsToAmbient_natural
    {X Y : Over (NaiveOrthogonal.Base (A := κ))} (s : Y ⟶ X)
    (p : X ⟶ L.reducedKernelComponentInvariantScheme D m hm) :
    L.reducedKernelComponentPointsToAmbient D m hm Y (s ≫ p) =
      s ≫ L.reducedKernelComponentPointsToAmbient D m hm X p := by
  change (s ≫ p) ≫ _ = s ≫ (p ≫ _)
  exact Category.assoc _ _ _

end LocalDensityMass.BasedLattice
