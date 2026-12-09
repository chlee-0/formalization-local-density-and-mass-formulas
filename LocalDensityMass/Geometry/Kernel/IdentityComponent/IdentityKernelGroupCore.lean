import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelBaseChangeCore
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroupMorphism

/-! All-scheme group kernel represented by the same quotient.
Inclusion and all test group laws are derived internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance kernelGroupRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelGroupRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance kernelGroupResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelGroupResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance kernelGroupInvariantGroup : GrpObj
    (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance kernelGroupResidueGroup : GrpObj
    (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance kernelGroupQuotientCommRing : CommRing (L.identityKernelRing D m) := inferInstance
local instance kernelGroupQuotientAlgebra : Algebra κ (L.identityKernelRing D m) := inferInstance
local instance kernelGroupQuotientModule : Module κ (L.identityKernelRing D m) := Algebra.toModule
local instance kernelGroupOldDecidable : DecidableEq (L.geometricComponents D m) := Classical.decEq _

/-- Source Pi on all scheme test groups, with both group laws retained. -/
def identityPiTestHom (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.componentResidueObject D m) →*
      (X ⟶ L.componentTargetObject D m) := by
  letI : IsMonHom (L.identityPi D m) := L.residueComponentGroupMap_isMonHom D m
  exact { toFun p := p ≫ L.identityPi D m
          map_one' := MonObj.one_comp _
          map_mul' p q := MonObj.mul_comp p q _ }

local instance kernelGroupSourcePoints (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Group (X ⟶ L.componentResidueObject D m) := inferInstance
local instance kernelGroupTargetPoints (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Group (X ⟶ L.componentTargetObject D m) := inferInstance
local instance kernelGroupKernelPoints (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Group (L.identityPiTestHom D m X).ker := Subgroup.toGroup _

local instance kernelGroupKernelMulOne (X : Over (NaiveOrthogonal.Base (A := κ))) :
    MulOne (L.identityPiTestHom D m X).ker := (kernelGroupKernelPoints L D m X).toMulOne
local instance kernelGroupKernelMulOneClass (X : Over (NaiveOrthogonal.Base (A := κ))) :
    MulOneClass (L.identityPiTestHom D m X).ker := (kernelGroupKernelPoints L D m X).toMulOneClass

/-- Same quotient inclusion lands in the group identity fibre as a whole scheme map. -/
theorem identityKernelInclusion_identity :
    L.identityKernelInclusion D m ≫ L.identityPi D m = 1 := by
  apply (L.identityKernel_point_iff D m (L.identityKernelInclusion D m)).mpr
  change AffineEtaleReduction.coordinates (L.componentResidueRing D m)
    (AffineEtaleReduction.affineMap (L.identityKernelQuotient D m)) _ = 0
  rw [AffineEtaleReduction.coordinates_affineMap]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Group-valued kernel presheaf of the Pi morphism. -/
def identityKernelPointPresheaf : (Over (NaiveOrthogonal.Base (A := κ)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (L.identityPiTestHom D m X.unop).ker
  map f := GrpCat.ofHom {
    toFun p := ⟨f.unop ≫ p.val, by
      change (f.unop ≫ p.val) ≫ L.identityPi D m = 1
      rw [Category.assoc, show p.val ≫ L.identityPi D m = 1 from p.property, MonObj.comp_one]⟩
    map_one' := Subtype.ext (MonObj.comp_one _)
    map_mul' p q := Subtype.ext (MonObj.comp_mul _ _ _) }
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    exact Subtype.ext (Category.id_comp _)
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    exact Subtype.ext (Category.assoc _ _ _)

/-- The same full quotient represents kernel groups on every scheme test. -/
def identityKernelRepresented : (L.identityKernelPointPresheaf D m ⋙ forget GrpCat).RepresentableBy
    (L.identityKernelObject D m) where
  homEquiv {X} := {
    toFun q := ⟨q ≫ L.identityKernelInclusion D m, by
      change (q ≫ L.identityKernelInclusion D m) ≫ L.identityPi D m = 1
      rw [Category.assoc, identityKernelInclusion_identity, MonObj.comp_one]⟩
    invFun p := Classical.choose (L.identityKernel_allScheme_factor D m X p.val p.property)
    left_inv q := by
      have hu := (Classical.choose_spec (L.identityKernel_allScheme_factor D m X
        (q ≫ L.identityKernelInclusion D m) (by
          exact (Category.assoc q (L.identityKernelInclusion D m) (L.identityPi D m)).trans
            ((congrArg (fun z => q ≫ z) (L.identityKernelInclusion_identity D m)).trans (MonObj.comp_one q))))).2 q rfl
      exact hu.symm
    right_inv p := Subtype.ext (Classical.choose_spec (L.identityKernel_allScheme_factor D m X p.val p.property)).1 }
  homEquiv_comp {X Y} f q := by
    apply Subtype.ext
    change (f ≫ q) ≫ L.identityKernelInclusion D m = f ≫ (q ≫ L.identityKernelInclusion D m)
    exact Category.assoc _ _ _

/-- Group scheme of the identity fibre, not a supplied kernel group hypothesis. -/
def identityKernelGroup : GrpObj (L.identityKernelObject D m) :=
  GrpObj.ofRepresentableBy _ (L.identityKernelPointPresheaf D m) (L.identityKernelRepresented D m)

local instance kernelGroupScheme : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m

/-- All-test group equivalence with the same Pi point kernel. -/
def identityKernelTestMulEquiv (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.identityKernelGroup D m
    (X ⟶ L.identityKernelObject D m) ≃* (L.identityPiTestHom D m X).ker := by
  letI := L.identityKernelGroup D m
  exact { toEquiv := (L.identityKernelRepresented D m).homEquiv
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (L.identityKernelPointPresheaf D m)
            (L.identityKernelRepresented D m)).hom.app (op X)).hom.map_mul }

/-- Inclusion point hom on every test, with whole unit/product values. -/
def identityKernelTestInclusion (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.identityKernelGroup D m
    (X ⟶ L.identityKernelObject D m) →*
      (X ⟶ L.componentResidueObject D m) := by
  letI := L.identityKernelGroup D m
  exact (L.identityPiTestHom D m X).ker.subtype.comp (L.identityKernelTestMulEquiv D m X).toMonoidHom

/-- All-test hom is literally postcomposition, retaining the same projection. -/
theorem identityKernelTestInclusion_apply (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.identityKernelObject D m) :
    L.identityKernelTestInclusion D m X p = p ≫ L.identityKernelInclusion D m := rfl

/-- Entire inclusion is a categorical group morphism. -/
theorem identityKernelInclusion_isMonHom :
    letI := L.identityKernelGroup D m
    IsMonHom (L.identityKernelInclusion D m) := by
  letI := L.identityKernelGroup D m
  constructor
  · rw [MonObj.one_eq_one, MonObj.one_eq_one]
    exact (L.identityKernelTestInclusion D m (𝟙_ _)).map_one
  · rw [MonObj.mul_eq_mul]
    have h := (L.identityKernelTestInclusion D m ((L.identityKernelObject D m) ⊗ (L.identityKernelObject D m))).map_mul
      (fst _ _) (snd _ _)
    change (fst _ _ * snd _ _) ≫ L.identityKernelInclusion D m = _ at h
    change (fst (L.identityKernelObject D m) (L.identityKernelObject D m) *
      snd (L.identityKernelObject D m) (L.identityKernelObject D m)) ≫
        L.identityKernelInclusion D m =
      (L.identityKernelInclusion D m ⊗ₘ L.identityKernelInclusion D m) ≫ μ
    rw [h]
    change (fst (L.identityKernelObject D m) (L.identityKernelObject D m) ≫
      L.identityKernelInclusion D m) *
      (snd (L.identityKernelObject D m) (L.identityKernelObject D m) ≫
        L.identityKernelInclusion D m) = _
    rw [MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]

/-- The same kernel group scheme structure morphism is actually Smooth. -/
theorem identityKernelProjection_smooth
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Smooth (L.identityKernelObject D m).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (L.identityKernel_smooth D m hm)

/-- True affine group kernel is smooth at every terminal stage and has connected geometric base change. -/
theorem identityKernelGroup_terminalGeometry
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Algebra.Smooth κ (L.identityKernelRing D m) ∧
      ConnectedSpace (PrimeSpectrum (AlgebraicClosure κ ⊗[κ] L.identityKernelRing D m)) :=
  ⟨L.identityKernel_smooth D m hm, L.identityKernel_geometricallyConnected D m⟩
end LocalDensityMass.BasedLattice
