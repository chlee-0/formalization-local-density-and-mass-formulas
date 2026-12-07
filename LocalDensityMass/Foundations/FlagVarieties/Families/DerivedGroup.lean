import LocalDensityMass.Foundations.GroupSchemes.CommutatorClosureMinimality
import LocalDensityMass.Foundations.FlagVarieties.Families.WordClosure
import LocalDensityMass.Foundations.FlagVarieties.Families.Existence
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientKernelCentrality

/-! Closed normal Smooth connected commutator-generated group on the
same Borel word quotient. Full inputs are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj commutatorElement
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance wordGroupCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance wordGroupCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance wordGroupCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance wordGroupFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance wordGroupFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance wordGroupFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]


local instance wordGroupBorelFT : LocallyOfFiniteType (L.quotientFieldBorel D m hm K).object.hom := by
  rw [← (L.quotientFieldBorel D m hm K).inclusion.w]
  infer_instance


/-- Categorical group on the exact old quotient. -/
def quotientFieldBorelWordClosureGroup :
    GrpObj (L.quotientFieldBorelWordClosure D m hm K) :=
  CommutatorWords.closureGroup (L.quotientFieldBorel D m hm K).object
local instance wordGroup : GrpObj (L.quotientFieldBorelWordClosure D m hm K) :=
  L.quotientFieldBorelWordClosureGroup D m hm K

theorem quotientFieldBorelWordClosureInclusion_isMonHom :
    IsMonHom (L.quotientFieldBorelWordClosureInclusion D m hm K) :=
  CommutatorWords.closureInclusion_isMonHom _
local instance wordInclusion :
    IsMonHom (L.quotientFieldBorelWordClosureInclusion D m hm K) :=
  L.quotientFieldBorelWordClosureInclusion_isMonHom D m hm K

/-- Universal conjugation retains the entire same Borel parameter. -/
def quotientFieldBorelWordConjugation :
    (L.quotientFieldBorel D m hm K).object ⊗
      L.quotientFieldBorelWordClosure D m hm K ⟶
        L.quotientFieldBorelWordClosure D m hm K :=
  CommutatorWords.closureConjugation _

theorem quotientFieldBorelWordConjugation_triangle
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ (L.quotientFieldBorel D m hm K).object)
    (c : X ⟶ L.quotientFieldBorelWordClosure D m hm K) :
    (CartesianMonoidalCategory.lift g c ≫ L.quotientFieldBorelWordConjugation D m hm K) ≫
      L.quotientFieldBorelWordClosureInclusion D m hm K =
        g * (c ≫ L.quotientFieldBorelWordClosureInclusion D m hm K) * g⁻¹ :=
  CommutatorWords.closure_conjugation_allScheme _ X g c

theorem quotientFieldBorelWordClosure_normal_allScheme
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    (GroupSchemeKernel.pointHom (L.quotientFieldBorelWordClosureInclusion D m hm K) X).range.Normal :=
  CommutatorWords.closure_normal_allScheme _ X

/-- Smoothness and connectedness are derived on same quotient. -/
theorem quotientFieldBorelWordClosure_smooth_connected :
    Smooth (L.quotientFieldBorelWordClosure D m hm K).hom ∧
      ConnectedSpace (L.quotientFieldBorelWordClosure D m hm K).left :=
  ⟨CommutatorWords.closure_smooth _,CommutatorWords.closure_connected _⟩

def quotientFieldBorelWordCommutator
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (x y : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    X ⟶ L.quotientFieldBorelWordClosure D m hm K :=
  CommutatorWords.commutatorLift _ x y

theorem quotientFieldBorelWordCommutator_triangle
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (x y : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    L.quotientFieldBorelWordCommutator D m hm K x y ≫
      L.quotientFieldBorelWordClosureInclusion D m hm K = ⁅x,y⁆ :=
  CommutatorWords.commutatorLift_triangle _ x y

/-- Every closed subgroup containing the whole commutator map receives
an unique group factor from same quotient. -/
theorem quotientFieldBorelWordClosure_least
    {H : Over (NaiveOrthogonal.Base (A := K))} [GrpObj H]
    (j : H ⟶ (L.quotientFieldBorel D m hm K).object)
    [IsMonHom j] [IsClosedImmersion j.left]
    (h : (L.quotientFieldBorel D m hm K).object ⊗
      (L.quotientFieldBorel D m hm K).object ⟶ H)
    (hh : h ≫ j = GroupCommutatorFamily.commutator
      (L.quotientFieldBorel D m hm K).object) :
    ∃ f : L.quotientFieldBorelWordClosure D m hm K ⟶ H,
      IsMonHom f ∧ f ≫ j = L.quotientFieldBorelWordClosureInclusion D m hm K ∧
        ∀ f' : L.quotientFieldBorelWordClosure D m hm K ⟶ H,
          f' ≫ j = L.quotientFieldBorelWordClosureInclusion D m hm K → f' = f := by
  letI : IsAffine H.left := isAffine_of_isAffineHom j.left
  have hc : ∀ (X : Over (NaiveOrthogonal.Base (A := K)))
      (x y : X ⟶ (L.quotientFieldBorel D m hm K).object),
      ∃ z : X ⟶ H, z ≫ j = ⁅x,y⁆ := by
    intro X x y
    exact ⟨CartesianMonoidalCategory.lift x y ≫ h,by
      rw [Category.assoc,hh,GroupCommutatorFamily.commutator_lift]⟩
  exact ⟨CommutatorWords.minimalFactor _ j hc,CommutatorWords.minimalFactor_isMonHom _ j hc,
    CommutatorWords.minimalFactor_triangle _ j hc,CommutatorWords.minimalFactor_unique _ j hc⟩
end LocalDensityMass.BasedLattice
