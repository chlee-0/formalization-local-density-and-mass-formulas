import LocalDensityMass.Foundations.Representations.ProjectiveConeAction
import LocalDensityMass.Foundations.FlagVarieties.Families.SymmetricActionGrading

/-! True Q_K regular action on the same affine cone.
The Away/Proj and semisimplicity gates are unchanged. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance borelConeActionCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelConeActionCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelConeActionCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelConeActionFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelConeActionFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelConeActionFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]



/-- The cone of the Chevalley representation. -/
abbrev quotientFieldBorelCone :=
  RepresentationProjectiveCharts.symmetricCone (k := K)
    (V := L.quotientFieldBorelLineIndex D m hm K → K)

/-- Regular action, with no supplied action or coaction certificate. -/
def quotientFieldBorelConeAction :
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) ⊗
        L.quotientFieldBorelCone D m hm K ⟶ L.quotientFieldBorelCone D m hm K :=
  RepresentationProjectiveCharts.coneAction
    (L.quotientFieldBorelLineBasis D m hm K) _
    (L.quotientFieldBorelLineRepresentation D m hm K)

/-- The whole-scheme unit diagram. -/
theorem quotientFieldBorelConeAction_unit :
    lift (1 : L.quotientFieldBorelCone D m hm K ⟶ _) (𝟙 _) ≫
      L.quotientFieldBorelConeAction D m hm K = 𝟙 _ :=
  RepresentationProjectiveCharts.coneAction_unit _ _ _

/-- Associativity for every scheme test, including nonaffine and nonreduced tests. -/
theorem quotientFieldBorelConeAction_associative
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p s : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (q : X ⟶ L.quotientFieldBorelCone D m hm K) :
    lift (p*s) q ≫ L.quotientFieldBorelConeAction D m hm K =
      lift p (lift s q ≫ L.quotientFieldBorelConeAction D m hm K) ≫
        L.quotientFieldBorelConeAction D m hm K :=
  RepresentationProjectiveCharts.coneAction_associative _ _ _ p s q

/-- Both inverse-action equations on every scheme. -/
theorem quotientFieldBorelConeAction_inverse
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (q : X ⟶ L.quotientFieldBorelCone D m hm K) :
    (lift p (lift p⁻¹ q ≫ L.quotientFieldBorelConeAction D m hm K) ≫
      L.quotientFieldBorelConeAction D m hm K = q) ∧
    (lift p⁻¹ (lift p q ≫ L.quotientFieldBorelConeAction D m hm K) ≫
      L.quotientFieldBorelConeAction D m hm K = q) :=
  RepresentationProjectiveCharts.coneAction_inverse _ _ _ p q

/-- Every symmetric numerator retains the scalar pullback. -/
theorem quotientFieldBorelConeAction_numerator
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (q : X ⟶ L.quotientFieldBorelCone D m hm K)
    (x : SymmetricAlgebra K (Module.Dual K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    NaiveOrthogonal.affineOverHomEquiv _ X
      (lift p q ≫ L.quotientFieldBorelConeAction D m hm K) x =
      RepresentationProjectiveCharts.scalarSymmetricEvaluation
        (L.quotientFieldBorelLineBasis D m hm K)
        (RepresentationProjectiveCharts.coneCoordinates (L.quotientFieldBorelLineBasis D m hm K) q)
        (L.quotientFieldBorelSymmetricAction D m hm K X p (1 ⊗ₜ[K] x)) :=
  RepresentationProjectiveCharts.coneAction_scalar_pullback _ _ _ p q x

/-- Cone orbit of the same nonzero Chevalley vector. -/
def quotientFieldBorelConeOrbit :=
  RepresentationProjectiveCharts.coneOrbit
    (L.quotientFieldBorelLineBasis D m hm K) _
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K)

/-- Entire polynomial orbit factors through the same symmetric cone. -/
theorem quotientFieldBorelConeOrbit_triangle :
    L.quotientFieldBorelConeOrbit D m hm K =
      RepresentationOrbit.morphism _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K)
        (L.quotientFieldBorelProjectiveVector D m hm K) ≫
          AffineEtaleReduction.affineMap
            (RepresentationProjectiveCharts.dualSymmetricEquiv
              (L.quotientFieldBorelLineBasis D m hm K)).toAlgHom :=
  RepresentationProjectiveCharts.coneOrbit_triangle _ _ _ _

end LocalDensityMass.BasedLattice
