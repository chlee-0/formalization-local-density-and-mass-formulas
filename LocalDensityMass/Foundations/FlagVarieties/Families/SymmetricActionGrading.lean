import LocalDensityMass.Foundations.Representations.ProjectiveSymmetricActionGrading
import LocalDensityMass.Foundations.FlagVarieties.Families.SymmetricAction

/-! All-degree preservation on same true Q_K/Chevalley scalar action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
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
local instance borelSymmetricActionGradingCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelSymmetricActionGradingCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelSymmetricActionGradingCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelSymmetricActionGradingFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelSymmetricActionGradingFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelSymmetricActionGradingFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]



/-- Same pullback preserves and reflects every base-changed degree. -/
theorem quotientFieldBorelSymmetricAction_degree
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : ℕ)
    (x : NaiveOrthogonal.globalRing X ⊗[K] SymmetricAlgebra K
      (Module.Dual K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    L.quotientFieldBorelSymmetricAction D m hm K X p x ∈
      RepresentationProjectiveCharts.symmetricScalarDegree (k := K)
        (V := L.quotientFieldBorelLineIndex D m hm K → K) (NaiveOrthogonal.globalRing X) d ↔
    x ∈ RepresentationProjectiveCharts.symmetricScalarDegree (k := K)
      (V := L.quotientFieldBorelLineIndex D m hm K → K) (NaiveOrthogonal.globalRing X) d :=
  RepresentationProjectiveCharts.symmetricSchemeEquiv_degree_iff _ _ _ X p d x

/-- The group action has exact whole image on every degree. -/
theorem quotientFieldBorelSymmetricGroupAction_degree_map
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : ℕ) :
    Submodule.map (L.quotientFieldBorelSymmetricGroupAction D m hm K X p).toLinearMap
      (RepresentationProjectiveCharts.symmetricScalarDegree (k := K)
        (V := L.quotientFieldBorelLineIndex D m hm K → K) (NaiveOrthogonal.globalRing X) d) =
    RepresentationProjectiveCharts.symmetricScalarDegree (k := K)
      (V := L.quotientFieldBorelLineIndex D m hm K → K) (NaiveOrthogonal.globalRing X) d :=
  RepresentationProjectiveCharts.symmetricMatrixEquiv_degree_map _ _ d

/-- Every intrinsic numerator remains in its degree after the action. -/
theorem quotientFieldBorelSymmetricGroupAction_numerator_degree
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) {d : ℕ}
    (x : SymmetricAlgebra K (Module.Dual K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (hx : x ∈ RepresentationProjectiveCharts.symmetricDegree (k := K) d)
    (a : NaiveOrthogonal.globalRing X) :
    L.quotientFieldBorelSymmetricGroupAction D m hm K X p (a ⊗ₜ[K] x) ∈
      RepresentationProjectiveCharts.symmetricScalarDegree (k := K)
        (V := L.quotientFieldBorelLineIndex D m hm K → K) (NaiveOrthogonal.globalRing X) d := by
  apply (RepresentationProjectiveCharts.symmetricSchemeAction_degree_iff
    (L.quotientFieldBorelLineBasis D m hm K) _
    (L.quotientFieldBorelLineRepresentation D m hm K) X p d _).mpr
  exact RepresentationProjectiveCharts.symmetricScalarDegree_tmul _ hx a

end LocalDensityMass.BasedLattice
