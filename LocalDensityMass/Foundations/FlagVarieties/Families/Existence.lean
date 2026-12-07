import LocalDensityMass.Foundations.FlagVarieties.AffineBorelExistence
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientKernelCentrality

/-! Maximal smooth connected solvable closed subgroup in same true Q_K.
Only full inputs and an algebraically closed receiving field;
no Borel,normal series or subgroup-existence certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance borelCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]

/-- Same true Q_K constructs its maximal connected solvable subgroup. -/
theorem quotientFieldBorel_exists :
    ∃ B : BorelSubgroup.Candidate
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)), BorelSubgroup.IsMaximal _ B :=
  BorelSubgroup.exists_maximal _

/-- A chosen subgroup object, with its closed group inclusion,
geometry and finite normal series. -/
def quotientFieldBorel : BorelSubgroup.Candidate
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :=
  Classical.choose (L.quotientFieldBorel_exists D m hm K)

theorem quotientFieldBorel_maximal : BorelSubgroup.IsMaximal _
    (L.quotientFieldBorel D m hm K) :=
  Classical.choose_spec (L.quotientFieldBorel_exists D m hm K)
/-- Every given closed commutative smooth connected subgroup of same
true Q_K lies in an Borel overgroup. Torus existence is separate. -/
theorem quotientFieldBorel_containing_commutative
    {H : Over (NaiveOrthogonal.Base (A := K))} [GrpObj H] [IsCommMonObj H]
    [IsAffine H.left] [Smooth H.hom] [ConnectedSpace H.left]
    (j : H ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) [IsMonHom j] [IsClosedImmersion j.left] :
    ∃ B : BorelSubgroup.Candidate
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)), BorelSubgroup.IsMaximal _ B ∧
      ∃ i : H ⟶ B.object, IsMonHom i ∧ i ≫ B.inclusion = j :=
  BorelSubgroup.exists_maximal_containing_commutative _ j
end LocalDensityMass.BasedLattice
