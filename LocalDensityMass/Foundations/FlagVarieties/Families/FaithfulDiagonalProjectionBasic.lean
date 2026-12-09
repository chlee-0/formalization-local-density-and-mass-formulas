import LocalDensityMass.Geometry.Kernel.Unipotence.QuotientBorelFlagFaithfulTriangularKernel
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagDiagonalGroup

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
local notation "B0" => L.quotientFieldBorel D m hm K
local notation "B" => BorelSubgroup.Candidate.object (B0)
local instance faithfulProjectionBorelFinite : LocallyOfFiniteType (B).hom := by
  rw [← (B0).inclusion.w]
  infer_instance
local instance faithfulProjectionBorelSolvable : Group.IsSolvable
    (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ B) := (B0).series.points _
local instance faithfulProjectionBorelCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (NaiveOrthogonal.globalRing B)) :=
  AffineCoordinateModel.coordinateGroup K B
local instance faithfulProjectionBorelCoordinateFinite : Algebra.FiniteType K (NaiveOrthogonal.globalRing B) :=
  AffineCoordinateModel.coordinateFinite K B
local notation "bF" => AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing B)

local instance faithfulImageScalarGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0

variable {N : ℕ} (c : Basis (Fin N) K (AffineCoordinateModel.space K (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K))))
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K))),
    TriangularPoints.upper (TriangularCharacters.arrays (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)) (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)))) c
      (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)) (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)))) c
      (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).inverse)


local notation "rF" => L.quotientFieldBorelFaithfulRepresentation D m hm K
local notation "JF" => L.quotientFieldBorelFaithfulJointKernel D m hm K c ht

/-- DISTINCT diagonal character of the actual faithful representation, not the old Chevalley character. -/
def quotientFieldBorelFaithfulDiagonalCharacter (i : Fin N) : B ⟶ Unitriangular.glObject K 1 :=
  TriangularCharacters.character B bF c rF ht i

theorem quotientFieldBorelFaithfulDiagonalCharacter_group (i : Fin N) :
    IsMonHom (L.quotientFieldBorelFaithfulDiagonalCharacter D m hm K c ht i) :=
  TriangularCharacters.character_isMonHom B bF c rF ht i
local notation "χF" => L.quotientFieldBorelFaithfulDiagonalCharacter D m hm K c ht
local instance faithfulImageCharacterGroup (i : Fin N) : IsMonHom (χF i) :=
  L.quotientFieldBorelFaithfulDiagonalCharacter_group D m hm K c ht i

/-- SAME literal range constructor, applied to this DISTINCT faithful family. -/
def quotientFieldBorelFaithfulDiagonalAlgebra : Subalgebra K (NaiveOrthogonal.globalRing B) :=
  UnitCharacterImage.algebra B χF
local notation "AF" => L.quotientFieldBorelFaithfulDiagonalAlgebra D m hm K c ht

/-- Actual native group on the distinctly named faithful coordinate image. -/
@[instance_reducible] def quotientFieldBorelFaithfulDiagonalGroup : GrpObj (AffineEtaleReduction.affine (A := K) AF) :=
  UnitCharacterImage.group B χF
local instance faithfulImageGroup : GrpObj (AffineEtaleReduction.affine (A := K) AF) :=
  L.quotientFieldBorelFaithfulDiagonalGroup D m hm K c ht

/-- Actual original Borel projection to its faithful diagonal image. -/
def quotientFieldBorelFaithfulDiagonalProjection : B ⟶ AffineEtaleReduction.affine (A := K) AF :=
  UnitCharacterImage.projection B χF
local notation "qF" => L.quotientFieldBorelFaithfulDiagonalProjection D m hm K c ht

theorem quotientFieldBorelFaithfulDiagonalProjection_group : IsMonHom qF :=
  UnitCharacterImage.projection_group B χF
local instance faithfulImageProjectionGroup : IsMonHom qF :=
  L.quotientFieldBorelFaithfulDiagonalProjection_group D m hm K c ht

local instance faithfulImageKernelGroup : GrpObj (GroupSchemeKernel.object qF) :=
  GroupSchemeKernel.groupObject qF
local instance faithfulImageJointGroup : GrpObj (JF).object := (JF).group
local instance faithfulImageUTGroup : GrpObj (Unitriangular.object K N) := Unitriangular.groupObject K N

end LocalDensityMass.BasedLattice
