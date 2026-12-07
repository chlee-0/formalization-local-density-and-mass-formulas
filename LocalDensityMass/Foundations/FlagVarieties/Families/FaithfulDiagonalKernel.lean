import LocalDensityMass.Foundations.FlagVarieties.Families.FaithfulDiagonalProjectionBasic
import LocalDensityMass.Foundations.FlagVarieties.Families.TriangularCharacterImageKernel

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
attribute [local instance]
  faithfulProjectionBorelFinite faithfulProjectionBorelSolvable
  faithfulProjectionBorelCoordinateGroup faithfulProjectionBorelCoordinateFinite
local notation "bF" => AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing B)
attribute [local instance] faithfulImageScalarGroup

variable {N : ℕ} (c : Basis (Fin N) K (AffineCoordinateModel.space K (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K))))
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K))),
    TriangularPoints.upper (TriangularCharacters.arrays (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)) (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)))) c
      (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)) (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)))) c
      (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).inverse)


local notation "rF" => L.quotientFieldBorelFaithfulRepresentation D m hm K
local notation "JF" => L.quotientFieldBorelFaithfulJointKernel D m hm K c ht

local notation "χF" => L.quotientFieldBorelFaithfulDiagonalCharacter D m hm K c ht
attribute [local instance] faithfulImageCharacterGroup
local notation "AF" => L.quotientFieldBorelFaithfulDiagonalAlgebra D m hm K c ht
attribute [local instance] faithfulImageGroup
local notation "qF" => L.quotientFieldBorelFaithfulDiagonalProjection D m hm K c ht
attribute [local instance] faithfulImageProjectionGroup

/-- Exact unit fibre equals the SAME proved faithful WHOLE joint kernel on EVERY Scheme. -/
theorem quotientFieldBorelFaithfulDiagonal_kernel_iff
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ B) :
    p ≫ qF = 1 ↔ ∃! z : X ⟶ (JF).object, z ≫ (JF).inclusion = p :=
  TriangularCharacters.image_kernel_iff B bF c rF ht X p

attribute [local instance] faithfulImageKernelGroup faithfulImageJointGroup faithfulImageUTGroup

/-- Actual WHOLE native kernel GROUP Iso retains BOTH original Borel inclusion triangles. -/
theorem quotientFieldBorelFaithfulDiagonal_kernel_iso :
    ∃ e : GroupSchemeKernel.object qF ≅ (JF).object,
      IsMonHom e.hom ∧ IsMonHom e.inv ∧
      e.hom ≫ (JF).inclusion = GroupSchemeKernel.inclusion qF ∧
      e.inv ≫ GroupSchemeKernel.inclusion qF = (JF).inclusion :=
  TriangularCharacters.image_kernel_iso B bF c rF ht

end LocalDensityMass.BasedLattice
