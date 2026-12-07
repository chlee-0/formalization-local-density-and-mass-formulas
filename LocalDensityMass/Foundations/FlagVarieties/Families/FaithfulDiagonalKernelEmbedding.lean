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

attribute [local instance] faithfulImageKernelGroup faithfulImageJointGroup faithfulImageUTGroup

/-- CLOSED UT GROUP factor of the entire native projection kernel, with literal triangle and BOTH arrays. -/
theorem quotientFieldBorelFaithfulDiagonal_kernel_closed_factor :
    ∃ e : GroupSchemeKernel.object qF ≅ (JF).object,
    ∃ f : GroupSchemeKernel.object qF ⟶ Unitriangular.object K N,
      IsMonHom e.hom ∧ IsMonHom e.inv ∧
      e.hom ≫ (JF).inclusion = GroupSchemeKernel.inclusion qF ∧
      e.inv ≫ GroupSchemeKernel.inclusion qF = (JF).inclusion ∧
      f = e.hom ≫ L.quotientFieldBorelFaithfulJointUnitriangularMorphism D m hm K c ht ∧
      IsClosedImmersion f.left ∧ IsMonHom f ∧
      f ≫ Unitriangular.inclusion K N =
        (GroupSchemeKernel.inclusion qF ≫ (rF).morphism) ≫ (LoweringBasis.schemeConjugateIso bF c).hom ∧
      ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ GroupSchemeKernel.object qF),
        (Unitriangular.schemePointsMulEquiv K N X (p ≫ f)).val =
          TriangularCharacters.arrays B bF c rF X (p ≫ GroupSchemeKernel.inclusion qF) := by
  let := L.quotientFieldBorelFaithfulRepresentation_closed D m hm K
  exact TriangularCharacters.image_kernel_closed_factor B bF c rF ht

/-- The diagonal kernel of the faithful representation has a closed group embedding. -/
theorem diagonal_kernel_hasClosedGroupEmbedding :
    Unitriangular.HasClosedGroupEmbedding (GroupSchemeKernel.object qF) := by
  let : IsClosedImmersion (rF).morphism.left :=
    L.quotientFieldBorelFaithfulRepresentation_closed D m hm K
  exact TriangularCharacters.image_kernel_hasClosedGroupEmbedding B bF c rF ht

end LocalDensityMass.BasedLattice
