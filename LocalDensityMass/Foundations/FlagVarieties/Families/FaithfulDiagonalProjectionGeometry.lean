import LocalDensityMass.Foundations.FlagVarieties.Families.FaithfulDiagonalProjectionBasic
import LocalDensityMass.Lattice.QuotientBorelFlagDiagonalLattice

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

/-- BOTH original faithful diagonal arrays are the actual character values on EVERY Scheme. -/
theorem quotientFieldBorelFaithfulDiagonalCharacter_points (i : Fin N)
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ B) :
    (RepresentationProjectiveCharts.scalarUnitEquiv X (p ≫ χF i)).val =
      (TriangularCharacters.arrays B bF c rF X p).matrix i i ∧
    ((RepresentationProjectiveCharts.scalarUnitEquiv X (p ≫ χF i))⁻¹).val =
      (TriangularCharacters.arrays B bF c rF X p).inverse i i := by
  rw [show RepresentationProjectiveCharts.scalarUnitEquiv X (p ≫ χF i) =
    TriangularCharacters.diagonal B bF c rF ht X p i from
      TriangularCharacters.character_on_tests B bF c rF ht i X p]
  exact ⟨rfl,rfl⟩

/-- Literal coordinate inclusion, before any reduction or kernel comparison. -/
theorem quotientFieldBorelFaithfulDiagonalProjection_coordinates :
    NaiveOrthogonal.affineOverHomEquiv AF B qF = (AF).val :=
  UnitCharacterImage.projection_coordinates B χF

/-- Genuine SAME Borel geometry supplies integral, connected and smooth finite-type image geometry internally. -/
theorem quotientFieldBorelFaithfulDiagonal_geometry :
    IsIntegral (AffineEtaleReduction.affine (A := K) AF).left ∧
    ConnectedSpace (AffineEtaleReduction.affine (A := K) AF).left ∧
    Smooth (AffineEtaleReduction.affine (A := K) AF).hom ∧
    LocallyOfFiniteType (AffineEtaleReduction.affine (A := K) AF).hom := by
  let : IsIntegral (B).left := BorelSubgroup.integral
    (L.quotientFieldIncidenceGroup D m hm K) (B0)
  let : IsDomain (NaiveOrthogonal.globalRing B) := inferInstance
  let : Algebra.FiniteType K AF := UnitCharacterImage.finiteType B χF
  exact ⟨UnitCharacterImage.image_integral B χF,UnitCharacterImage.image_connected B χF,
    UnitCharacterImage.image_smooth B χF,(FaithfulAffineEqualizer.geometry K AF inferInstance).2⟩

/-- Original projection and literal whole coordinate inclusion are faithfully flat, with no smooth-kernel inference. -/
theorem quotientFieldBorelFaithfulDiagonalProjection_flat_surjective :
    AlgebraicGeometry.Flat (qF).left ∧ Surjective (qF).left ∧ (AF).val.toRingHom.FaithfullyFlat := by
  let : IsIntegral (B).left := BorelSubgroup.integral
    (L.quotientFieldIncidenceGroup D m hm K) (B0)
  let : IsDomain (NaiveOrthogonal.globalRing B) := inferInstance
  exact ⟨(UnitCharacterImage.projection_flat_surjective B χF).1,
    (UnitCharacterImage.projection_flat_surjective B χF).2,
    UnitCharacterImage.projection_coordinates_faithfullyFlat B χF⟩

/-- Actual image domain, supplied from SAME Borel geometry with no new domain certificate. -/
theorem quotientFieldBorelFaithfulDiagonal_domain : IsDomain AF := by
  let : IsIntegral (B).left := BorelSubgroup.integral
    (L.quotientFieldIncidenceGroup D m hm K) (B0)
  let : IsDomain (NaiveOrthogonal.globalRing B) := inferInstance
  exact UnitCharacterImage.algebra_domain B χF
local instance faithfulLaurentDomain : IsDomain (UnitCharacterImage.algebra B χF) :=
  L.quotientFieldBorelFaithfulDiagonal_domain D m hm K c ht
local notation "rFdim" => UnitCharacterImage.latticeRank B χF
local notation "RF" => MonoidAlgebra K (Multiplicative (Fin rFdim → ℤ))
local instance faithfulLaurentGroup : GrpObj (AffineEtaleReduction.affine (A := K) RF) :=
  UnitCharacterImage.laurentGroup B χF

/-- DISTINCT faithful image's actual finite-lattice Laurent Scheme Iso; no new basis certificate. -/
def quotientFieldBorelFaithfulDiagonalLaurentIso :
    AffineEtaleReduction.affine (A := K) AF ≅ AffineEtaleReduction.affine (A := K) RF :=
  UnitCharacterImage.laurentSchemeIso B χF

/-- BOTH group maps and all THREE canonical whole Laurent operations for THIS faithful image. -/
theorem quotientFieldBorelFaithfulDiagonalLaurent_operations :
    IsMonHom (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).hom ∧
    IsMonHom (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).inv ∧
    AffineEtaleReduction.comultiplication (A := K) RF = UnitCharacterImage.laurentDelta B χF ∧
    AffineEtaleReduction.counit (A := K) RF = UnitCharacterImage.laurentEpsilon B χF ∧
    AffineEtaleReduction.coinverse (A := K) RF = UnitCharacterImage.laurentInverse B χF :=
  ⟨(UnitCharacterImage.laurentSchemeIso_groups B χF).1,
    (UnitCharacterImage.laurentSchemeIso_groups B χF).2,
    UnitCharacterImage.laurent_delta B χF,
    UnitCharacterImage.laurent_epsilon B χF,
    UnitCharacterImage.laurent_inverse B χF⟩

/-- Literal ORIGINAL faithful projection coordinates in the canonical Laurent model. -/
theorem quotientFieldBorelFaithfulDiagonalLaurent_triangle :
    qF ≫ (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).hom =
      (NaiveOrthogonal.affineOverHomEquiv (A := K) RF B).symm
        ((AF).val.comp (UnitCharacterImage.laurentIso B χF).toAlgHom) :=
  UnitCharacterImage.laurent_projection_triangle B χF

/-- EVERY Scheme test keeps both WHOLE inverse laws, including nilpotents and emptiness. -/
theorem quotientFieldBorelFaithfulDiagonalLaurent_tests
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ AffineEtaleReduction.affine (A := K) AF)
    (y : X ⟶ AffineEtaleReduction.affine (A := K) RF) :
    (x ≫ (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).hom) ≫
      (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).inv = x ∧
    (y ≫ (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).inv) ≫
      (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).hom = y := by
  simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, true_and]

end LocalDensityMass.BasedLattice
