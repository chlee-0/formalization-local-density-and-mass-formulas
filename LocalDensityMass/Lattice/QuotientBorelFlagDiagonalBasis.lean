import LocalDensityMass.Foundations.FlagVarieties.Families.FlagDiagonalGroup
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagCommutativeContainment
import Mathlib.RingTheory.Bialgebra.GroupLike


/-! Group-like coordinates on the same diagonal image.
The basis and whole commutativity are constructed, before any flatness or torus claim. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.UnitCharacterImage
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance basisScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (G : Over (NaiveOrthogonal.Base (A := k))) {N : ℕ}
  (χ : Fin N → (G ⟶ Unitriangular.glObject k 1))
  [GrpObj G] [∀ i, IsMonHom (χ i)] [IsAffine G.left]
local instance basisSourceCoordinateGroup : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing G)) :=
  AffineFieldFlat.coordinateGroup G
local instance basisImageGroup : GrpObj (affine (A := k) (algebra G χ)) := group G χ
local instance basisImageBialgebra : Bialgebra k (algebra G χ) := AffineHopf.bialgebra _
local instance basisImageCoalgebra : Coalgebra k (algebra G χ) :=
  (AffineHopf.bialgebra (algebra G χ)).toCoalgebra

/-- The extracted coproduct is the image coproduct. -/
theorem scheme_delta : comultiplication (A := k) (algebra G χ) = delta G χ := by
  have he : affineMap (comultiplication (A := k) (algebra G χ)) = affineMap (delta G χ) :=
    (ComponentAffine.extracted_comultiplication (B := algebra G χ)).symm.trans (group_operations G χ).2.1
  have h := congrArg (coordinates (algebra G χ)) he
  rwa [coordinates_affineMap,coordinates_affineMap] at h

/-- The counit retains the same restricted coefficient map. -/
theorem scheme_epsilon : counit (A := k) (algebra G χ) = epsilon G χ := by
  have h := Spec.map_injective ((ComponentAffine.extracted_counit (B := algebra G χ)).symm.trans
    (group_operations G χ).1)
  exact AlgHom.ext (fun x => congrArg (fun f => f x) h)

/-- Both character-value families are group-like elements. -/
theorem generator_groupLike (a : Fin N × Bool) : IsGroupLikeElem k (generator G χ a) := by
  constructor
  · change counit (A := k) (algebra G χ) (generator G χ a) = 1
    rw [scheme_epsilon]
    exact value_counit G χ a
  · change comultiplication (A := k) (algebra G χ) (generator G χ a) =
      generator G χ a ⊗ₜ[k] generator G χ a
    rw [scheme_delta]
    apply TensorSubalgebraIntersection.square_injective (algebra G χ)
    exact (deltaValue_spec G χ (generator G χ a)).trans (value_comul G χ a)

omit [GrpObj G] [∀ i, IsMonHom (χ i)] [IsAffine G.left] in
/-- The generator family generates the entire old range algebra. -/
theorem generator_adjoin : Algebra.adjoin k (Set.range (generator G χ)) = ⊤ := by
  have he : MvPolynomial.aeval (generator G χ) = (evaluation G χ).rangeRestrict := by
    apply MvPolynomial.algHom_ext
    intro a
    apply Subtype.ext
    change ↑((MvPolynomial.aeval (generator G χ)) (MvPolynomial.X a)) = evaluation G χ (MvPolynomial.X a)
    simp only [MvPolynomial.aeval_X]
    simp only [evaluation,MvPolynomial.aeval_X,generator]
  rw [Algebra.adjoin_range_eq_range_aeval,he]
  exact (AlgHom.range_eq_top _).mpr (evaluation G χ).rangeRestrict_surjective

/-- Products of the generators give a whole group-like spanning family. -/
theorem groupLike_span : Submodule.span k {x : algebra G χ | IsGroupLikeElem k x} = ⊤ := by
  have hclosure : Submonoid.closure (Set.range (generator G χ)) ≤ groupLikeSubmonoid k (algebra G χ) :=
    Submonoid.closure_le.mpr (by rintro _ ⟨a,rfl⟩; exact generator_groupLike G χ a)
  have he := congrArg Subalgebra.toSubmodule (generator_adjoin G χ)
  rw [Algebra.adjoin_eq_span] at he
  have he' : Submodule.span k (Submonoid.closure (Set.range (generator G χ)) : Set (algebra G χ)) = ⊤ := he
  apply top_unique
  rw [← he']
  exact Submodule.span_mono hclosure

/-- All group-like elements form a basis on the same image algebra. -/
def groupLikeBasis : Basis (GroupLike k (algebra G χ)) k (algebra G χ) :=
  Basis.mk linearIndep_groupLikeVal (by
    have hr : Set.range (GroupLike.val (R := k) (A := algebra G χ)) =
        {x | IsGroupLikeElem k x} := by
      ext x
      exact ⟨fun ⟨a,h⟩ => h ▸ a.isGroupLikeElem_val,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
    rw [hr,groupLike_span])

/-- The constructed basis retains each literal coordinate element. -/
theorem groupLikeBasis_apply (a : GroupLike k (algebra G χ)) : groupLikeBasis G χ a = a.val :=
  Basis.mk_apply _ _ a

/-- Every basis coordinate has the group-like coproduct. -/
theorem groupLikeBasis_comul (a : GroupLike k (algebra G χ)) :
    comultiplication (A := k) (algebra G χ) (groupLikeBasis G χ a) =
      groupLikeBasis G χ a ⊗ₜ[k] groupLikeBasis G χ a := by
  rw [groupLikeBasis_apply]
  exact a.isGroupLikeElem_val.comul_eq_tmul_self

/-- Every basis coordinate has the unit value one. -/
theorem groupLikeBasis_counit (a : GroupLike k (algebra G χ)) :
    counit (A := k) (algebra G χ) (groupLikeBasis G χ a) = 1 := by
  rw [groupLikeBasis_apply]
  exact a.isGroupLikeElem_val.counit_eq_one

/-- Whole multiplication commutes on every Scheme, without a supplied basis. -/
theorem image_points_comm (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ affine (A := k) (algebra G χ)) : p*q = q*p :=
  GroupLikeCoordinates.points_comm _ (groupLikeBasis G χ) (groupLikeBasis_comul G χ) X p q

/-- Coordinate spanning supplies whole commutativity internally. -/
theorem image_commutative : IsCommMonObj (affine (A := k) (algebra G χ)) :=
  GroupLikeCoordinates.commutative _ (groupLikeBasis G χ) (groupLikeBasis_comul G χ)

end LocalDensityMass.UnitCharacterImage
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
local instance diagonalBasisScalarGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0
local notation "B0" => L.quotientFieldBorel D m hm K
local notation "s0" => L.quotientFieldBorelChevalleyFlag D m hm K
local instance diagonalBasisFlagGroup : GrpObj (L.quotientFieldFlagClosedObject D m hm K s0) :=
  SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s0
local instance diagonalBasisToClosedGroup : IsMonHom (L.quotientFieldBorelFlagToClosed D m hm K) :=
  L.quotientFieldBorelFlagToClosed_group D m hm K
variable {N : ℕ} (c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
    L.quotientFieldBorelChevalleyFlag D m hm K)

include c hc


local instance diagonalBasisCharacter (i : Fin N) :
    IsMonHom (L.quotientFieldBorelDiagonalCharacter D m hm K c hc i) :=
  L.quotientFieldBorelDiagonalCharacter_group D m hm K c hc i


local instance diagonalBasisImageGroup : GrpObj (AffineEtaleReduction.affine (A := K)
    (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) :=
  L.quotientFieldBorelDiagonalImageGroup D m hm K c hc
local instance diagonalBasisImageCoalgebra : Coalgebra K
    (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) :=
  (AffineHopf.bialgebra (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)).toCoalgebra

/-- All group-like coordinates span the same image algebra. -/
theorem quotientFieldBorelDiagonalImage_groupLike_span :
    Submodule.span K {x : L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc |
      IsGroupLikeElem K x} = ⊤ := by
  exact UnitCharacterImage.groupLike_span (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)

/-- A basis of the diagonal image, with no supplied image-basis certificate. -/
def quotientFieldBorelDiagonalImageBasis :
    Basis (GroupLike K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) K
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) :=
  UnitCharacterImage.groupLikeBasis (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)

/-- The basis retains both coproduct and unit equations. -/
theorem quotientFieldBorelDiagonalImageBasis_coordinates
    (a : GroupLike K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) :
    AffineEtaleReduction.comultiplication (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)
      (L.quotientFieldBorelDiagonalImageBasis D m hm K c hc a) =
      L.quotientFieldBorelDiagonalImageBasis D m hm K c hc a ⊗ₜ[K]
        L.quotientFieldBorelDiagonalImageBasis D m hm K c hc a ∧
    AffineEtaleReduction.counit (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)
      (L.quotientFieldBorelDiagonalImageBasis D m hm K c hc a) = 1 := by
  exact ⟨UnitCharacterImage.groupLikeBasis_comul (B0).object
      (L.quotientFieldBorelDiagonalCharacter D m hm K c hc) a,
    UnitCharacterImage.groupLikeBasis_counit (B0).object
      (L.quotientFieldBorelDiagonalCharacter D m hm K c hc) a⟩

/-- Same image group is actually whole commutative. -/
theorem quotientFieldBorelDiagonalImage_commutative :
    IsCommMonObj (AffineEtaleReduction.affine (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) := by
  exact UnitCharacterImage.image_commutative (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)

/-- Every Scheme test retains commutation, including empty and nonreduced tests. -/
theorem quotientFieldBorelDiagonalImage_points_comm
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p q : X ⟶ AffineEtaleReduction.affine (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) : p*q = q*p := by
  exact UnitCharacterImage.image_points_comm (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc) X p q

omit c hc in
/-- Same chosen Borel supplies its basis and an image coordinate basis internally. -/
theorem quotientFieldBorelDiagonalImageBasis_exists :
    ∃ N : ℕ, ∃ c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
    ∃ hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s0,
    letI := L.quotientFieldBorelDiagonalImageGroup D m hm K c hc
    ∃ (I : Type u) (d : Basis I K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)),
      IsCommMonObj (AffineEtaleReduction.affine (A := K)
        (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) ∧
      IsMonHom (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc) ∧
      ∀ a, AffineEtaleReduction.comultiplication (A := K)
        (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) (d a) = d a ⊗ₜ[K] d a ∧
        AffineEtaleReduction.counit (A := K)
          (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) (d a) = 1 := by
  obtain ⟨N,c,hc,_,_⟩ := L.quotientFieldBorelDiagonalImage_exists D m hm K
  exact ⟨N,c,hc,_,L.quotientFieldBorelDiagonalImageBasis D m hm K c hc,
    L.quotientFieldBorelDiagonalImage_commutative D m hm K c hc,
    L.quotientFieldBorelDiagonalImageProjection_group D m hm K c hc,
    L.quotientFieldBorelDiagonalImageBasis_coordinates D m hm K c hc⟩
end LocalDensityMass.BasedLattice
