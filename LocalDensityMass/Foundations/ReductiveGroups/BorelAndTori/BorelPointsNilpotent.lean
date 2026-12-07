import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelTorusComparison
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.KernelSectionNilpotence
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.SectionCentrality

/-! # Nilpotent `K`-points of the centralizer Borel candidate (background for Milne 17.61(a))

* `points_isNilpotent_of_section` (generic. No characteristic premise): for the Borel torus comparison generic data
 (`G`, `c`, `ht`), a group section `σ` of the diagonal projection `qG` over the Laurent torus
 (`σ ≫ qG = e.inv`, `e = laurentSchemeIso`) whose points `y ≫ e.hom ≫ σ` are central in `W ⟶ G` makes
 `W ⟶ G` nilpotent (`image_kernel_closed_factor` and `points_isNilpotent`).
* `borel_points_isNilpotent` (characteristic two): with the centralizer containment in characteristic two data `L, π, hπ`, a maximal torus
 `ker π`, and `J` with `centralizerHopfIdeal π ≤ J ≤ ker π` a Borel candidate (the outputs of `comap_borel`), the `K`-points `affine K ⟶ affine (L ⧸ J)` form a nilpotent group (
 `exists_reference_comparison`, `ker_eq_torus`, `section_commute`).
Characteristic two only for the endpoint. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory TauCeti
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelPointsNilpotent

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

section Generic

variable {K : Type u} [Field K] [IsAlgClosed K]
  (G : Over (NaiveOrthogonal.Base (A := K))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]
  [Smooth G.hom] [ConnectedSpace G.left]

local instance bpnCoordinateGroup :
    GrpObj (AffineEtaleReduction.affine (A := K) (NaiveOrthogonal.globalRing G)) :=
  AffineCoordinateModel.coordinateGroup K G
local instance bpnCoordinateFinite : Algebra.FiniteType K (NaiveOrthogonal.globalRing G) :=
  AffineCoordinateModel.coordinateFinite K G
local instance bpnScalarGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0

variable {N : ℕ} (c : Basis (Fin N) K (AffineCoordinateModel.space K G))
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G
      (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing G)) c
      (SchemeLinear.coordinateRepresentation K G) X p).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G
      (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing G)) c
      (SchemeLinear.coordinateRepresentation K G) X p).inverse)

local notation "bG" => AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing G)
local notation "rG" => SchemeLinear.coordinateRepresentation K G
local notation "χG" => TriangularCharacters.character G bG c rG ht

local instance bpnCharacterGroup (i : Fin N) : IsMonHom (χG i) :=
  TriangularCharacters.character_isMonHom G bG c rG ht i
local instance bpnImageGroup :
    GrpObj (AffineEtaleReduction.affine (A := K) (UnitCharacterImage.algebra G χG)) :=
  UnitCharacterImage.group G χG

local notation "qG" => UnitCharacterImage.projection G χG

local instance bpnProjectionGroup : IsMonHom qG := UnitCharacterImage.projection_group G χG
local instance bpnKernelGroup : GrpObj (GroupSchemeKernel.object qG) :=
  GroupSchemeKernel.groupObject qG
local instance bpnUTGroup : GrpObj (Unitriangular.object K N) := Unitriangular.groupObject K N
local instance bpnDomain : IsDomain (UnitCharacterImage.algebra G χG) :=
  GenericTorusSection.algebra_isDomain G c ht

local notation "RG" => MonoidAlgebra K (Multiplicative (Fin (UnitCharacterImage.latticeRank G χG) → ℤ))

local instance bpnLaurentGroup : GrpObj (AffineEtaleReduction.affine (A := K) RG) :=
  UnitCharacterImage.laurentGroup G χG

/-- **Nilpotent points from a central torus section** (no characteristic premise): a group section `σ`
of `qG` over the Laurent torus whose points `y ≫ e.hom ≫ σ` are central in `W ⟶ G` makes `W ⟶ G`
nilpotent. -/
theorem points_isNilpotent_of_section (σ : affine (A := K) RG ⟶ G) (hσm : IsMonHom σ)
    (hσ : σ ≫ qG = (UnitCharacterImage.laurentSchemeIso G χG).inv)
    (W : Over (NaiveOrthogonal.Base (A := K)))
    (hcent : ∀ (y : W ⟶ affine (A := K) (UnitCharacterImage.algebra G χG)) (x : W ⟶ G),
      Commute (y ≫ (UnitCharacterImage.laurentSchemeIso G χG).hom ≫ σ) x) :
    Group.IsNilpotent (W ⟶ G) := by
  haveI := hσm
  haveI : IsClosedImmersion (rG).morphism.left := SchemeLinear.coordinateRepresentation_closed G
  obtain ⟨_, f, _, _, _, _, _, hfc, hfm, _, _⟩ :=
    TriangularCharacters.image_kernel_closed_factor G bG c rG ht
  haveI := hfc
  haveI := hfm
  obtain ⟨hLh, -⟩ := UnitCharacterImage.laurentSchemeIso_groups G χG
  haveI := hLh
  haveI : IsMonHom ((UnitCharacterImage.laurentSchemeIso G χG).hom ≫ σ) :=
    CategoryTheory.instIsMonHomComp _ _
  let s := GroupSchemeKernel.pointHom ((UnitCharacterImage.laurentSchemeIso G χG).hom ≫ σ) W
  have hs : ∀ y, s y ≫ qG = y := by
    intro y
    change (y ≫ (UnitCharacterImage.laurentSchemeIso G χG).hom ≫ σ) ≫ qG = y
    simp only [Category.assoc, hσ, Iso.hom_inv_id, Category.comp_id]
  exact KernelSectionNilpotence.points_isNilpotent qG f W s hs hcent

end Generic

section Borel

variable {K : Type u} [Field K] [IsAlgClosed K] (L : FiniteTypeCommHopfAlgCat.{u, u} K)
  {X : Type u} [CommGroup X] (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
  {J : HopfIdeal K L}

local notation "GQ" => affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L J)

attribute [local instance] BorelQuotientGeometry.borelIsAffine
  BorelQuotientGeometry.borelFiniteType BorelQuotientGeometry.borelCoordinateGroup
  BorelQuotientGeometry.borelCoordinateFinite BorelQuotientGeometry.borelScalarGroup

set_option maxHeartbeats 800000 in
/-- **Nilpotent `K`-points of the centralizer Borel candidate** (characteristic two): for the centralizer containment in characteristic two data
with maximal torus `ker π` and `J` with `centralizerHopfIdeal π ≤ J ≤ ker π` a Borel candidate, the
`K`-points `affine K ⟶ affine (L ⧸ J)` form a nilpotent group. -/
theorem borel_points_isNilpotent [CharP K 2]
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ))
    (hIJ : BialgHom.centralizerHopfIdeal π ≤ J) (hJT : J ≤ HopfIdeal.kerOfSurjective π hπ)
    (hJ : HopfIdeal.IsBorelCandidate K L J) :
    Group.IsNilpotent (affine (A := K) K ⟶ affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L J)) := by
  letI := BorelQuotientGeometry.smooth hJ
  letI := BorelQuotientGeometry.connectedSpace hJ
  letI := BorelQuotientGeometry.points_isSolvable hJ
  have hC4c := BorelTorusComparison.exists_reference_comparison L J hJ
  obtain ⟨N, c, ht, hσ⟩ := hC4c
  letI : ∀ i, IsMonHom (TriangularCharacters.character GQ
      (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
      (SchemeLinear.coordinateRepresentation K GQ) ht i) :=
    TriangularCharacters.character_isMonHom GQ _ c _ ht
  letI := UnitCharacterImage.group GQ (TriangularCharacters.character GQ
      (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
      (SchemeLinear.coordinateRepresentation K GQ) ht)
  letI := GenericTorusSection.algebra_isDomain GQ c ht
  letI := UnitCharacterImage.laurentGroup GQ (TriangularCharacters.character GQ
      (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
      (SchemeLinear.coordinateRepresentation K GQ) ht)
  obtain ⟨σ, hσm, -, -, hσq, θ, hθ, hθσ, -, hcmp⟩ := hσ
  obtain ⟨a, ha, hconj⟩ := hcmp _ hT hJT
  have hker := ReferenceTorusCentrality.ker_eq_torus L π hπ hIJ θ hθ ha hconj
  refine points_isNilpotent_of_section GQ c ht σ hσm hσq (affine (A := K) K) ?_
  intro y x
  have h := SectionCentrality.section_commute L π hπ hIJ θ hθ hker σ hθσ
    (y ≫ (UnitCharacterImage.laurentSchemeIso GQ (TriangularCharacters.character GQ
      (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
      (SchemeLinear.coordinateRepresentation K GQ) ht)).hom) x
  simpa only [Category.assoc] using h

end Borel

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelPointsNilpotent
