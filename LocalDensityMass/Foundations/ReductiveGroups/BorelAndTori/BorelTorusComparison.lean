import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelTorusDictionary
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.SeriesConjugacy
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.SplitMaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation

/-! # Every maximal torus in a Borel is conjugate to the reference torus (background for Milne 17.61)

* Generic (`G` affine, finite type, smooth, connected over an algebraically closed `K`, every `N, c, ht`):
 `conj_of_section` (`[CharP K 2]`) — for a group map `s : D(X) ⟶ G` (torsion-free `X`, Mathlib's
 coproduct) and a group section `σ` of the diagonal projection `q` over the Laurent torus, the series conjugacy theorem gives a
 `K`-point `u` with `(s ≫ q ≫ e.hom) ≫ (σ ≫ φ) = U⁻¹ * ((s ≫ φ) * U)`, `U = toUnit _ ≫ u ≫ φ`, for every
 group map `φ` out of `G`.
* Points (Field only): `pointsEquiv` (Mathlib's `Spec.mapMulEquiv` on the `affine`/`specGroup`
 spelling), `pointsEquiv_symm`, `pointsEquiv_symm_affineMap`, `pointsEquiv_symm_toUnit` (a constant
 point is `mapValue (Algebra.ofId K B)` of its field point), `mem_points_iff_le_ker`, `fieldPoint_mem`
 (field points of `u ≫ iB` lie in the point subgroup of `I`).
* Ambient (Field only): `ambient_conjugate_eq` — from the scheme equation
 `r ≫ affineMap θ = U⁻¹ * (affineMap π * U)` with `U = toUnit _ ≫ u ≫ iB`, the whole Hopf ideals satisfy
 `(ker π).conjugate g⁻¹ = ker θ` (`g` the field point of `u ≫ iB`), by `comp_pointConjugationAlgHom`,
 `mem_conjugate`, maximality of `(ker π).conjugate g⁻¹` and the torus property of `ker θ`.
* Borel (`[IsAlgClosed K]`, `[CharP K 2]`, Borel candidate `I`): `comparison_of_reference` (for given Borel torus dictionary
 data), `exists_reference_comparison` extends `exists_reference_torus` to show
 that each maximal torus `T ≥ I` has `a ∈ I(K)` with `T.conjugate a = ker θ`,
 `exists_reference_conj`, and `hI2_of_charTwo`, the torus conjugacy premise in Milne 17.29, which also uses the solvability conclusion of Milne 17.28. No uniqueness of `a`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory TauCeti
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelTorusComparison

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

section Generic

variable {K : Type u} [Field K] [IsAlgClosed K]
  (G : Over (NaiveOrthogonal.Base (A := K))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]
  [Smooth G.hom] [ConnectedSpace G.left]

local instance cmpCoordinateGroup :
    GrpObj (AffineEtaleReduction.affine (A := K) (NaiveOrthogonal.globalRing G)) :=
  AffineCoordinateModel.coordinateGroup K G
local instance cmpCoordinateFinite : Algebra.FiniteType K (NaiveOrthogonal.globalRing G) :=
  AffineCoordinateModel.coordinateFinite K G
local instance cmpScalarGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0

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

local instance cmpCharacterGroup (i : Fin N) : IsMonHom (χG i) :=
  TriangularCharacters.character_isMonHom G bG c rG ht i
local instance cmpImageGroup :
    GrpObj (AffineEtaleReduction.affine (A := K) (UnitCharacterImage.algebra G χG)) :=
  UnitCharacterImage.group G χG

local notation "qG" => UnitCharacterImage.projection G χG

local instance cmpProjectionGroup : IsMonHom qG := UnitCharacterImage.projection_group G χG
local instance cmpKernelGroup : GrpObj (GroupSchemeKernel.object qG) :=
  GroupSchemeKernel.groupObject qG
local instance cmpUTGroup : GrpObj (Unitriangular.object K N) := Unitriangular.groupObject K N
local instance cmpDomain : IsDomain (UnitCharacterImage.algebra G χG) :=
  GenericTorusSection.algebra_isDomain G c ht

local notation "RG" => MonoidAlgebra K (Multiplicative (Fin (UnitCharacterImage.latticeRank G χG) → ℤ))

local instance cmpLaurentGroup : GrpObj (AffineEtaleReduction.affine (A := K) RG) :=
  UnitCharacterImage.laurentGroup G χG

/-- **series conjugacy theorem at a torus section, composed with any group map** (characteristic two). For a group map
`s : D(X) ⟶ G` and a group section `σ` of `q` over the Laurent torus, there is a `K`-point `u` of `G` with
`(s ≫ q ≫ e.hom) ≫ (σ ≫ φ) = U⁻¹ * ((s ≫ φ) * U)`, `U = toUnit _ ≫ u ≫ φ`, for every group map `φ`. -/
theorem conj_of_section [CharP K 2] {X : Type u} [CommGroup X] [IsMulTorsionFree X]
    [GrpObj (affine (A := K) (MonoidAlgebra K X))]
    (hΔ : comultiplication (A := K) (MonoidAlgebra K X) =
      Bialgebra.comulAlgHom K (MonoidAlgebra K X))
    (s : affine (A := K) (MonoidAlgebra K X) ⟶ G) (hs : IsMonHom s)
    (σ : affine (A := K) RG ⟶ G) (hσm : IsMonHom σ)
    (hσ : σ ≫ qG = (UnitCharacterImage.laurentSchemeIso G χG).inv) :
    ∃ u : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G,
      ∀ {F : Over (NaiveOrthogonal.Base (A := K))} [GrpObj F] (φ : G ⟶ F) [IsMonHom φ],
        (s ≫ qG ≫ (UnitCharacterImage.laurentSchemeIso G χG).hom) ≫ (σ ≫ φ) =
          (toUnit _ ≫ u ≫ φ)⁻¹ * ((s ≫ φ) * (toUnit _ ≫ u ≫ φ)) := by
  haveI := hs
  haveI := hσm
  -- The closed UT factor of the whole kernel, with its array law (as in torus section theorem).
  haveI : IsClosedImmersion (rG).morphism.left := SchemeLinear.coordinateRepresentation_closed G
  obtain ⟨_, f, _, _, _, _, _, hfc, hfm, _, hf⟩ :=
    TriangularCharacters.image_kernel_closed_factor G bG c rG ht
  haveI := hfc
  haveI := hfm
  -- Flatness and surjectivity of the projection, from the integral group.
  haveI : IsIntegral G.left := CommutatorWords.ambient_integral G
  haveI : IsDomain (NaiveOrthogonal.globalRing G) := inferInstance
  obtain ⟨hflat, hsurj⟩ := UnitCharacterImage.projection_flat_surjective G χG
  haveI := hflat
  haveI := hsurj
  obtain ⟨hLh, -⟩ := UnitCharacterImage.laurentSchemeIso_groups G χG
  haveI := hLh
  have h : s ≫ qG =
      ((s ≫ qG ≫ (UnitCharacterImage.laurentSchemeIso G χG).hom) ≫ σ) ≫ qG := by
    simp only [Category.assoc, hσ, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨u, hu⟩ := SeriesConjugacy.exists_conj (q := qG) (f := f) (b := bG) (c := c) (ρ := rG)
    (ht := ht) (hf := hf) hΔ s _ h
  refine ⟨u, ?_⟩
  intro F _ φ _
  have h2 := congrArg (fun t => t ≫ φ) hu
  rw [SeriesConjugacy.conj_comp] at h2
  simpa only [Category.assoc] using h2

end Generic

section Points

variable {K : Type u} [Field K] (H : Type u) [CommRing H] [HopfAlgebra K H]
  (B : Type u) [CommRing B] [Algebra K B]

/-- Convolution points of `H` in `B` are the Spec-group points `affine B ⟶ affine H` (Mathlib's
`Spec.mapMulEquiv` on the spelling, with `specGroup`). -/
def pointsEquiv : WithConv (H →ₐ[K] B) ≃* (affine (A := K) B ⟶ affine (A := K) H) :=
  Spec.mapMulEquiv

theorem pointsEquiv_symm (x : affine (A := K) B ⟶ affine (A := K) H) :
    (pointsEquiv H B).symm x = WithConv.toConv (coordinates H x) := rfl

theorem pointsEquiv_symm_affineMap (φ : H →ₐ[K] B) :
    (pointsEquiv H B).symm (affineMap φ) = WithConv.toConv φ := by
  rw [pointsEquiv_symm, coordinates_affineMap]

/-- A constant point `toUnit _ ≫ v` is `mapValue (Algebra.ofId K B)` of the field point of `v`. -/
theorem pointsEquiv_symm_toUnit
    (v : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ affine (A := K) H) :
    (pointsEquiv H B).symm (toUnit (affine (A := K) B) ≫ v) =
      AlgHom.mapValue (H := H) (Algebra.ofId K B)
        (WithConv.toConv (ComponentAffine.fieldPointCoordinates v)) := by
  have hu : toUnit (affine (A := K) B) =
      affineMap (Algebra.ofId K B) ≫ (ComponentAffine.sameFieldTestIso (k := K)).hom :=
    toUnit_unique _ _
  rw [pointsEquiv_symm, hu, Category.assoc, coordinates_comp,
    ComponentAffine.sameFieldTest_coordinates, AlgHom.mapValue_apply, WithConv.ofConv_toConv]

/-- Rational points of a Hopf ideal, as vanishing of the ideal (same statement and proof as Borel containment theorem's mem_points_iff_le_ker, exported here). -/
theorem mem_points_iff_le_ker {L : FiniteTypeCommHopfAlgCat.{u, u} K}
    (I : HopfIdeal K L) (g : WithConv (L →ₐ[K] K)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) I
        (CommAlgCat.of K K) ↔
      I.toIdeal ≤ RingHom.ker g.ofConv := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  exact ⟨fun h x hx ↦ RingHom.mem_ker.mpr (h x (HopfIdeal.mem_toIdeal.mp hx)),
    fun h x hx ↦ RingHom.mem_ker.mp (h (HopfIdeal.mem_toIdeal.mpr hx))⟩

/-- The field point of `u ≫ iB` lies in the point subgroup of `I`. -/
theorem fieldPoint_mem (L : FiniteTypeCommHopfAlgCat.{u, u} K) (I : HopfIdeal K L)
    (u : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶
      affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I)) :
    WithConv.toConv (ComponentAffine.fieldPointCoordinates (u ≫ BorelQuotientGeometry.inclusion L I)) ∈
      CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) I (CommAlgCat.of K K) := by
  rw [mem_points_iff_le_ker]
  intro x hx
  rw [RingHom.mem_ker, WithConv.ofConv_toConv, BorelQuotientGeometry.inclusion,
    ComponentAffine.fieldPointCoordinates_postcompose, AlgHom.comp_apply]
  have h0 : BorelQuotientGeometry.quotientMap L I x = 0 := by
    change (_root_.CommHopfAlgCat.mkQuotient L.obj I).hom x = 0
    rw [_root_.CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  rw [h0, map_zero]

end Points

section Ambient

variable {K : Type u} [Field K] (L : FiniteTypeCommHopfAlgCat.{u, u} K) (I : HopfIdeal K L)

/-- **The ambient comparison** (Field only). If `r ≫ affineMap θ = U⁻¹ * (affineMap π * U)` with
`U = toUnit _ ≫ u ≫ iB`, `ker π` a maximal torus and `ker θ` a torus, then `a := g⁻¹` (`g` the field point
of `u ≫ iB`) lies in `I(K)` and `(ker π).conjugate a = ker θ` as whole Hopf ideals. -/
theorem ambient_conjugate_eq {R : Type u} [CommRing R] [HopfAlgebra K R]
    (θ : L →ₐc[K] R) (hθ : Function.Surjective θ)
    (hJ : torusCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient
        ⟨L.obj, (finiteTypeCommHopfAlgProperty_iff L.obj).2 inferInstance⟩
        (HopfIdeal.kerOfSurjective θ hθ)))
    {X : Type u} [CommGroup X] (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ))
    (u : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶
      affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I))
    (r : affine (A := K) (MonoidAlgebra K X) ⟶ affine (A := K) R)
    (hE : r ≫ affineMap (θ : L →ₐ[K] R) =
      (toUnit _ ≫ u ≫ BorelQuotientGeometry.inclusion L I)⁻¹ *
        (affineMap (π : L →ₐ[K] MonoidAlgebra K X) *
          (toUnit _ ≫ u ≫ BorelQuotientGeometry.inclusion L I))) :
    ∃ a : WithConv (L →ₐ[K] K),
      a ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) I
          (CommAlgCat.of K K) ∧
        (HopfIdeal.kerOfSurjective π hπ).conjugate a = HopfIdeal.kerOfSurjective θ hθ := by
  set g : WithConv (L →ₐ[K] K) := WithConv.toConv
    (ComponentAffine.fieldPointCoordinates (u ≫ BorelQuotientGeometry.inclusion L I)) with hg
  have hgm := fieldPoint_mem L I u
  -- Coordinates: the scheme equation becomes an equation of convolution points.
  have hl : (pointsEquiv L (MonoidAlgebra K X)).symm (r ≫ affineMap (θ : L →ₐ[K] R)) =
      WithConv.toConv ((coordinates R r).comp (θ : L →ₐ[K] R)) := by
    rw [pointsEquiv_symm]
    congr 1
    calc coordinates L (r ≫ affineMap (θ : L →ₐ[K] R)) =
        coordinates L (affineMap (coordinates R r) ≫ affineMap (θ : L →ₐ[K] R)) := by
          rw [affineMap_coordinates]
      _ = (coordinates R r).comp (θ : L →ₐ[K] R) := by
          rw [← affineMap_comp, coordinates_affineMap]
  have h1 := congrArg (pointsEquiv L (MonoidAlgebra K X)).symm hE
  rw [hl] at h1
  simp only [map_mul, map_inv] at h1
  rw [pointsEquiv_symm_affineMap, pointsEquiv_symm_toUnit] at h1
  have h2 := TauCeti.HopfAlgebra.comp_pointConjugationAlgHom (A := MonoidAlgebra K X) g⁻¹
    (WithConv.toConv (π : L →ₐ[K] MonoidAlgebra K X))
  rw [WithConv.ofConv_toConv, map_inv, inv_inv] at h2
  have hconv : WithConv.toConv ((coordinates R r).comp (θ : L →ₐ[K] R)) =
      WithConv.toConv ((π : L →ₐ[K] MonoidAlgebra K X).comp
        (TauCeti.HopfAlgebra.pointConjugationAlgHom g⁻¹)) := by
    rw [h1, h2]
    exact (mul_assoc _ _ _).symm
  have heq := WithConv.toConv_injective hconv
  -- `ker θ ≤ (ker π).conjugate g⁻¹`.
  have hle : HopfIdeal.kerOfSurjective θ hθ ≤ (HopfIdeal.kerOfSurjective π hπ).conjugate g⁻¹ := by
    intro x hx
    rw [HopfIdeal.mem_kerOfSurjective] at hx
    rw [HopfIdeal.mem_conjugate, HopfIdeal.mem_kerOfSurjective]
    have h3 : (π : L →ₐ[K] MonoidAlgebra K X) (TauCeti.HopfAlgebra.pointConjugationAlgHom g⁻¹ x) =
        (coordinates R r) ((θ : L →ₐ[K] R) x) :=
      (DFunLike.congr_fun heq x).symm
    have hx' : (θ : L →ₐ[K] R) x = 0 := hx
    exact h3.trans (by rw [hx', map_zero])
  -- Maximality of the conjugate and the torus property of `ker θ`.
  have hTg : HopfIdeal.IsMaximalTorus K L.obj ((HopfIdeal.kerOfSurjective π hπ).conjugate g⁻¹) :=
    HopfIdeal.IsMaximalTorus.conjugate (H := L) hT g⁻¹
  have hge := ((HopfIdeal.isMaximalTorus_iff K L.obj _).mp hTg).2 _ hJ hle
  exact ⟨g⁻¹, Subgroup.inv_mem _ hgm, le_antisymm hge hle⟩

end Ambient

section Borel

variable {K : Type u} [Field K] [IsAlgClosed K] (L : FiniteTypeCommHopfAlgCat.{u, u} K)
  (I : HopfIdeal K L)

local notation "GQ" => affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I)

/- As in Borel torus dictionary (form (d)): Borel quotient geometry's same five instance constants. -/
attribute [local instance] BorelQuotientGeometry.borelIsAffine
  BorelQuotientGeometry.borelFiniteType BorelQuotientGeometry.borelCoordinateGroup
  BorelQuotientGeometry.borelCoordinateFinite BorelQuotientGeometry.borelScalarGroup

/-- **The comparison for given reference data** (characteristic two): for `N, c, ht, σ, θ`, every
maximal torus `T ≥ I` is conjugate to `ker θ` by a point of `I(K)`. -/
theorem comparison_of_reference [CharP K 2] (hI : HopfIdeal.IsBorelCandidate K L I) {N : ℕ}
    (c : Basis (Fin N) K (AffineCoordinateModel.space K GQ))
    (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ GQ),
      TriangularPoints.upper (TriangularCharacters.arrays GQ
        (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
        (SchemeLinear.coordinateRepresentation K GQ) X p).matrix ∧
      TriangularPoints.upper (TriangularCharacters.arrays GQ
        (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
        (SchemeLinear.coordinateRepresentation K GQ) X p).inverse) :
    letI := BorelQuotientGeometry.smooth hI
    letI := BorelQuotientGeometry.connectedSpace hI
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
    ∀ (σ : AffineEtaleReduction.affine (A := K) (MonoidAlgebra K (Multiplicative
          (Fin (UnitCharacterImage.latticeRank GQ (TriangularCharacters.character GQ
            (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
            (SchemeLinear.coordinateRepresentation K GQ) ht)) → ℤ))) ⟶ GQ),
      IsMonHom σ →
      σ ≫ UnitCharacterImage.projection GQ (TriangularCharacters.character GQ
          (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
          (SchemeLinear.coordinateRepresentation K GQ) ht) =
        (UnitCharacterImage.laurentSchemeIso GQ (TriangularCharacters.character GQ
          (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
          (SchemeLinear.coordinateRepresentation K GQ) ht)).inv →
      ∀ (θ : L →ₐc[K] MonoidAlgebra K (Multiplicative
          (Fin (UnitCharacterImage.latticeRank GQ (TriangularCharacters.character GQ
            (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
            (SchemeLinear.coordinateRepresentation K GQ) ht)) → ℤ)))
        (hθ : Function.Surjective θ),
      affineMap (θ : L →ₐ[K] MonoidAlgebra K (Multiplicative
          (Fin (UnitCharacterImage.latticeRank GQ (TriangularCharacters.character GQ
            (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
            (SchemeLinear.coordinateRepresentation K GQ) ht)) → ℤ))) =
        σ ≫ BorelQuotientGeometry.inclusion L I →
      torusCommHopfAlgProperty K
        (FiniteTypeCommHopfAlgCat.quotient
          ⟨L.obj, (finiteTypeCommHopfAlgProperty_iff L.obj).2 inferInstance⟩
          (HopfIdeal.kerOfSurjective θ hθ)) →
      ∀ T : HopfIdeal K L, HopfIdeal.IsMaximalTorus K L.obj T → I ≤ T →
        ∃ a : WithConv (L →ₐ[K] K),
          a ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) I
              (CommAlgCat.of K K) ∧
            T.conjugate a = HopfIdeal.kerOfSurjective θ hθ := by
  letI := BorelQuotientGeometry.smooth hI
  letI := BorelQuotientGeometry.connectedSpace hI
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
  intro σ hσm hσq θ hθ hθσ hJ T hT hIT
  -- The input torus `T = ker π` and its group map into `GQ`.
  obtain ⟨X, hX, π, hπ, hker⟩ := LocalDensityMass.Foundations.ReductiveGroups.exists_torusSurjection_of_isMaximalTorus L hT
  subst hker
  haveI : IsMulTorsionFree X := BorelTorusDictionary.torus_isMulTorsionFree L π hπ hT
  -- series conjugacy theorem at the reference section, composed with `iB`.
  have hC3 := conj_of_section GQ c ht (BorelTorusDictionary.torus_hΔ (K := K) (X := X))
    (BorelTorusDictionary.torusMap L I π hπ hIT) (BorelTorusDictionary.torusMap_isMonHom L I π hπ hIT)
    σ hσm hσq
  obtain ⟨u, hu⟩ := hC3
  haveI := BorelQuotientGeometry.inclusion_isMonHom L I
  have hc := hu (BorelQuotientGeometry.inclusion L I)
  rw [BorelTorusDictionary.torusMap_inclusion, ← hθσ] at hc
  exact ambient_conjugate_eq L I θ hθ hJ π hπ hT u _ hc

set_option maxHeartbeats 800000 in
/-- **The reference comparison** (characteristic two). The reference torus data are extended in the same existential by: every maximal torus `T ≥ I` has a point `a ∈ I(K)` with
`T.conjugate a = ker θ` (whole Hopf ideals; `J = ker θ` is chosen before any torus). -/
theorem exists_reference_comparison [CharP K 2] (hI : HopfIdeal.IsBorelCandidate K L I) :
    letI := BorelQuotientGeometry.smooth hI
    letI := BorelQuotientGeometry.connectedSpace hI
    letI := BorelQuotientGeometry.points_isSolvable hI
    ∃ N : ℕ, ∃ c : Basis (Fin N) K (AffineCoordinateModel.space K GQ),
    ∃ ht : ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ GQ),
      TriangularPoints.upper (TriangularCharacters.arrays GQ
        (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
        (SchemeLinear.coordinateRepresentation K GQ) X p).matrix ∧
      TriangularPoints.upper (TriangularCharacters.arrays GQ
        (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
        (SchemeLinear.coordinateRepresentation K GQ) X p).inverse,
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
      ∃ σ : AffineEtaleReduction.affine (A := K) (MonoidAlgebra K (Multiplicative
          (Fin (UnitCharacterImage.latticeRank GQ (TriangularCharacters.character GQ
            (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
            (SchemeLinear.coordinateRepresentation K GQ) ht)) → ℤ))) ⟶ GQ,
        IsMonHom σ ∧ Mono σ ∧ IsClosedImmersion σ.left ∧
          σ ≫ UnitCharacterImage.projection GQ (TriangularCharacters.character GQ
            (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
            (SchemeLinear.coordinateRepresentation K GQ) ht) =
            (UnitCharacterImage.laurentSchemeIso GQ (TriangularCharacters.character GQ
              (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
              (SchemeLinear.coordinateRepresentation K GQ) ht)).inv ∧
        ∃ θ : L →ₐc[K] MonoidAlgebra K (Multiplicative
            (Fin (UnitCharacterImage.latticeRank GQ (TriangularCharacters.character GQ
              (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
              (SchemeLinear.coordinateRepresentation K GQ) ht)) → ℤ)),
        ∃ hθ : Function.Surjective θ,
          affineMap (θ : L →ₐ[K] MonoidAlgebra K (Multiplicative
              (Fin (UnitCharacterImage.latticeRank GQ (TriangularCharacters.character GQ
                (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
                (SchemeLinear.coordinateRepresentation K GQ) ht)) → ℤ))) =
            σ ≫ BorelQuotientGeometry.inclusion L I ∧
          torusCommHopfAlgProperty K
            (FiniteTypeCommHopfAlgCat.quotient
              ⟨L.obj, (finiteTypeCommHopfAlgProperty_iff L.obj).2 inferInstance⟩
              (HopfIdeal.kerOfSurjective θ hθ)) ∧
          ∀ T : HopfIdeal K L, HopfIdeal.IsMaximalTorus K L.obj T → I ≤ T →
            ∃ a : WithConv (L →ₐ[K] K),
              a ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) I
                  (CommAlgCat.of K K) ∧
                T.conjugate a = HopfIdeal.kerOfSurjective θ hθ := by
  letI := BorelQuotientGeometry.smooth hI
  letI := BorelQuotientGeometry.connectedSpace hI
  letI := BorelQuotientGeometry.points_isSolvable hI
  have hC4b := BorelTorusDictionary.exists_reference_torus L I hI
  obtain ⟨N, c, ht, hσ⟩ := hC4b
  refine ⟨N, c, ht, ?_⟩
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
  obtain ⟨σ, hσm, hσmono, hσc, hσq, θ, hθ, hθσ, hJ⟩ := hσ
  exact ⟨σ, hσm, hσmono, hσc, hσq, θ, hθ, hθσ, hJ,
    comparison_of_reference L I hI c ht σ hσm hσq θ hθ hθσ hJ⟩

set_option maxHeartbeats 800000 in
/-- **One reference for all maximal tori** (characteristic two): a Hopf ideal `J` such that every maximal
torus `T ≥ I` is conjugate to `J` by a point of `I(K)`. -/
theorem exists_reference_conj [CharP K 2] (hI : HopfIdeal.IsBorelCandidate K L I) :
    ∃ J : HopfIdeal K L, ∀ T : HopfIdeal K L, HopfIdeal.IsMaximalTorus K L.obj T → I ≤ T →
      ∃ a : WithConv (L →ₐ[K] K),
        a ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) I
            (CommAlgCat.of K K) ∧
          T.conjugate a = J := by
  letI := BorelQuotientGeometry.smooth hI
  letI := BorelQuotientGeometry.connectedSpace hI
  letI := BorelQuotientGeometry.points_isSolvable hI
  have hC4b := BorelTorusDictionary.exists_reference_torus L I hI
  obtain ⟨N, c, ht, hσ⟩ := hC4b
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
  obtain ⟨σ, hσm, -, -, hσq, θ, hθ, hθσ, hJ⟩ := hσ
  exact ⟨HopfIdeal.kerOfSurjective θ hθ, comparison_of_reference L I hI c ht σ hσm hσq θ hθ hθσ hJ⟩

/-- **Conjugacy in one Borel subgroup** (characteristic two). For for every Borel `B'` and
maximal tori `T₁ T₂ ≥ B'`, some `b ∈ B'(K)` has `T₁.conjugate b = T₂` (`b := a₂⁻¹ * a₁` from one reference). -/
theorem hI2_of_charTwo [CharP K 2] :
    ∀ B' T₁ T₂ : HopfIdeal K L, HopfIdeal.IsBorelOverAlgClosed K L B' →
      HopfIdeal.IsMaximalTorus K L.obj T₁ → HopfIdeal.IsMaximalTorus K L.obj T₂ →
      B' ≤ T₁ → B' ≤ T₂ →
      ∃ b : WithConv (L →ₐ[K] K),
        b ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) B'
          (CommAlgCat.of K K) ∧
          T₁.conjugate b = T₂ := by
  intro B' T₁ T₂ hB hT₁ hT₂ h₁ h₂
  have hc : HopfIdeal.IsBorelCandidate K L B' :=
    ((HopfIdeal.isBorelOverAlgClosed_iff K L B').mp hB).2.prop
  obtain ⟨J, hJall⟩ := exists_reference_conj L B' hc
  obtain ⟨a₁, ha₁, e₁⟩ := hJall T₁ hT₁ h₁
  obtain ⟨a₂, ha₂, e₂⟩ := hJall T₂ hT₂ h₂
  refine ⟨a₂⁻¹ * a₁, Subgroup.mul_mem _ (Subgroup.inv_mem _ ha₂) ha₁, ?_⟩
  rw [HopfIdeal.conjugate_mul, e₁, ← e₂]
  exact HopfIdeal.conjugate_inv_conjugate T₂ a₂

end Borel

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelTorusComparison
