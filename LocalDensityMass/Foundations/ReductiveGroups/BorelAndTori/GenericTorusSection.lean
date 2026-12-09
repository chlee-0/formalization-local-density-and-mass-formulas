import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.ConsumerTorusSection

/-! # The torus section of a GENERIC smooth connected (solvable) group (background for Milne 17.61)

Context: `k` algebraically closed, `G` an affine group over `k`, locally of finite type, smooth and
connected. `b` is the finite coordinate basis and `r := SchemeLinear.coordinateRepresentation k G` the
faithful coordinate representation. For every `N`, `c` and `ht` (both arrays upper on every test):
`χ := TriangularCharacters.character G b c r ht`, `q := UnitCharacterImage.projection G χ` with the image group, `R` the Laurent algebra of `latticeRank G χ` with `UnitCharacterImage.laurentGroup`.

* `algebra_isDomain`: the image algebra is a domain (`G` is integral by `ambient_integral`).
* `torus_section_of_triangular` (`[CharP k 2]`): `σ : affine R ⟶ G` with `IsMonHom σ`, `Mono σ`,
 `IsClosedImmersion σ.left` and `σ ≫ q = (laurentSchemeIso G χ).inv`. This is torus section's conclusion for an
 arbitrary such `G`. Internal, from generic suppliers only: closedness of `r`, the closed UT factor of the
 whole kernel with its array law (`TriangularCharacters.image_kernel_closed_factor`), flatness and
 surjectivity of `q`, both group-map directions of the Laurent iso, `laurent_hΔ` transported along
 `uliftMulEquiv`, `torus_section`, and closedness of a section of `q ≫ laurentSchemeIso.hom`.
* `exists_torus_section` (`[CharP k 2]`, solvable points): some `N`, `c`, `ht` from
 `SchemeLinear.solvable_coordinate_triangular_basis`, with the conclusion above. No uniqueness of `σ`, no maximality of the image. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.GenericTorusSection

open ConsumerTorusSection

universe u

attribute [local instance] Over.cartesianMonoidalCategory

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupGenericTorusSection {X : Type u} [CommGroup X] :
    Monoid X :=
  CommMonoid.toMonoid

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

/- The instance constants `generic*GTS` of this file are the single spelling of these instances for the
modules that use the torus section (`BorelQuotientGeometry`, `BorelTorusDictionary`, `BorelTorusComparison`,
`BorelPointsNilpotent`, `SolvableDiagonalKernel`, `BorelIntersectionKernelNormality`): they register them
with `attribute [local instance]` or pass them to `letI`, and declare no copies. A copy with the same body
but another name makes every application of a lemma unify the two constants. Only `genericDomainGTS` and
`genericLaurentGroupGTS` take `[Smooth G.hom]` and `[ConnectedSpace G.left]`. -/
local instance genericCoordinateGroupGTS :
    GrpObj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing G)) :=
  AffineCoordinateModel.coordinateGroup k G
local instance genericCoordinateFiniteGTS : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) :=
  AffineCoordinateModel.coordinateFinite k G
local instance genericScalarGroupGTS : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0

section Triangular

variable {N : ℕ} (c : Basis (Fin N) k (AffineCoordinateModel.space k G))
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G
      (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
      (SchemeLinear.coordinateRepresentation k G) X p).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G
      (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
      (SchemeLinear.coordinateRepresentation k G) X p).inverse)

local notation "bG" => AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)
local notation "rG" => SchemeLinear.coordinateRepresentation k G
local notation "χG" => TriangularCharacters.character G bG c rG ht

local instance genericCharacterGroupGTS (i : Fin N) : IsMonHom (χG i) :=
  TriangularCharacters.character_isMonHom G bG c rG ht i
local instance genericImageGroupGTS :
    GrpObj (AffineEtaleReduction.affine (A := k) (UnitCharacterImage.algebra G χG)) :=
  UnitCharacterImage.group G χG

local notation "qG" => UnitCharacterImage.projection G χG

local instance genericProjectionGroupGTS : IsMonHom qG := UnitCharacterImage.projection_group G χG
local instance genericKernelGroupGTS : GrpObj (GroupSchemeKernel.object qG) :=
  GroupSchemeKernel.groupObject qG
local instance genericUTGroupGTS : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

variable [Smooth G.hom] [ConnectedSpace G.left]

/-- The diagonal image algebra of the coordinate representation is a domain: `G` is integral
(smooth and connected over the closed field). -/
theorem algebra_isDomain : IsDomain (UnitCharacterImage.algebra G χG) := by
  haveI : IsIntegral G.left := CommutatorWords.ambient_integral G
  haveI : IsDomain (NaiveOrthogonal.globalRing G) := inferInstance
  exact UnitCharacterImage.algebra_domain G χG

local instance genericDomainGTS : IsDomain (UnitCharacterImage.algebra G χG) :=
  algebra_isDomain G c ht

local notation "rGdim" => UnitCharacterImage.latticeRank G χG
local notation "RG" => MonoidAlgebra k (Multiplicative (Fin rGdim → ℤ))

local instance genericLaurentGroupGTS : GrpObj (AffineEtaleReduction.affine (A := k) RG) :=
  UnitCharacterImage.laurentGroup G χG

/-- **The torus section of a generic smooth connected group** (characteristic two): a monomorphic closed
group map `σ : affine R ⟶ G` with `σ ≫ q = laurentSchemeIso.inv`, for every triangular basis `c`. -/
theorem torus_section_of_triangular [CharP k 2] :
    ∃ σ : AffineEtaleReduction.affine (A := k) RG ⟶ G,
      IsMonHom σ ∧ Mono σ ∧ IsClosedImmersion σ.left ∧
        σ ≫ qG = (UnitCharacterImage.laurentSchemeIso G χG).inv := by
  -- The closed UT factor of the whole kernel, with its array law on every test.
  haveI : IsClosedImmersion (rG).morphism.left := SchemeLinear.coordinateRepresentation_closed G
  obtain ⟨_, f, _, _, _, _, _, hfc, hfm, _, hf⟩ :=
    TriangularCharacters.image_kernel_closed_factor G bG c rG ht
  haveI := hfc
  haveI := hfm
  -- Flatness and surjectivity of the projection, from the integral (hence reduced) group.
  haveI : IsIntegral G.left := CommutatorWords.ambient_integral G
  haveI : IsDomain (NaiveOrthogonal.globalRing G) := inferInstance
  obtain ⟨hflat, hsurj⟩ := UnitCharacterImage.projection_flat_surjective G χG
  haveI := hflat
  haveI := hsurj
  obtain ⟨hLh, hLi⟩ := UnitCharacterImage.laurentSchemeIso_groups G χG
  haveI := hLh
  haveI := hLi
  -- The Laurent group has Mathlib's coproduct; transport it along `MulEquiv.ulift`.
  have hΔY := LaurentComultiplication.laurent_hΔ G χG
  letI := transportGroup (k := k) (uliftMulEquiv (Multiplicative (Fin rGdim → ℤ)))
  have hΔX := transport_hΔ (k := k) (uliftMulEquiv (Multiplicative (Fin rGdim → ℤ))) hΔY
  haveI hUh : IsMonHom (domIso (k := k) (uliftMulEquiv (Multiplicative (Fin rGdim → ℤ)))).hom :=
    transportIso_hom_isMonHom (k := k) (uliftMulEquiv (Multiplicative (Fin rGdim → ℤ)))
  haveI hUi : IsMonHom (domIso (k := k) (uliftMulEquiv (Multiplicative (Fin rGdim → ℤ)))).inv :=
    transportIso_inv_isMonHom (k := k) (uliftMulEquiv (Multiplicative (Fin rGdim → ℤ)))
  -- The torus `t : D(ULift) ⟶ affine (image algebra)`, an isomorphism onto the diagonal image.
  let t := (domIso (k := k) (uliftMulEquiv (Multiplicative (Fin rGdim → ℤ)))).hom ≫
    (UnitCharacterImage.laurentSchemeIso G χG).inv
  haveI : IsMonHom t := CategoryTheory.instIsMonHomComp _ _
  haveI : Mono t := mono_comp _ _
  -- series endpoint comparison on `G`, its projection, the closed factor and the coordinate representation.
  obtain ⟨σ0, hσ0, hm0, htri⟩ :=
    SeriesEndpoints.torus_section (q := qG) (f := f) (b := bG) (c := c) (ρ := rG) (ht := ht)
      (hf := hf) hΔX t
  haveI := hσ0
  haveI := hm0
  have hcomp : ((domIso (k := k) (uliftMulEquiv (Multiplicative (Fin rGdim → ℤ)))).inv ≫ σ0) ≫ qG =
      (UnitCharacterImage.laurentSchemeIso G χG).inv := by
    rw [Category.assoc, htri]
    exact Iso.inv_hom_id_assoc _ _
  refine ⟨(domIso (k := k) (uliftMulEquiv (Multiplicative (Fin rGdim → ℤ)))).inv ≫ σ0,
    CategoryTheory.instIsMonHomComp _ _, mono_comp _ _, ?_, hcomp⟩
  -- Closedness: a section of the morphism of affine schemes `q ≫ laurentSchemeIso.hom`.
  haveI : IsAffine (AffineEtaleReduction.affine (A := k) RG).left := inferInstanceAs (IsAffine (Spec _))
  have hsec : ((domIso (k := k) (uliftMulEquiv (Multiplicative (Fin rGdim → ℤ)))).inv ≫ σ0) ≫
      (qG ≫ (UnitCharacterImage.laurentSchemeIso G χG).hom) = 𝟙 _ := by
    rw [← Category.assoc, hcomp, Iso.inv_hom_id]
  have hleft := congrArg (fun φ => φ.left) hsec
  simp only [Over.comp_left, Over.id_left] at hleft
  haveI : IsClosedImmersion
      (((domIso (k := k) (uliftMulEquiv (Multiplicative (Fin rGdim → ℤ)))).inv ≫ σ0).left ≫
        (qG ≫ (UnitCharacterImage.laurentSchemeIso G χG).hom).left) := by
    simp only [Over.comp_left] at hleft ⊢
    rw [hleft]
    infer_instance
  exact IsClosedImmersion.of_comp _ (qG ≫ (UnitCharacterImage.laurentSchemeIso G χG).hom).left

end Triangular

variable [Smooth G.hom] [ConnectedSpace G.left]

/-- **Existence form** for a solvable `G`: the coordinate representation has a triangular basis
(`SchemeLinear.solvable_coordinate_triangular_basis`), and the torus section of
`torus_section_of_triangular` exists for it. -/
theorem exists_torus_section [CharP k 2]
    [Group.IsSolvable (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)] :
    ∃ N : ℕ, ∃ c : Basis (Fin N) k (AffineCoordinateModel.space k G),
    ∃ ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
      TriangularPoints.upper (TriangularCharacters.arrays G
        (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
        (SchemeLinear.coordinateRepresentation k G) X p).matrix ∧
      TriangularPoints.upper (TriangularCharacters.arrays G
        (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
        (SchemeLinear.coordinateRepresentation k G) X p).inverse,
      letI := genericCharacterGroupGTS G c ht
      letI := genericImageGroupGTS G c ht
      letI := genericDomainGTS G c ht
      letI := genericLaurentGroupGTS G c ht
      ∃ σ : AffineEtaleReduction.affine (A := k) (MonoidAlgebra k (Multiplicative
          (Fin (UnitCharacterImage.latticeRank G (TriangularCharacters.character G
            (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
            (SchemeLinear.coordinateRepresentation k G) ht)) → ℤ))) ⟶ G,
        IsMonHom σ ∧ Mono σ ∧ IsClosedImmersion σ.left ∧
          σ ≫ UnitCharacterImage.projection G (TriangularCharacters.character G
            (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
            (SchemeLinear.coordinateRepresentation k G) ht) =
            (UnitCharacterImage.laurentSchemeIso G (TriangularCharacters.character G
              (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
              (SchemeLinear.coordinateRepresentation k G) ht)).inv := by
  obtain ⟨N, c, ht⟩ := SchemeLinear.solvable_coordinate_triangular_basis G
  exact ⟨N, c, ht, torus_section_of_triangular G c ht⟩

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.GenericTorusSection
