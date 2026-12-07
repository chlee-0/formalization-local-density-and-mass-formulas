import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.SeriesEndpoints
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.LaurentComultiplication
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagFaithfulDiagonalProjection

/-! # A section of the diagonal projection of a Borel subgroup (background for Milne 17.61)

* Transport (`Field k`; `e : X ≃* Y` with `X : Type u`, `Y : Type`): `domIso e : affine k[X] ≅ affine k[Y]`
 from `MonoidAlgebra.domCongr`; `transportGroup e` moves the GIVEN group on `affine k[Y]` to `affine k[X]`
 (`GrpObj.ofIso`); both directions of `domIso e` are group maps; `transport_hΔ`: Mathlib's
 comultiplication transports. The transport uses `e := uliftMulEquiv` (`MulEquiv.ulift` into the universe of `k`). No new group on `affine k[Y]`.
* `consumer_torus_section`: in context of the faithful diagonal projection (source-quotient Borel `B`, its faithful diagonal projection `qF`, Laurent torus `RF` with
 `laurentGroup`), there is `σ : affine RF ⟶ B` with `IsMonHom σ`, `Mono σ`, `IsClosedImmersion σ.left`
 and `σ ≫ qF = LaurentIso.inv`. The proof uses characteristic two of `κ`, the closed unitriangular factor `f`
 with its whole array law, flatness/surjectivity of `qF`, the Candidate group/affine/smooth instances,
 `laurent_hΔ`; `torus_section` on `ULift` of the lattice (`e := uliftMulEquiv`); closedness because `σ` is a
 section of the morphism of affine schemes `qF ≫ LaurentIso.hom` (Mathlib `IsClosedImmersion.of_comp`).

The section is constructed in characteristic two. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ConsumerTorusSection

universe u

attribute [local instance] Over.cartesianMonoidalCategory

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupConsumerTorusSection {X : Type u} [CommGroup X] :
    Monoid X :=
  CommMonoid.toMonoid

section Transport

/-- The `ULift` equivalence of a character group in `Type`, lifted to the universe `u` (used for the Laurent lattice). -/
def uliftMulEquiv (Z : Type) [CommGroup Z] : ULift.{u} Z ≃* Z := MulEquiv.ulift


variable {k : Type u} [Field k] {X : Type u} [CommGroup X] {Y : Type} [CommGroup Y] (e : X ≃* Y)

/-- The group-algebra identification `k[X] ≃ k[Y]` along a `MulEquiv` of character groups. -/
def domAlgEquiv : MonoidAlgebra k X ≃ₐ[k] MonoidAlgebra k Y :=
  MonoidAlgebra.domCongr k k e

/-- The affine identification `affine k[X] ≅ affine k[Y]`. -/
def domIso :
    affine (A := k) (MonoidAlgebra k X) ≅ affine (A := k) (MonoidAlgebra k Y) where
  hom := affineMap (domAlgEquiv (k := k) e).symm.toAlgHom
  inv := affineMap (domAlgEquiv (k := k) e).toAlgHom
  hom_inv_id := by
    rw [← affineMap_comp]
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (((domAlgEquiv (k := k) e).symm.toAlgHom.comp
      (domAlgEquiv (k := k) e).toAlgHom).toRingHom)) = _
    have : (domAlgEquiv (k := k) e).symm.toAlgHom.comp (domAlgEquiv (k := k) e).toAlgHom =
        AlgHom.id k _ := by ext; simp
    rw [this]
    exact Spec.map_id _
  inv_hom_id := by
    rw [← affineMap_comp]
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (((domAlgEquiv (k := k) e).toAlgHom.comp
      (domAlgEquiv (k := k) e).symm.toAlgHom).toRingHom)) = _
    have : (domAlgEquiv (k := k) e).toAlgHom.comp (domAlgEquiv (k := k) e).symm.toAlgHom =
        AlgHom.id k _ := by ext; simp
    rw [this]
    exact Spec.map_id _

variable [GrpObj (affine (A := k) (MonoidAlgebra k Y))]

/-- The GIVEN group on `affine k[Y]`, transported to `affine k[X]` (`GrpObj.ofIso`). -/
abbrev transportGroup : GrpObj (affine (A := k) (MonoidAlgebra k X)) :=
  GrpObj.ofIso (domIso (k := k) e).symm

theorem transportIso_inv_isMonHom :
    letI := transportGroup (k := k) e
    IsMonHom (domIso (k := k) e).inv := by
  letI := transportGroup (k := k) e
  exact inferInstanceAs (IsMonHom (domIso (k := k) e).symm.hom)

theorem transportIso_hom_isMonHom :
    letI := transportGroup (k := k) e
    IsMonHom (domIso (k := k) e).hom := by
  letI := transportGroup (k := k) e
  haveI : IsMonHom (domIso (k := k) e).symm.hom := transportIso_inv_isMonHom (k := k) e
  exact CategoryTheory.instIsMonHomInvOfHom (domIso (k := k) e).symm

/-- The transported product, on every test. -/
theorem transport_mul {T : Type u} [CommRing T] [Algebra k T]
    (x y : affine (A := k) T ⟶ affine (A := k) (MonoidAlgebra k X)) :
    letI := transportGroup (k := k) e
    x * y = ((x ≫ (domIso (k := k) e).hom) * (y ≫ (domIso (k := k) e).hom)) ≫
      (domIso (k := k) e).inv := by
  letI := transportGroup (k := k) e
  haveI : IsMonHom (domIso (k := k) e).inv := transportIso_inv_isMonHom (k := k) e
  rw [MonObj.mul_comp]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The canonical coproduct transports**: if the GIVEN group on `affine k[Y]` has Mathlib's
comultiplication, so does the transported group on `affine k[X]`. -/
theorem transport_hΔ
    (hΔ : comultiplication (A := k) (MonoidAlgebra k Y) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k Y)) :
    letI := transportGroup (k := k) e
    comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X) := by
  letI := transportGroup (k := k) e
  set R := MonoidAlgebra k X
  set φ := domAlgEquiv (k := k) e
  have hz : ∀ z : affine (A := k) (R ⊗[k] R) ⟶ affine (A := k) (MonoidAlgebra k Y),
      coordinates R (z ≫ (domIso (k := k) e).inv) = (coordinates _ z).comp φ.toAlgHom := by
    intro z
    have : z ≫ (domIso (k := k) e).inv = affineMap ((coordinates _ z).comp φ.toAlgHom) := by
      rw [affineMap_comp, affineMap_coordinates]
      rfl
    rw [this, coordinates_affineMap]
  have hl : coordinates (MonoidAlgebra k Y)
      (affineMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R) ≫ (domIso (k := k) e).hom) =
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R).comp φ.symm.toAlgHom := by
    change coordinates _ (affineMap _ ≫ affineMap _) = _
    rw [← affineMap_comp, coordinates_affineMap]
  have hr : coordinates (MonoidAlgebra k Y)
      (affineMap (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R) ≫ (domIso (k := k) e).hom) =
      (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R).comp φ.symm.toAlgHom := by
    change coordinates _ (affineMap _ ≫ affineMap _) = _
    rw [← affineMap_comp, coordinates_affineMap]
  unfold comultiplication
  rw [transport_mul, hz, coordinates_mul, hl, hr, hΔ]
  apply MonoidAlgebra.algHom_ext
  · intro m
    simp [φ, domAlgEquiv, Algebra.TensorProduct.tmul_mul_tmul]
  · exact Subsingleton.elim _ _

end Transport

section Consumer

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] BasedLattice.graphChartCentralQGroup BasedLattice.graphChartCentralQAffine BasedLattice.graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] BasedLattice.graphChartFieldQGroup BasedLattice.graphChartFieldQAffine BasedLattice.graphChartFieldQFT
local notation "B0" => L.quotientFieldBorel D m hm K
local notation "B" => BorelSubgroup.Candidate.object (B0)
local instance faithfulProjectionBorelFiniteCTS : LocallyOfFiniteType (B).hom := by
  rw [← (B0).inclusion.w]
  infer_instance
local instance faithfulProjectionBorelSolvableCTS : Group.IsSolvable
    (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ B) := (B0).series.points _
local instance faithfulProjectionBorelCoordinateGroupCTS : GrpObj
    (AffineEtaleReduction.affine (A := K) (NaiveOrthogonal.globalRing B)) :=
  AffineCoordinateModel.coordinateGroup K B
local instance faithfulProjectionBorelCoordinateFiniteCTS : Algebra.FiniteType K (NaiveOrthogonal.globalRing B) :=
  AffineCoordinateModel.coordinateFinite K B
local notation "bF" => AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing B)
local instance faithfulImageScalarGroupCTS : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0
section FaithfulImage
variable {N : ℕ} (c : Basis (Fin N) K (AffineCoordinateModel.space K (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K))))
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K))),
    TriangularPoints.upper (TriangularCharacters.arrays (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)) (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)))) c
      (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)) (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)))) c
      (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).inverse)
local notation "rF" => L.quotientFieldBorelFaithfulRepresentation D m hm K
local notation "JF" => L.quotientFieldBorelFaithfulJointKernel D m hm K c ht
local notation "χF" => L.quotientFieldBorelFaithfulDiagonalCharacter D m hm K c ht
local instance faithfulImageCharacterGroupCTS (i : Fin N) : IsMonHom (χF i) :=
  L.quotientFieldBorelFaithfulDiagonalCharacter_group D m hm K c ht i
local notation "AF" => L.quotientFieldBorelFaithfulDiagonalAlgebra D m hm K c ht
local instance faithfulImageGroupCTS : GrpObj (AffineEtaleReduction.affine (A := K) AF) :=
  L.quotientFieldBorelFaithfulDiagonalGroup D m hm K c ht
local notation "qF" => L.quotientFieldBorelFaithfulDiagonalProjection D m hm K c ht
local instance faithfulImageProjectionGroupCTS : IsMonHom qF :=
  L.quotientFieldBorelFaithfulDiagonalProjection_group D m hm K c ht
local instance faithfulImageKernelGroupCTS : GrpObj (GroupSchemeKernel.object qF) :=
  GroupSchemeKernel.groupObject qF
local instance faithfulImageJointGroupCTS : GrpObj (JF).object := (JF).group
local instance faithfulImageUTGroupCTS : GrpObj (Unitriangular.object K N) := Unitriangular.groupObject K N
local instance faithfulLaurentDomainCTS : IsDomain (UnitCharacterImage.algebra B χF) :=
  L.quotientFieldBorelFaithfulDiagonal_domain D m hm K c ht
local notation "rFdim" => UnitCharacterImage.latticeRank B χF
local notation "RF" => MonoidAlgebra K (Multiplicative (Fin rFdim → ℤ))
local instance faithfulLaurentGroupCTS : GrpObj (AffineEtaleReduction.affine (A := K) RF) :=
  UnitCharacterImage.laurentGroup B χF

/-- **A section of the diagonal projection of a Borel subgroup** (characteristic two, over `κ`):
a monomorphic closed group map `σ : affine RF ⟶ B` with `σ ≫ qF = LaurentIso.inv`. -/
theorem consumer_torus_section :
    ∃ σ : AffineEtaleReduction.affine (A := K) RF ⟶ B,
      IsMonHom σ ∧ Mono σ ∧ IsClosedImmersion σ.left ∧
        σ ≫ qF = (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).inv := by
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  -- The closed UT factor of the whole kernel, with its array law on every test.
  obtain ⟨_, f, _, _, _, _, _, hfc, hfm, _, hf⟩ :=
    L.quotientFieldBorelFaithfulDiagonal_kernel_closed_factor D m hm K c ht
  haveI := hfc
  haveI := hfm
  obtain ⟨hflat, hsurj, -⟩ :=
    L.quotientFieldBorelFaithfulDiagonalProjection_flat_surjective D m hm K c ht
  haveI := hflat
  haveI := hsurj
  obtain ⟨hLh, hLi, -, -, -⟩ :=
    L.quotientFieldBorelFaithfulDiagonalLaurent_operations D m hm K c ht
  haveI := hLh
  haveI := hLi
  -- Laurent group has Mathlib's coproduct; transport it along `MulEquiv.ulift`.
  have hΔY := LaurentComultiplication.laurent_hΔ B χF
  letI := transportGroup (k := K) (uliftMulEquiv (Multiplicative (Fin rFdim → ℤ)))
  have hΔX := transport_hΔ (k := K) (uliftMulEquiv (Multiplicative (Fin rFdim → ℤ))) hΔY
  haveI hUh : IsMonHom (domIso (k := K) (uliftMulEquiv (Multiplicative (Fin rFdim → ℤ)))).hom := transportIso_hom_isMonHom (k := K) (uliftMulEquiv (Multiplicative (Fin rFdim → ℤ)))
  haveI hUi : IsMonHom (domIso (k := K) (uliftMulEquiv (Multiplicative (Fin rFdim → ℤ)))).inv := transportIso_inv_isMonHom (k := K) (uliftMulEquiv (Multiplicative (Fin rFdim → ℤ)))
  -- The torus `t : D(ULift) ⟶ affine AF`, an isomorphism onto the diagonal image.
  let t := (domIso (k := K) (uliftMulEquiv (Multiplicative (Fin rFdim → ℤ)))).hom ≫
    (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).inv
  haveI : IsMonHom t := CategoryTheory.instIsMonHomComp _ _
  haveI : Mono t := mono_comp _ _
  -- Series endpoint comparison on the Borel, projection, factor and representation.
  obtain ⟨σ0, hσ0, hm0, htri⟩ :=
    SeriesEndpoints.torus_section (q := qF) (f := f) (b := bF) (c := c) (ρ := rF) (ht := ht)
      (hf := hf) hΔX t
  haveI := hσ0
  haveI := hm0
  have hcomp : ((domIso (k := K) (uliftMulEquiv (Multiplicative (Fin rFdim → ℤ)))).inv ≫ σ0) ≫ qF =
      (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).inv := by
    rw [Category.assoc, htri]
    exact Iso.inv_hom_id_assoc _ _
  refine ⟨(domIso (k := K) (uliftMulEquiv (Multiplicative (Fin rFdim → ℤ)))).inv ≫ σ0,
    CategoryTheory.instIsMonHomComp _ _, mono_comp _ _, ?_, hcomp⟩
  -- Closedness: a section of the morphism of affine schemes `qF ≫ LaurentIso.hom`.
  haveI : IsAffine (AffineEtaleReduction.affine (A := K) RF).left := inferInstanceAs (IsAffine (Spec _))
  have hsec : ((domIso (k := K) (uliftMulEquiv (Multiplicative (Fin rFdim → ℤ)))).inv ≫ σ0) ≫
      (qF ≫ (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).hom) = 𝟙 _ := by
    rw [← Category.assoc, hcomp, Iso.inv_hom_id]
  have hleft := congrArg (fun φ => φ.left) hsec
  simp only [Over.comp_left, Over.id_left] at hleft
  haveI : IsClosedImmersion (((domIso (k := K) (uliftMulEquiv (Multiplicative (Fin rFdim → ℤ)))).inv ≫ σ0).left ≫
      (qF ≫ (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).hom).left) := by
    simp only [Over.comp_left] at hleft ⊢
    rw [hleft]
    infer_instance
  exact IsClosedImmersion.of_comp _
    (qF ≫ (L.quotientFieldBorelFaithfulDiagonalLaurentIso D m hm K c ht).hom).left

end FaithfulImage

end Consumer

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ConsumerTorusSection
