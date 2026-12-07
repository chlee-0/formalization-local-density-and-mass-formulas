import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.GenericTorusSection
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.SpecHopfGroup
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.AffinePointsConvolution
import TauCeti.Algebra.AlgebraicGroup.Borel.Basic

/-! # The geometry of a Borel candidate quotient (background for Milne 17.61)

Setting: a field `K`, a finite-type commutative Hopf algebra `L` over `K` and ANY Hopf ideal `I`; the
TauCeti quotient `Q := L/I`, `G := affine Q` with `specGroup`, and the inclusion
`iB := affineMap (L → Q)`.

* `quotientMap`, `quotientMap_surjective`, `quotientMap_counit`, `quotientMap_comul`: the quotient algebra map is surjective and intertwines counit and comultiplication.
* `inclusion`, `inclusion_isMonHom`, `inclusion_closed`, `inclusion_mono`: `iB` is a closed monomorphic
 group map, for every `I`.
* `isAffine`, `locallyOfFiniteType`: geometry of `G` for every `I` (`Q` is of finite type).
* `valueMap`, `pointsHom`, `pointsHom_injective`: the terminal points of `affine C` (any commutative
 Hopf algebra `C`) embed as a group into the convolution points with values in `AlgebraicClosure K`.
* `smooth`, `connectedSpace`, `points_isSolvable`: for a Borel CANDIDATE `I` (smooth, geometrically
 connected, geometrically solvable points), `G` is smooth and connected, and its group of terminal
 points is solvable.
* `exists_torus_section` (`[IsAlgClosed K]`, `[CharP K 2]`, Borel candidate `I`):
 `exists_torus_section` for this `G`, with its conclusion verbatim.

The torus section uses characteristic two. The other results hold in arbitrary characteristic. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory TauCeti
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelQuotientGeometry

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

section Points

variable {K : Type u} [Field K]

variable (C : Type u) [CommRing C] [HopfAlgebra K C]

/-- The value map `Γ(affine K) → K → AlgebraicClosure K`. -/
def valueMap : NaiveOrthogonal.globalRing (affine (A := K) K) →ₐ[K] AlgebraicClosure K :=
  (Algebra.ofId K (AlgebraicClosure K)).comp (NaiveOrthogonal.affineGlobalEquiv (A := K) K).toAlgHom

theorem valueMap_injective : Function.Injective (valueMap (K := K)) := by
  intro x y h
  have h' : algebraMap K (AlgebraicClosure K) (NaiveOrthogonal.affineGlobalEquiv (A := K) K x) =
      algebraMap K (AlgebraicClosure K) (NaiveOrthogonal.affineGlobalEquiv (A := K) K y) := h
  exact (NaiveOrthogonal.affineGlobalEquiv (A := K) K).injective
    ((algebraMap K (AlgebraicClosure K)).injective h')

/-- **Terminal points as convolution points.** Precompose by field-only
`ComponentAffine.sameFieldTestIso.hom`, read the points of
`affine C` over `affine K` as convolution points (`pointsMulEquiv` with `specGroup`), and push the
values to `AlgebraicClosure K`. -/
def pointsHom :
    (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ affine (A := K) C) →*
      WithConv (C →ₐ[K] AlgebraicClosure K) :=
  (AlgHom.mapValue (H := C) (valueMap (K := K))).comp
    ((LocalDensityMass.Foundations.ReductiveGroups.pointsMulEquiv C
        (LocalDensityMass.Foundations.ReductiveGroups.comultiplication_specGroup C)
        (affine (A := K) K)).toMonoidHom.comp
      { toFun := fun p => (ComponentAffine.sameFieldTestIso (k := K)).hom ≫ p
        map_one' := MonObj.comp_one _
        map_mul' := fun p q => MonObj.comp_mul _ _ _ })

theorem pointsHom_injective : Function.Injective (pointsHom (K := K) C) := by
  intro p q h
  have h1 := AlgHom.mapValue_injective (H := C) (valueMap_injective (K := K)) h
  have h2 := (LocalDensityMass.Foundations.ReductiveGroups.pointsMulEquiv C
    (LocalDensityMass.Foundations.ReductiveGroups.comultiplication_specGroup C) (affine (A := K) K)).injective h1
  exact (cancel_epi (ComponentAffine.sameFieldTestIso (k := K)).hom).mp h2

end Points

section Quotient

variable {K : Type u} [Field K] (L : FiniteTypeCommHopfAlgCat.{u, u} K) (I : HopfIdeal K L)

/-- The literal quotient algebra map `L → L/I`. -/
def quotientMap : L →ₐ[K] FiniteTypeCommHopfAlgCat.quotient L I :=
  (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient L I) :
    L →ₐ[K] FiniteTypeCommHopfAlgCat.quotient L I)

theorem quotientMap_surjective : Function.Surjective (quotientMap L I) := by
  intro x
  obtain ⟨h, hh⟩ := _root_.CommHopfAlgCat.mkQuotient_surjective L.obj I x
  exact ⟨h, hh⟩

theorem quotientMap_counit :
    (Bialgebra.counitAlgHom K (FiniteTypeCommHopfAlgCat.quotient L I)).comp (quotientMap L I) =
      Bialgebra.counitAlgHom K L :=
  BialgHom.counitAlgHom_comp (FiniteTypeCommHopfAlgCat.toBialgHom
    (FiniteTypeCommHopfAlgCat.mkQuotient L I))

theorem quotientMap_comul :
    (Bialgebra.comulAlgHom K (FiniteTypeCommHopfAlgCat.quotient L I)).comp (quotientMap L I) =
      (Algebra.TensorProduct.map (quotientMap L I) (quotientMap L I)).comp
        (Bialgebra.comulAlgHom K L) :=
  (BialgHom.map_comp_comulAlgHom (FiniteTypeCommHopfAlgCat.toBialgHom
    (FiniteTypeCommHopfAlgCat.mkQuotient L I))).symm

/-- The literal inclusion `iB : affine (L/I) ⟶ affine L`. -/
def inclusion : affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I) ⟶ affine (A := K) L :=
  affineMap (quotientMap L I)

/-- `iB` is a group map of the Spec groups. -/
theorem inclusion_isMonHom : IsMonHom (inclusion L I) :=
  LocalDensityMass.Foundations.ReductiveGroups.isMonHom_affineMap_of_bialgHom _ _ (quotientMap L I)
    (quotientMap_counit L I) (quotientMap_comul L I)

/-- `iB` is a closed immersion. -/
theorem inclusion_closed : IsClosedImmersion (inclusion L I).left :=
  IsClosedImmersion.spec_of_surjective _ (quotientMap_surjective L I)

/-- `iB` is a monomorphism. -/
theorem inclusion_mono : Mono (inclusion L I) := by
  haveI := inclusion_closed L I
  exact Over.mono_of_mono_left _

/-- The underlying scheme of `affine (L/I)` is affine. -/
theorem isAffine : IsAffine (affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I)).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- `affine (L/I)` is locally of finite type over `K`. -/
theorem locallyOfFiniteType :
    LocallyOfFiniteType (affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I)).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

variable {L I}

/-- A Borel candidate quotient is smooth. -/
theorem smooth (hI : HopfIdeal.IsBorelCandidate K L I) :
    Smooth (affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I)).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr ((smoothCommHopfAlgProperty_iff _).mp hI.smooth)

/-- A Borel candidate quotient is connected. -/
theorem connectedSpace (hI : HopfIdeal.IsBorelCandidate K L I) :
    ConnectedSpace (affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I)).left :=
  geometricallyConnectedCommHopfAlgProperty.connectedSpace (k := K) hI.geometricallyConnected

/-- A Borel candidate quotient has a solvable group of terminal points: they embed into the
geometric points (`pointsHom`), which form a solvable group. -/
theorem points_isSolvable (hI : HopfIdeal.IsBorelCandidate K L I) :
    Group.IsSolvable (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶
      affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I)) := by
  haveI : Group.IsSolvable (WithConv (FiniteTypeCommHopfAlgCat.quotient L I →ₐ[K] AlgebraicClosure K)) :=
    (geometricallySolvablePointsCommHopfAlgProperty_iff _ _).mp hI.geometricallySolvable
  exact Group.isSolvable_of_isSolvable_injective (pointsHom_injective _)

end Quotient

section Section

variable {K : Type u} [Field K] [IsAlgClosed K] (L : FiniteTypeCommHopfAlgCat.{u, u} K)
  (I : HopfIdeal K L)

local notation "GQ" => affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I)

local instance borelIsAffine :
    IsAffine (affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I)).left :=
  isAffine L I
local instance borelFiniteType :
    LocallyOfFiniteType (affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I)).hom :=
  locallyOfFiniteType L I

local instance borelCoordinateGroup : GrpObj (affine (A := K) (NaiveOrthogonal.globalRing GQ)) :=
  AffineCoordinateModel.coordinateGroup K GQ
local instance borelCoordinateFinite : Algebra.FiniteType K (NaiveOrthogonal.globalRing GQ) :=
  AffineCoordinateModel.coordinateFinite K GQ
local instance borelScalarGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0

/-- **The torus section of a Borel candidate quotient** (characteristic two):
`exists_torus_section` for `G = affine (L/I)`, whose binders are supplied above. -/
theorem exists_torus_section [CharP K 2] (hI : HopfIdeal.IsBorelCandidate K L I) :
    letI := smooth hI
    letI := connectedSpace hI
    letI := points_isSolvable hI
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
              (SchemeLinear.coordinateRepresentation K GQ) ht)).inv := by
  letI := smooth hI
  letI := connectedSpace hI
  letI := points_isSolvable hI
  exact GenericTorusSection.exists_torus_section GQ

end Section

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelQuotientGeometry
