import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelQuotientGeometry
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.TorusCharacterLattice
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineClosedCoordinateSurjectivity

/-! # The Borel torus dictionary (background for Milne 17.61)

Setting: a field `K`, `L : FiniteTypeCommHopfAlgCat K`, a Hopf ideal `I`, the literal quotient
`G = affine (L/I)` with `specGroup`, and Borel quotient geometry's closed group inclusion `iB`.

* Torus side (Field only; every `X`, every surjective `πT : L →ₐc[K] K[X]` with
  `I ≤ HopfIdeal.kerOfSurjective πT hπT` in the Hopf-ideal order, the form of `hBT`):
  `torusLift` (TauCeti `Bialgebra.Quotient.liftBialgHom` on the literal `L ⧸ I.toIdeal`),
  `torusMap = affineMap torusLift`, `torusMap_isMonHom`, `torusMap_closed`, `torusMap_mono`,
  `torusMap_inclusion : torusMap ≫ iB = affineMap πT`, `torus_hΔ` (the `hΔ` form for the specGroup),
  and with `[IsAlgClosed K]` and a maximal-torus kernel, `torus_isMulTorsionFree` (from character lattice theorem's free
  `ℤ`-module; the series conjugacy theorem `[IsMulTorsionFree X]` binder).
* Reference side (`[IsAlgClosed K]`, `[CharP K 2]`, Borel candidate `I`): `exists_reference_torus` returns
  ONE bundle `N, c, ht, σ` with Borel quotient geometry's exact properties, before any input torus, together with a
  bialgebra map `θ : L →ₐc[K] R` (R the literal Laurent algebra), `hθ : Function.Surjective θ`,
  `affineMap θ = σ ≫ iB`, and the torus property of `J := HopfIdeal.kerOfSurjective θ hθ` in the form
  `isMaximalTorus_iff` consumes at `H := L.obj` (rank zero included).

The reference section uses `[CharP K 2]`. The coordinate comparison and torus quotient use
`exists_bialgHom_of_closed` and `torus_of_laurent_surjective`, respectively. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory TauCeti
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelTorusDictionary

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

section Lattice

/-- Relabelling of the split-torus lattice `ULift (Fin n) →₀ ℤ` as `Fin n → ℤ`. -/
def latticeEquiv (n : ℕ) :
    Multiplicative (ULift.{u} (Fin n) →₀ ℤ) ≃* Multiplicative (Fin n → ℤ) :=
  AddEquiv.toMultiplicative ((Finsupp.domCongr Equiv.ulift).trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv)

/-- A free `ℤ`-module character group is torsion-free. -/
theorem isMulTorsionFree_of_free {X : Type u} [CommGroup X] (h : Module.Free ℤ (Additive X)) :
    IsMulTorsionFree X := by
  have := h
  have : HasUniqueDiv (Additive X) := HasUniqueDiv.of_isTorsionFree ℤ (Additive X)
  refine ⟨fun n hn a b _ hab => ?_⟩
  apply Additive.ofMul.injective
  apply HasUniqueDiv.nsmul_right_injective hn
  change Additive.ofMul (a ^ n) = Additive.ofMul (b ^ n)
  rw [hab]

end Lattice

section Torus

variable {K : Type u} [Field K] (L : FiniteTypeCommHopfAlgCat.{u, u} K) (I : HopfIdeal K L)
  {X : Type u} [CommGroup X] (πT : L →ₐc[K] MonoidAlgebra K X) (hπT : Function.Surjective πT)
  (hBT : I ≤ HopfIdeal.kerOfSurjective πT hπT)

/-- The input torus `πT` through the literal quotient `L ⧸ I` (a bialgebra map). -/
def torusLift : FiniteTypeCommHopfAlgCat.quotient L I →ₐc[K] MonoidAlgebra K X :=
  Bialgebra.Quotient.liftBialgHom I.toIdeal πT
    (fun _ ha => RingHom.mem_ker.mpr ((HopfIdeal.mem_kerOfSurjective πT hπT).mp (hBT ha)))

/-- The group map `affine K[X] ⟶ affine (L/I)` of the input torus. -/
def torusMap : affine (A := K) (MonoidAlgebra K X) ⟶
    affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I) :=
  affineMap (torusLift L I πT hπT hBT : FiniteTypeCommHopfAlgCat.quotient L I →ₐ[K] MonoidAlgebra K X)

/-- `torusMap` is a group map of the Spec groups. -/
theorem torusMap_isMonHom : IsMonHom (torusMap L I πT hπT hBT) :=
  LocalDensityMass.Foundations.ReductiveGroups.isMonHom_affineMap_of_bialgHom _ _
    (torusLift L I πT hπT hBT : FiniteTypeCommHopfAlgCat.quotient L I →ₐ[K] MonoidAlgebra K X)
    (BialgHom.counitAlgHom_comp (torusLift L I πT hπT hBT))
    (BialgHom.map_comp_comulAlgHom (torusLift L I πT hπT hBT)).symm

/-- The quotient lift is surjective. -/
theorem torusLift_surjective : Function.Surjective (torusLift L I πT hπT hBT) := by
  intro y
  obtain ⟨a, rfl⟩ := hπT y
  exact ⟨Ideal.Quotient.mk I.toIdeal a, rfl⟩

/-- `torusMap` is a closed immersion. -/
theorem torusMap_closed : IsClosedImmersion (torusMap L I πT hπT hBT).left :=
  IsClosedImmersion.spec_of_surjective _ (torusLift_surjective L I πT hπT hBT)

/-- `torusMap` is a monomorphism. -/
theorem torusMap_mono : Mono (torusMap L I πT hπT hBT) := by
  haveI := torusMap_closed L I πT hπT hBT
  exact Over.mono_of_mono_left _

/-- **The input torus factors through `iB`**: `torusMap ≫ iB = affineMap πT`. -/
theorem torusMap_inclusion :
    torusMap L I πT hπT hBT ≫ BorelQuotientGeometry.inclusion L I =
      affineMap (πT : L →ₐ[K] MonoidAlgebra K X) := by
  rw [torusMap, BorelQuotientGeometry.inclusion, ← affineMap_comp]
  congr 1

/-- The `hΔ` binder for the Spec group of `K[X]`. -/
theorem torus_hΔ :
    comultiplication (A := K) (MonoidAlgebra K X) = Bialgebra.comulAlgHom K (MonoidAlgebra K X) :=
  LocalDensityMass.Foundations.ReductiveGroups.comultiplication_specGroup (MonoidAlgebra K X)

/-- The series conjugacy theorem `[IsMulTorsionFree X]` binder for a maximal-torus kernel. -/
theorem torus_isMulTorsionFree [IsAlgClosed K]
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective πT hπT)) :
    IsMulTorsionFree X :=
  isMulTorsionFree_of_free
    (LocalDensityMass.Foundations.ReductiveGroups.Milne1761.free_finite_of_isMaximalTorus L πT hπT hT).1

end Torus

section Dictionary

variable {K : Type u} [Field K]

/-- **Coordinates of a closed group map into a Spec group** (over an arbitrary field). For a Hopf algebra
`H` with Mathlib's Spec group and a bialgebra `R` whose given group on `affine R` has Mathlib's counit and
comultiplication, the coordinates of a closed group map `τ : affine R ⟶ affine H` form a surjective
bialgebra map `θ : H →ₐc[K] R` with `affineMap θ = τ`. -/
theorem exists_bialgHom_of_closed (H : Type u) [CommRing H] [HopfAlgebra K H]
    (R : Type u) [CommRing R] [Bialgebra K R] [GrpObj (affine (A := K) R)]
    (hΔ : comultiplication (A := K) R = Bialgebra.comulAlgHom K R)
    (hε : counit (A := K) R = Bialgebra.counitAlgHom K R)
    (τ : affine (A := K) R ⟶ affine (A := K) H) [IsMonHom τ] [IsClosedImmersion τ.left] :
    ∃ θ : H →ₐc[K] R, Function.Surjective θ ∧ affineMap (θ : H →ₐ[K] R) = τ := by
  let θ0 := coordinates (A := K) H τ
  have hθ0 : affineMap θ0 = τ := affineMap_coordinates _ _
  have hsurj : Function.Surjective θ0 :=
    LocalDensityMass.FiniteFunctionGroup.closed_coordinates_surjective τ
  haveI : IsMonHom (affineMap θ0) := by
    rw [hθ0]
    infer_instance
  have hcounit := LocalDensityMass.AffineEtaleReduction.counit_comp_of_isMonHom θ0
  have hcomul := LocalDensityMass.AffineVerschiebungNaturality.comul_natural (k := K) H θ0
  rw [LocalDensityMass.Foundations.ReductiveGroups.counit_specGroup (K := K) H, hε] at hcounit
  rw [LocalDensityMass.Foundations.ReductiveGroups.comultiplication_specGroup (K := K) H, hΔ] at hcomul
  exact ⟨BialgHom.ofAlgHom θ0 hcounit hcomul.symm, hsurj, hθ0⟩

/-- **A surjective bialgebra map onto a Laurent algebra has a torus quotient** (arbitrary
the rank `n`, rank zero included): `L/ker θ ≅ K[Multiplicative (Fin n → ℤ)] ≅` the split-torus coordinate
ring of rank `n`, in the form of `isMaximalTorus_iff` at `H := L.obj`. -/
theorem torus_of_laurent_surjective (L : FiniteTypeCommHopfAlgCat.{u, u} K) (n : ℕ)
    (θ : L →ₐc[K] MonoidAlgebra K (Multiplicative (Fin n → ℤ))) (hθ : Function.Surjective θ) :
    torusCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient
        ⟨L.obj, (finiteTypeCommHopfAlgProperty_iff L.obj).2 inferInstance⟩
        (HopfIdeal.kerOfSurjective θ hθ)) := by
  let e1 := _root_.CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso (_root_.CommHopfAlgCat.ofHom θ) hθ
  let e2 : (DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (ULift.{u} (Fin n)))).obj ≅
      _root_.CommHopfAlgCat.of K (MonoidAlgebra K (Multiplicative (Fin n → ℤ))) :=
    _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.domCongrBialgEquiv K K (latticeEquiv n))
  let e : DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (ULift.{u} (Fin n))) ≅
      FiniteTypeCommHopfAlgCat.quotient
        ⟨L.obj, (finiteTypeCommHopfAlgProperty_iff L.obj).2 inferInstance⟩
        (HopfIdeal.kerOfSurjective θ hθ) :=
    ObjectProperty.isoMk _ (e2 ≪≫ e1.symm)
  exact (torusCommHopfAlgProperty K).prop_of_iso e
    (splitTorusCommHopfAlgProperty.torus K _ ⟨_, ⟨Iso.refl _⟩⟩)

end Dictionary

section Reference

variable {K : Type u} [Field K] [IsAlgClosed K] (L : FiniteTypeCommHopfAlgCat.{u, u} K)
  (I : HopfIdeal K L)

local notation "GQ" => affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L I)

/- Use the same instances as `BorelQuotientGeometry.exists_torus_section`. -/
attribute [local instance] BorelQuotientGeometry.borelIsAffine
  BorelQuotientGeometry.borelFiniteType BorelQuotientGeometry.borelCoordinateGroup
  BorelQuotientGeometry.borelCoordinateFinite BorelQuotientGeometry.borelScalarGroup

set_option maxHeartbeats 800000 in
/-- **The reference torus of a Borel candidate** (characteristic two): ONE bundle `N, c, ht, σ` with
Borel quotient geometry's exact properties, and a surjective bialgebra map `θ : L → R` with `affineMap θ = σ ≫ iB` whose
kernel Hopf ideal `J` has a torus quotient (the form of `isMaximalTorus_iff`). -/
theorem exists_reference_torus [CharP K 2] (hI : HopfIdeal.IsBorelCandidate K L I) :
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
              (HopfIdeal.kerOfSurjective θ hθ)) := by
  letI := BorelQuotientGeometry.smooth hI
  letI := BorelQuotientGeometry.connectedSpace hI
  letI := BorelQuotientGeometry.points_isSolvable hI
  have hC4a := BorelQuotientGeometry.exists_torus_section L I hI
  obtain ⟨N, c, ht, hσ⟩ := hC4a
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
  obtain ⟨σ, hσm, hσmono, hσc, hσq⟩ := hσ
  refine ⟨σ, hσm, hσmono, hσc, hσq, ?_⟩
  -- Apply the coordinate and torus quotient lemmas to the closed group map `σ ≫ iB`.
  haveI := hσm
  haveI := hσc
  haveI := BorelQuotientGeometry.inclusion_isMonHom L I
  haveI := BorelQuotientGeometry.inclusion_closed L I
  haveI hcl : IsClosedImmersion (σ ≫ BorelQuotientGeometry.inclusion L I).left := by
    change IsClosedImmersion (σ.left ≫ (BorelQuotientGeometry.inclusion L I).left)
    infer_instance
  have hH1 := exists_bialgHom_of_closed L _
    (LaurentComultiplication.laurent_hΔ GQ (TriangularCharacters.character GQ
      (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
      (SchemeLinear.coordinateRepresentation K GQ) ht))
    (LaurentComultiplication.laurent_counit GQ (TriangularCharacters.character GQ
      (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing GQ)) c
      (SchemeLinear.coordinateRepresentation K GQ) ht))
    (σ ≫ BorelQuotientGeometry.inclusion L I)
  obtain ⟨θ, hθ, hθτ⟩ := hH1
  exact ⟨θ, hθ, hθτ, torus_of_laurent_surjective L _ θ hθ⟩

end Reference

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelTorusDictionary
