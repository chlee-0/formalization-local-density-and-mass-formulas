import LocalDensityMass.Foundations.Representations.ScalarGroupAction

/-! Finite scalar support for the geometric point and component action.
The finite generators are chosen from the retained source carrier. No stabilizer,
finite-field, continuity, or quotient-scheme certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass
universe u

/-- Finite-type generators give a finite set of scalar values detecting
whether scalar postcomposition fixes the entire algebra point. -/
theorem finiteType_point_scalar_support {A R K : Type u}
    [CommRing A] [CommRing R] [CommRing K] [Algebra A R] [Algebra A K]
    [Algebra.FiniteType A R] (f : R →ₐ[A] K) :
    ∃ s : Finset K, ∀ σ : K ≃ₐ[A] K,
      (∀ x ∈ s, σ x = x) → σ.toAlgHom.comp f = f := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := R)
  refine ⟨s.image f, ?_⟩
  intro σ hσ
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro r hr
  exact hσ (f r) (Finset.mem_image.mpr ⟨r, hr, rfl⟩)

namespace BasedLattice
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Coordinates of a geometric group point, preserving its
entire first projection and the A-to-residue scalar map. -/
def geometricPointCoordinates (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (L.geometricDilatationStage D m).carrier →ₐ[A] AlgebraicClosure κ := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact coordinates _ (ScalarFiber.pointToBase (geometricResidueMap (A := A) D)
    (affine (A := A) (L.geometricDilatationStage D m).carrier) p)

/-- The semilinear point automorphism acts on every coordinate by the
inverse scalar automorphism, with no point-evaluation certificate. -/
theorem scalarPointMulEquiv_coordinates (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.geometricPointCoordinates D m (L.scalarPointMulEquiv D m σ p) =
      (scalarAlgebraEquiv D σ.symm).toAlgHom.comp
        (L.geometricPointCoordinates D m p) := by
  letI := L.geometricGroupObject D m
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  let d := geometricResidueMap (A := A) D
  let G := affine (A := A) (L.geometricDilatationStage D m).carrier
  have h : ScalarFiber.pointToBase d G (L.scalarPointMulEquiv D m σ p) =
      affineMap (scalarAlgebraEquiv D σ.symm).toAlgHom ≫ ScalarFiber.pointToBase d G p := by
    change (ScalarFiber.pointsEquiv d G)
      ((ScalarFiber.pointsEquiv d G).symm
        (ScalarFiber.basePointsScalarEquiv d G (scalarFieldIso σ)
          (scalarFieldIso_residue D σ) ((ScalarFiber.pointsEquiv d G) p))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  change coordinates _ (ScalarFiber.pointToBase d G _) = _
  rw [h]
  exact coordinates_comp _ _ _

/-- Coordinates detect the entire geometric group point. -/
theorem geometricPointCoordinates_injective (m : ℕ) :
    Function.Injective (L.geometricPointCoordinates D m) := by
  letI := L.geometricGroupObject D m
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro p q h
  apply (ScalarFiber.pointsEquiv (geometricResidueMap (A := A) D)
    (affine (A := A) (L.geometricDilatationStage D m).carrier)).injective
  apply (coordinatesEquiv (A := A) (R := (L.geometricDilatationStage D m).carrier)
    (T := AlgebraicClosure κ)).injective
  exact h

/-- Every geometric point has constructed finite scalar support for the
left Galois convention. No rational-point lift or finite-field certificate. -/
theorem geometricPoint_finite_support (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    ∃ s : Finset (AlgebraicClosure κ),
      ∀ σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ,
      (∀ x ∈ s, σ x = x) → L.scalarPointMulEquiv D m σ.symm p = p := by
  letI := L.geometricGroupObject D m
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  obtain ⟨s, hs⟩ := finiteType_point_scalar_support (L.geometricPointCoordinates D m p)
  refine ⟨s, fun σ hσ => ?_⟩
  apply L.geometricPointCoordinates_injective D m
  rw [scalarPointMulEquiv_coordinates]
  exact hs (scalarAlgebraEquiv D σ) hσ

/-- ONE finite scalar set controls the entire finite component action.
Representatives come from the quotient projection, not a coverage input. -/
theorem galoisComponentAction_finite_support (m : ℕ) :
    letI := L.geometricGroupObject D m
    letI := L.galoisComponentAction D m
    ∃ s : Finset (AlgebraicClosure κ),
      ∀ σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ,
      (∀ x ∈ s, σ x = x) → ∀ c : L.geometricComponentGroup D m, σ • c = c := by
  classical
  letI := L.geometricGroupObject D m
  letI := L.galoisComponentAction D m
  letI := L.componentGroup_finite D m
  letI := Fintype.ofFinite (L.geometricComponentGroup D m)
  have hp : ∀ c : L.geometricComponentGroup D m,
      ∃ p : ComponentPointGroup.Points (L.geometricModelGroup D m),
        L.componentProjection D m p = c :=
    fun c => Con.mk'_surjective c
  choose p hp using hp
  choose s hs using fun c => L.geometricPoint_finite_support D m (p c)
  refine ⟨Finset.univ.biUnion s, fun σ hσ c => ?_⟩
  rw [← hp c, galoisComponentAction_smul, scalarPointMulEquiv_projection]
  have hfix : L.scalarPointMulEquiv D m σ.symm (p c) = p c := hs c σ (by
    intro x hx
    exact hσ x (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hx⟩))
  rw [hfix]

/-- A finite intermediate field has pointwise fixing subgroup acting
trivially on the entire component group. Algebraicity is that of same closure. -/
theorem galoisComponentAction_finite_field (m : ℕ) :
    letI := L.geometricGroupObject D m
    letI := L.galoisComponentAction D m
    ∃ E : IntermediateField κ (AlgebraicClosure κ), FiniteDimensional κ E ∧
      ∀ σ ∈ E.fixingSubgroup, ∀ c : L.geometricComponentGroup D m, σ • c = c := by
  letI := L.geometricGroupObject D m
  letI := L.galoisComponentAction D m
  obtain ⟨s, hs⟩ := L.galoisComponentAction_finite_support D m
  refine ⟨IntermediateField.adjoin κ (s : Set (AlgebraicClosure κ)), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun x _ =>
      Algebra.IsIntegral.isIntegral x)
  · intro σ hσ
    apply hs σ
    intro x hx
    exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ x
      (IntermediateField.subset_adjoin κ _ hx)

/-- Finite field controlling the component action, chosen from proved
finite-type coordinate support. No finite-model certificate. -/
def componentScalarField (m : ℕ) : IntermediateField κ (AlgebraicClosure κ) :=
  (L.galoisComponentAction_finite_field D m).choose

/-- Finite-dimensionality is constructed from the finite scalar set. -/
theorem componentScalarField_finiteDimensional (m : ℕ) :
    FiniteDimensional κ (L.componentScalarField D m) :=
  (L.galoisComponentAction_finite_field D m).choose_spec.1

/-- The same field fixes every component, preserving the left
Galois action. This does not assert that the whole Galois group acts trivially. -/
theorem componentScalarField_fixing (m : ℕ) :
    letI := L.geometricGroupObject D m
    letI := L.galoisComponentAction D m
    ∀ σ ∈ (L.componentScalarField D m).fixingSubgroup,
      ∀ c : L.geometricComponentGroup D m, σ • c = c :=
  (L.galoisComponentAction_finite_field D m).choose_spec.2

/-- Over finite canonical residue κ, the controlling intermediate field is an
finite set, hence a Galois extension of κ. -/
theorem componentScalarField_finite (m : ℕ) :
    Finite (L.componentScalarField D m) := by
  letI := L.componentScalarField_finiteDimensional D m
  exact Module.finite_of_finite κ

/-- Finite normal closure of the constructed scalar field inside same
geometric algebraic closure. -/
def componentNormalField (m : ℕ) : IntermediateField κ (AlgebraicClosure κ) :=
  IntermediateField.normalClosure κ (L.componentScalarField D m) (AlgebraicClosure κ)

/-- Finite-dimensionality uses the checked normal-closure theorem. -/
theorem componentNormalField_finiteDimensional (m : ℕ) :
    FiniteDimensional κ (L.componentNormalField D m) := by
  letI := L.componentScalarField_finiteDimensional D m
  exact normalClosure.is_finiteDimensional _ _ _

/-- The same normal closure is a finite field. -/
theorem componentNormalField_finite (m : ℕ) :
    Finite (L.componentNormalField D m) := by
  letI := L.componentNormalField_finiteDimensional D m
  exact Module.finite_of_finite κ

/-- Normality comes from the normal closure and algebraic closure. -/
theorem componentNormalField_normal (m : ℕ) :
    Normal κ (L.componentNormalField D m) :=
  normalClosure.normal _ _ _

/-- Finite residue perfection supplies separability of the normal field. -/
theorem componentNormalField_isGalois (m : ℕ) :
    IsGalois κ (L.componentNormalField D m) := by
  letI := L.componentNormalField_normal D m
  exact ⟨⟩

/-- Fixing the normal extension fixes the entire component action. -/
theorem componentNormalField_fixing (m : ℕ) :
    letI := L.geometricGroupObject D m
    letI := L.galoisComponentAction D m
    ∀ σ ∈ (L.componentNormalField D m).fixingSubgroup,
      ∀ c : L.geometricComponentGroup D m, σ • c = c := by
  letI := L.geometricGroupObject D m
  letI := L.galoisComponentAction D m
  intro σ hσ
  exact L.componentScalarField_fixing D m σ
    (IntermediateField.fixingSubgroup_le (IntermediateField.le_normalClosure _) hσ)

/-- Genuine restriction homomorphism to the constructed finite Galois field. -/
def componentScalarRestriction (m : ℕ) :
    (AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) →*
      (L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) := by
  letI := L.componentNormalField_normal D m
  exact AlgEquiv.restrictNormalHom (L.componentNormalField D m)

/-- Every finite-field automorphism extends to same algebraic closure. -/
theorem componentScalarRestriction_surjective (m : ℕ) :
    Function.Surjective (L.componentScalarRestriction D m) := by
  letI := L.componentNormalField_normal D m
  exact AlgEquiv.restrictNormalHom_surjective
    (F := κ) (K₁ := L.componentNormalField D m) (AlgebraicClosure κ)

/-- The restriction kernel is exact pointwise fixing subgroup. -/
theorem componentScalarRestriction_ker (m : ℕ) :
    (L.componentScalarRestriction D m).ker =
      (L.componentNormalField D m).fixingSubgroup := by
  letI := L.componentNormalField_normal D m
  exact IntermediateField.restrictNormalHom_ker _

/-- Left action as a multiplicative automorphism homomorphism. -/
def galoisComponentRepresentation (m : ℕ) :
    letI := L.geometricGroupObject D m
    (AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) →* MulAut (L.geometricComponentGroup D m) := by
  letI := L.geometricGroupObject D m
  letI := L.galoisComponentAction D m
  exact MulDistribMulAction.toMulAut _ _

/-- Entire component representation descends to the constructed finite
Galois field via the proved fixing-subgroup law. -/
def finiteGaloisComponentRepresentation (m : ℕ) :
    letI := L.geometricGroupObject D m
    (L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) →*
      MulAut (L.geometricComponentGroup D m) := by
  letI := L.geometricGroupObject D m
  letI := L.galoisComponentAction D m
  refine MonoidHom.liftOfSurjective (L.componentScalarRestriction D m)
    (L.componentScalarRestriction_surjective D m)
    ⟨L.galoisComponentRepresentation D m, ?_⟩
  intro σ hσ
  rw [componentScalarRestriction_ker] at hσ
  change L.galoisComponentRepresentation D m σ = 1
  apply MulEquiv.ext
  intro c
  exact L.componentNormalField_fixing D m σ hσ c

/-- The finite Galois domain is actually finite, not merely a named field. -/
theorem componentNormalField_automorphisms_finite (m : ℕ) :
    Finite (L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) := by
  letI := L.componentNormalField_finite D m
  infer_instance

/-- Entire component representation is retained by finite descent. -/
theorem finiteGaloisComponentRepresentation_restrict (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    letI := L.geometricGroupObject D m
    L.finiteGaloisComponentRepresentation D m
      (L.componentScalarRestriction D m σ) =
      L.galoisComponentRepresentation D m σ := by
  letI := L.geometricGroupObject D m
  simp only [finiteGaloisComponentRepresentation, MonoidHom.liftOfSurjective,
    MonoidHom.liftOfRightInverse_comp_apply]

/-- All component values keep the left Galois action through restriction. -/
theorem finiteGaloisComponentRepresentation_apply (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponentGroup D m) :
    letI := L.geometricGroupObject D m
    letI := L.galoisComponentAction D m
    L.finiteGaloisComponentRepresentation D m
      (L.componentScalarRestriction D m σ) c = σ • c := by
  letI := L.geometricGroupObject D m
  letI := L.galoisComponentAction D m
  rw [finiteGaloisComponentRepresentation_restrict]
  rfl

/-- The descended finite representation is unique for the same restriction
homomorphism and the entire action. -/
theorem finiteGaloisComponentRepresentation_unique (m : ℕ) :
    letI := L.geometricGroupObject D m
    ∀ ψ : (L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) →*
      MulAut (L.geometricComponentGroup D m),
    (∀ σ, ψ (L.componentScalarRestriction D m σ) =
      L.galoisComponentRepresentation D m σ) →
    ψ = L.finiteGaloisComponentRepresentation D m := by
  letI := L.geometricGroupObject D m
  intro ψ hψ
  apply MonoidHom.ext
  intro τ
  obtain ⟨σ, rfl⟩ := L.componentScalarRestriction_surjective D m τ
  rw [hψ, finiteGaloisComponentRepresentation_restrict]

section Reflections
variable [IsAdicComplete (maximalIdeal A) A]

/-- Every automorphism of the CONSTRUCTED finite normal field fixes canonical
supported reflections under the descended representation. -/
theorem finiteGaloisComponentRepresentation_reflection (m j : ℕ)
    (τ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (hj : j ∈ L.residualIndices D) :
    L.finiteGaloisComponentRepresentation D m τ
      (L.reflectionComponentElement D m j hj) =
      L.reflectionComponentElement D m j hj := by
  letI := L.geometricGroupObject D m
  letI := L.galoisComponentAction D m
  obtain ⟨σ, rfl⟩ := L.componentScalarRestriction_surjective D m τ
  rw [finiteGaloisComponentRepresentation_apply]
  exact L.galoisComponentAction_reflection D m j σ hj

end Reflections
end BasedLattice
end LocalDensityMass
