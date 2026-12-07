import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentInvariants

/-! Fixed coefficients in the same algebraic closure descend to the retained
finite normal field. Finite normal reduction supplies the ambient finiteness
required by the reachable finite Galois theorem. The invariant algebra
is finite étale over κ; split recovery/residue descent/Π group quotient
remain separate. No Krull import is used. -/
noncomputable section
open CategoryTheory
namespace LocalDensityMass
universe u

/-- An algebraic closure over a perfect field has exactly the expected fixed
field for each intermediate field. Each tested element is handled in its
finite normal closure over that intermediate field. -/
theorem algebraicClosure_fixedField_fixingSubgroup {k K : Type u}
    [Field k] [PerfectField k] [Field K] [Algebra k K]
    [IsAlgClosed K] [Algebra.IsAlgebraic k K] (E : IntermediateField k K) :
    IntermediateField.fixedField E.fixingSubgroup = E := by
  apply le_antisymm
  · intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    let J := IntermediateField.adjoin E ({x} : Set K)
    letI : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := k) E
    letI : IsAlgClosure E K := ⟨inferInstance, inferInstance⟩
    letI : FiniteDimensional E J := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral x)
    let N := IntermediateField.normalClosure E J K
    letI : FiniteDimensional E N := normalClosure.is_finiteDimensional E J K
    letI : Normal E N := normalClosure.normal E J K
    letI : IsGalois E N := ⟨⟩
    have hxN : x ∈ N := IntermediateField.le_normalClosure J
      (IntermediateField.subset_adjoin E ({x} : Set K) rfl)
    have hbot : (⟨x, hxN⟩ : N) ∈ (⊥ : IntermediateField E N) := by
      rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff]
      intro τ _
      obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective
        (F := E) (K₁ := N) K τ
      apply Subtype.val_injective
      rw [← hσ, AlgEquiv.restrictNormalHom_apply N σ ⟨x, hxN⟩]
      have hf := hx ((IntermediateField.fixingSubgroupEquiv E).symm σ)
        ((IntermediateField.fixingSubgroupEquiv E).symm σ).property
      exact hf
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hbot
    have hxy : (y : K) = x := congrArg Subtype.val hy
    exact hxy ▸ y.property
  · exact (IntermediateField.le_iff_le E.fixingSubgroup E).mpr le_rfl

/-- A finite reduced algebra over a perfect field is genuinely étale, using
its Artinian product of residue fields. Empty products are retained. -/
theorem finiteReduced_etale {k R : Type u} [Field k] [PerfectField k]
    [CommRing R] [Algebra k R] [Module.Finite k R] [IsReduced R] :
    Algebra.Etale k R := by
  letI : IsArtinianRing R := IsArtinianRing.of_finite k R
  letI (I : MaximalSpectrum R) : Field (R ⧸ I.asIdeal) :=
    IsArtinianRing.fieldOfSubtypeIsMaximal R I
  let e := (IsArtinianRing.equivPi R).restrictScalars k
  apply (Algebra.Etale.iff_exists_algEquiv_prod k R).mpr
  exact ⟨MaximalSpectrum R, inferInstance, (fun I => R ⧸ I.asIdeal),
    inferInstance, inferInstance, e, fun _ => ⟨inferInstance, inferInstance⟩⟩

namespace BasedLattice
open IsLocalRing
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Fixed field of the same constructed normal-field fixing subgroup. -/
theorem componentNormalField_fixedField (m : ℕ) :
    IntermediateField.fixedField (L.componentNormalField D m).fixingSubgroup =
      L.componentNormalField D m :=
  algebraicClosure_fixedField_fixingSubgroup _

/-- Every invariant coefficient belongs to the same finite normal field. -/
theorem invariantComponent_coefficient_mem_normalField (m : ℕ)
    (f : L.invariantComponentAlgebra D m) (c : L.geometricComponents D m) :
    f.val c ∈ L.componentNormalField D m := by
  rw [← L.componentNormalField_fixedField D m]
  exact L.invariantComponent_coefficient_mem_fixedField D m f c

/-- Coefficients give an κ-algebra map into finite-field-valued functions,
retaining each value after the field inclusion. -/
def invariantComponentNormalCoordinates (m : ℕ) :
    L.invariantComponentAlgebra D m →ₐ[κ]
      (L.geometricComponents D m → L.componentNormalField D m) where
  toFun f c := ⟨f.val c, L.invariantComponent_coefficient_mem_normalField D m f c⟩
  map_zero' := by ext c; rfl
  map_one' := by ext c; rfl
  map_add' := by intro f g; ext c; rfl
  map_mul' := by intro f g; ext c; rfl
  commutes' := by intro k; ext c; rfl

/-- All normal coordinates keep the invariant coefficients. -/
theorem invariantComponentNormalCoordinates_apply (m : ℕ)
    (f : L.invariantComponentAlgebra D m) (c : L.geometricComponents D m) :
    ((L.invariantComponentNormalCoordinates D m f c) : AlgebraicClosure κ) = f.val c := rfl

/-- This normal-coordinate map is injective on the entire algebra. -/
theorem invariantComponentNormalCoordinates_injective (m : ℕ) :
    Function.Injective (L.invariantComponentNormalCoordinates D m) := by
  intro f g h
  apply Subtype.ext
  funext c
  exact congrArg Subtype.val (congrFun h c)

/-- Same invariant algebra is finite dimensional, via its injective
normal-coordinate map and source-derived finite component index/normal field. -/
theorem invariantComponentAlgebra_finiteDimensional (m : ℕ) :
    FiniteDimensional κ (L.invariantComponentAlgebra D m) := by
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI := L.componentNormalField_finiteDimensional D m
  exact FiniteDimensional.of_injective
    (L.invariantComponentNormalCoordinates D m).toLinearMap
    (L.invariantComponentNormalCoordinates_injective D m)

/-- Invariant functions are reduced as a subalgebra of field-valued
functions. No test-fibre or smoothness hypothesis is introduced. -/
theorem invariantComponentAlgebra_isReduced (m : ℕ) :
    IsReduced (L.invariantComponentAlgebra D m) := by
  let φ := L.invariantComponentNormalCoordinates D m
  exact isReduced_of_injective φ.toRingHom
    (L.invariantComponentNormalCoordinates_injective D m)

/-- Genuine finite étaleness of the constructed κ-invariant algebra. -/
theorem invariantComponentAlgebra_finiteEtale (m : ℕ) :
    Module.Finite κ (L.invariantComponentAlgebra D m) ∧
      Algebra.Etale κ (L.invariantComponentAlgebra D m) := by
  letI := L.invariantComponentAlgebra_finiteDimensional D m
  letI := L.invariantComponentAlgebra_isReduced D m
  exact ⟨inferInstance, finiteReduced_etale⟩

/-- κ-scheme of the constructed finite étale invariant algebra.
Identification as the component quotient still requires scalar recovery
and descent of coordinates. -/
def invariantComponentScheme (m : ℕ) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (L.invariantComponentAlgebra D m))

/-- κ structure morphism of the invariant target. -/
def invariantComponentProjection (m : ℕ) :
    L.invariantComponentScheme D m ⟶ AlgebraicGeometry.Spec (CommRingCat.of κ) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom
    (algebraMap κ (L.invariantComponentAlgebra D m)))

/-- Smooth structure morphism follows from invariant étaleness. -/
theorem invariantComponentProjection_smooth (m : ℕ) :
    AlgebraicGeometry.Smooth (L.invariantComponentProjection D m) := by
  letI := (L.invariantComponentAlgebra_finiteEtale D m).2
  apply (AlgebraicGeometry.HasRingHomProperty.Spec_iff
    (P := @AlgebraicGeometry.Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr inferInstance

/-- Target structure morphism is finite, from derived invariant finiteness. -/
theorem invariantComponentProjection_finite (m : ℕ) :
    AlgebraicGeometry.IsFinite (L.invariantComponentProjection D m) := by
  letI := (L.invariantComponentAlgebra_finiteEtale D m).1
  apply (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr inferInstance

end BasedLattice
end LocalDensityMass
