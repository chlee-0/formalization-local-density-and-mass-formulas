import LocalDensityMass.Foundations.FlatDescent.GeometricIdempotentDescent

/-! Retained geometric source idempotents and clopens are unchanged by
ANY further field extension. Finite type and all descent inputs are
constructed; general component-class and quotient-field-change identification
remain separate. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- Same geometric right tensor ring is finite type over its base field. -/
theorem geometricComponentRing_finiteType :
    letI := L.geometricComponentRingAlgebra D m
    Algebra.FiniteType (AlgebraicClosure κ) (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.geometricComponentRingAlgebra D m
  exact Algebra.FiniteType.of_surjective
    (Algebra.TensorProduct.commRight A (AlgebraicClosure κ) (L.geometricDilatationStage D m).carrier).toAlgHom
    (Algebra.TensorProduct.commRight A (AlgebraicClosure κ) (L.geometricDilatationStage D m).carrier).surjective

variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]

/-- Every idempotent in the same further geometric fibre uniquely descends to
its tensor ring, without reducedness or a finite-degree premise. -/
theorem geometricExtendedIdempotent_existsUnique :
    letI := L.geometricComponentRingAlgebra D m
    ∀ (e : E ⊗[AlgebraicClosure κ] L.geometricComponentRing D m), IsIdempotentElem e →
      ∃! f : L.geometricComponentRing D m, IsIdempotentElem f ∧
        Algebra.TensorProduct.includeRight (R := AlgebraicClosure κ) (A := E) f = e := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRing_finiteType D m
  exact GeometricIdempotent.existsUnique

/-- True all-idempotent equivalence for every retained stage/further field extension. -/
def geometricIdempotentsFieldEquiv :
    letI := L.geometricComponentRingAlgebra D m
    {f : L.geometricComponentRing D m // IsIdempotentElem f} ≃
      {e : E ⊗[AlgebraicClosure κ] L.geometricComponentRing D m // IsIdempotentElem e} := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRing_finiteType D m
  exact GeometricIdempotent.equivalence

/-- True entire clopen equivalence on prime spaces of same source. -/
def geometricClopensFieldEquiv :
    letI := L.geometricComponentRingAlgebra D m
    TopologicalSpace.Clopens (PrimeSpectrum (L.geometricComponentRing D m)) ≃
      TopologicalSpace.Clopens
        (PrimeSpectrum (E ⊗[AlgebraicClosure κ] L.geometricComponentRing D m)) := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRing_finiteType D m
  exact GeometricIdempotent.clopenEquivalence

/-- Every extended clopen uniquely descends along the prime map. -/
theorem geometricClopen_preimage_existsUnique :
    letI := L.geometricComponentRingAlgebra D m
    ∀ V : TopologicalSpace.Clopens
      (PrimeSpectrum (E ⊗[AlgebraicClosure κ] L.geometricComponentRing D m)),
      ∃! U : TopologicalSpace.Clopens (PrimeSpectrum (L.geometricComponentRing D m)),
        TopologicalSpace.Opens.comap
          ⟨PrimeSpectrum.comap (Algebra.TensorProduct.includeRight
            (R := AlgebraicClosure κ) (A := E) (B := L.geometricComponentRing D m)).toRingHom,
            PrimeSpectrum.continuous_comap _⟩ U.toOpens = V.toOpens := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRing_finiteType D m
  exact GeometricIdempotent.clopen_preimage_existsUnique

/-- The entire forward idempotent equivalence is the scalar inclusion. -/
theorem geometricIdempotentsFieldEquiv_apply :
    letI := L.geometricComponentRingAlgebra D m
    ∀ f : {f : L.geometricComponentRing D m // IsIdempotentElem f},
      (L.geometricIdempotentsFieldEquiv D m E f).val =
        Algebra.TensorProduct.includeRight (R := AlgebraicClosure κ) (A := E) f.val := by
  letI := L.geometricComponentRingAlgebra D m
  intro f
  rfl

/-- All source clopens retain the full prime-comap preimage. -/
theorem geometricClopensFieldEquiv_toOpens :
    letI := L.geometricComponentRingAlgebra D m
    ∀ U : TopologicalSpace.Clopens (PrimeSpectrum (L.geometricComponentRing D m)),
      (L.geometricClopensFieldEquiv D m E U).toOpens =
        TopologicalSpace.Opens.comap
          ⟨PrimeSpectrum.comap (Algebra.TensorProduct.includeRight
            (R := AlgebraicClosure κ) (A := E) (B := L.geometricComponentRing D m)).toRingHom,
            PrimeSpectrum.continuous_comap _⟩ U.toOpens := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRing_finiteType D m
  exact GeometricIdempotent.clopenEquivalence_toOpens

end LocalDensityMass.BasedLattice
