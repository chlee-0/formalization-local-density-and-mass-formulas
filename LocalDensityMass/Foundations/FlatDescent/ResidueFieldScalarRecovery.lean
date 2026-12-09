import LocalDensityMass.Foundations.LocalFields.MonicResidueEtaleLift
import LocalDensityMass.Geometry.Residual.UnramifiedResidualQuotient

/-! A surjective finite étale reduction identifies its residue field
with the receiving field as a kappa-algebra, retaining the whole reduction. -/
noncomputable section
open IsLocalRing Polynomial
namespace LocalDensityMass.DyadicBase
universe u
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  {O : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
  [Module.Finite A O] [Algebra.Etale A O]

/-- Residue scalar recovery is a kappa-algebra equivalence,
without a field identification certificate. -/
def localEtaleResidueAlgEquiv (E : Type u) [Field E] [Algebra κ E] :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] E) (_hρ : Function.Surjective ρ),
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    ResidueField O ≃ₐ[κ] E := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro ρ hρ
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  have hπ : algebraMap A E D.uniformizer = 0 := by
    change algebraMap κ E (D.reduction D.uniformizer) = 0
    rw [D.reduction_uniformizer, map_zero]
  let σ₀ := LocalEtaleResidue.residueEmbedding D.uniformizer
    D.uniformizer_irreducible.maximalIdeal_eq hπ ρ
  let σ : ResidueField O →ₐ[κ] E :=
    { toRingHom := σ₀
      commutes' := by
        intro a
        obtain ⟨b, rfl⟩ := D.reduction_surjective a
        change σ₀ (D.localEtaleResidueMap (D.reduction b)) = algebraMap κ E (D.reduction b)
        rw [D.localEtaleResidueMap_reduction]
        change ρ (algebraMap A O b) = algebraMap A E b
        exact ρ.commutes b }
  apply AlgEquiv.ofBijective σ
  refine ⟨σ.injective, ?_⟩
  intro e
  obtain ⟨o, rfl⟩ := hρ e
  exact ⟨residue O o, rfl⟩

/-- Every coefficient is recovered by the same reduction. -/
theorem localEtaleResidueAlgEquiv_residue (E : Type u) [Field E] [Algebra κ E] :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] E) (hρ : Function.Surjective ρ) (o : O),
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    D.localEtaleResidueAlgEquiv E ρ hρ (residue O o) = ρ o := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  intro ρ hρ o
  rfl

variable [IsAdicComplete (maximalIdeal A) A]
/-- Every finite extension of kappa is realized in an local finite étale
integral algebra, with surjective reduction and the exact maximal kernel. -/
theorem finiteResidueField_realization (E : Type u) [Field E] [Algebra κ E]
    [FiniteDimensional κ E] :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    ∃ p : A[X], p.Monic ∧ Module.Finite A (AdjoinRoot p) ∧ Algebra.Etale A (AdjoinRoot p) ∧
      ∃ hl : IsLocalRing (AdjoinRoot p), letI := hl;
      ∃ ρ : AdjoinRoot p →ₐ[A] E, Function.Surjective ρ ∧
        RingHom.ker ρ.toRingHom = maximalIdeal (AdjoinRoot p) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  letI : Algebra (ResidueField A) E :=
    ((algebraMap κ E).comp D.residueFieldAlgEquiv.toRingHom).toAlgebra
  letI : IsScalarTower A (ResidueField A) E := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap κ E (D.reduction a) = algebraMap κ E (D.residueFieldAlgEquiv (residue A a))
    rw [D.residueFieldAlgEquiv_residue])
  letI : Finite (ResidueField A) := D.canonicalResidueFinite
  letI : Finite E := Module.finite_of_finite κ
  letI : FiniteDimensional (ResidueField A) E := inferInstance
  obtain ⟨p, hp, hf, he, ρ, hρ, hker⟩ := MonicResidueEtaleLift.exists_finite_residue_realization (A := A) E
  letI := hf
  letI := he
  let J := (maximalIdeal A).map (algebraMap A (AdjoinRoot p))
  letI : IsAdicComplete J (AdjoinRoot p) := FiniteEtaleIdempotents.etaleAdicComplete
  letI : IsLocalRing (AdjoinRoot p) := FiniteEtaleDecomposition.local_of_field_map ρ.toRingHom hρ
    (hker ▸ (HenselianRing.jac (R := AdjoinRoot p) (I := J)).trans_eq
      (Ideal.jacobson_bot (R := AdjoinRoot p)).symm)
  refine ⟨p, hp, hf, he, inferInstance, ρ, hρ, ?_⟩
  apply Ideal.IsMaximal.eq_of_le
  · exact RingHom.ker_isMaximal_of_surjective ρ.toRingHom hρ
  · exact (maximalIdeal.isMaximal (AdjoinRoot p)).ne_top
  · exact le_maximalIdeal (RingHom.ker_ne_top ρ.toRingHom)
end LocalDensityMass.DyadicBase
