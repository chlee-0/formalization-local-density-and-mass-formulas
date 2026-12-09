import LocalDensityMass.Foundations.Smoothness.FiniteEtaleDecomposition
import Mathlib.RingTheory.Unramified.LocalRing

/-! Monic polynomial algebras with irreducible residue polynomial over a complete
DVR with finite residue field. Finite freeness, quotient coordinates,
completeness/Jacobson separation and local unramifiedness derive finite étaleness.
No étale/local/residue-model certificate is supplied. -/
noncomputable section
namespace LocalDensityMass.MonicResidueEtaleLift
open IsLocalRing Polynomial
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]

omit [Finite (ResidueField A)] in
/-- Monic equations give completeness of the finite free algebra at the
mapped maximal ideal before étaleness/locality has been established. -/
theorem monic_complete (p : A[X]) (hp : p.Monic) :
    IsAdicComplete ((maximalIdeal A).map (algebraMap A (AdjoinRoot p))) (AdjoinRoot p) := by
  letI := hp.free_adjoinRoot
  letI := hp.finite_adjoinRoot
  letI := FiniteEtaleIdempotents.adicComplete_of_basis
    (Module.Free.chooseBasis A (AdjoinRoot p)) (maximalIdeal A)
  exact FiniteEtaleIdempotents.adicComplete_map _

/-- Irreducible residue polynomial gives a LOCAL finite étale algebra;
all local, maximal-ideal, separability and flatness hypotheses are derived. -/
theorem monic_etale (p : A[X]) (hp : p.Monic)
    (hir : Irreducible (p.map (residue A))) : Algebra.Etale A (AdjoinRoot p) := by
  let O := AdjoinRoot p
  let J := (maximalIdeal A).map (algebraMap A O)
  let q := p.map (residue A)
  let Q := AdjoinRoot q
  letI : Fact (Irreducible q) := ⟨hir⟩
  letI : Field Q := AdjoinRoot.instField
  letI : Module.Free A O := hp.free_adjoinRoot
  letI : Module.Finite A O := hp.finite_adjoinRoot
  letI : IsAdicComplete J O := monic_complete p hp
  let e : (O ⧸ J) ≃ₐ[A] Q := AdjoinRoot.quotEquivQuotMap p (maximalIdeal A)
  let ρ : O →ₐ[A] Q := e.toAlgHom.comp (Ideal.Quotient.mkₐ A J)
  have hs : Function.Surjective ρ := e.surjective.comp Ideal.Quotient.mk_surjective
  have hk : RingHom.ker ρ.toRingHom = J := by
    ext o
    change e (Ideal.Quotient.mk J o) = 0 ↔ o ∈ J
    rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]
  letI : IsLocalRing O := FiniteEtaleDecomposition.local_of_field_map ρ.toRingHom hs
    (hk ▸ (HenselianRing.jac (R := O) (I := J)).trans_eq (Ideal.jacobson_bot (R := O)).symm)
  letI : IsLocalHom (algebraMap A O) := inferInstance
  have hm : J = maximalIdeal O := by
    rw [← hk]
    apply Ideal.IsMaximal.eq_of_le
    · exact RingHom.ker_isMaximal_of_surjective ρ.toRingHom hs
    · exact (maximalIdeal.isMaximal O).ne_top
    · exact le_maximalIdeal (RingHom.ker_ne_top ρ.toRingHom)
  letI : Algebra.FormallyUnramified A O := Algebra.FormallyUnramified.of_map_maximalIdeal hm
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- Every finite extension of the finite residue field is realized by
a constructed monic finite étale algebra with surjective reduction and exact
mapped-maximal kernel. No chosen integral algebra or residue model is assumed. -/
theorem exists_finite_residue_realization (E : Type u) [Field E]
    [Algebra (ResidueField A) E] [FiniteDimensional (ResidueField A) E]
    [Algebra A E] [IsScalarTower A (ResidueField A) E] :
    ∃ p : A[X], p.Monic ∧ Module.Finite A (AdjoinRoot p) ∧
      Algebra.Etale A (AdjoinRoot p) ∧ ∃ ρ : AdjoinRoot p →ₐ[A] E,
        Function.Surjective ρ ∧
        RingHom.ker ρ.toRingHom = (maximalIdeal A).map (algebraMap A (AdjoinRoot p)) := by
  let b := Field.powerBasisOfFiniteOfSeparable (ResidueField A) E
  let f := minpoly (ResidueField A) b.gen
  have hf : f.Monic := minpoly.monic b.isIntegral_gen
  have hl : f ∈ Polynomial.lifts (residue A) := by
    obtain ⟨p, hp⟩ := Polynomial.map_surjective (residue A) residue_surjective f
    exact ⟨p, hp⟩
  obtain ⟨p, hp, hdeg, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hf
  let e₀ : AdjoinRoot (p.map (residue A)) ≃ₐ[ResidueField A] E := by
    rw [hp]
    exact AdjoinRoot.equiv' f b
      (by simp only [f, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      (minpoly.aeval (ResidueField A) b.gen)
  let J := (maximalIdeal A).map (algebraMap A (AdjoinRoot p))
  let e : (AdjoinRoot p ⧸ J) ≃ₐ[A] E :=
    (AdjoinRoot.quotEquivQuotMap p (maximalIdeal A)).trans (e₀.restrictScalars A)
  let ρ : AdjoinRoot p →ₐ[A] E := e.toAlgHom.comp (Ideal.Quotient.mkₐ A J)
  refine ⟨p, hmon, hmon.finite_adjoinRoot, monic_etale p hmon ?_, ρ,
    e.surjective.comp Ideal.Quotient.mk_surjective, ?_⟩
  · rw [hp]
    exact minpoly.irreducible b.isIntegral_gen
  · ext o
    change e (Ideal.Quotient.mk J o) = 0 ↔ o ∈ J
    rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]

end LocalDensityMass.MonicResidueEtaleLift
