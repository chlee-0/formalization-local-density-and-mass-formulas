import LocalDensityMass.Foundations.LocalFields.HenselianPrimeRoot
import LocalDensityMass.Foundations.GroupSchemes.DyadicResidueIdentificationBasic
import LocalDensityMass.Geometry.Smoothening.SmoothFiniteResiduePointLifting

/-! The common finite field is realized in a constructed local finite
etale complete DVR. Its primitive root lifts uniquely with exact scalar
order. This does not construct the group-scheme torsion lift. -/
noncomputable section
open IsLocalRing Polynomial
universe u
namespace LocalDensityMass.DyadicBase
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- Arbitrary finite kappa field has a local unramified integral
realization with both exact maximal ideals/complete DVR and scalar map. -/
theorem finiteField_localRealization (E : Type u) [Field E] [Algebra κ E] [Finite E] :
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    ∃ p : Polynomial A, p.Monic ∧ Module.Finite A (AdjoinRoot p) ∧
      Algebra.Etale A (AdjoinRoot p) ∧
      ∃ hl : IsLocalRing (AdjoinRoot p), ∃ hd : IsDomain (AdjoinRoot p),
        letI := hl
        letI := hd
        IsDiscreteValuationRing (AdjoinRoot p) ∧
          IsAdicComplete (maximalIdeal (AdjoinRoot p)) (AdjoinRoot p) ∧
          ∃ ρ : AdjoinRoot p →ₐ[A] E, Function.Surjective ρ ∧
            RingHom.ker ρ.toRingHom = maximalIdeal (AdjoinRoot p) ∧
            (maximalIdeal A).map (algebraMap A (AdjoinRoot p)) = maximalIdeal (AdjoinRoot p) ∧
            Ideal.ramificationIdx'
              (maximalIdeal A) (maximalIdeal (AdjoinRoot p)) = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  letI : Algebra (ResidueField A) E :=
    ((algebraMap κ E).comp D.residueFieldAlgEquiv.toRingHom).toAlgebra
  letI : IsScalarTower A (ResidueField A) E := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap κ E (D.reduction a) = algebraMap κ E (D.residueFieldAlgEquiv (residue A a))
    rw [D.residueFieldAlgEquiv_residue])
  letI := D.residueField_finite
  letI : FiniteDimensional (ResidueField A) E := Module.Finite.of_finite
  obtain ⟨p,hp,hf,he,ρ,hρ,hker⟩ := MonicResidueEtaleLift.exists_finite_residue_realization (A := A) E
  letI := hf
  letI := he
  let J := (maximalIdeal A).map (algebraMap A (AdjoinRoot p))
  letI : IsAdicComplete J (AdjoinRoot p) := FiniteEtaleIdempotents.etaleAdicComplete
  letI : IsLocalRing (AdjoinRoot p) := FiniteEtaleDecomposition.local_of_field_map ρ.toRingHom hρ
    (hker ▸ (HenselianRing.jac (R := AdjoinRoot p) (I := J)).trans_eq
      (Ideal.jacobson_bot (R := AdjoinRoot p)).symm)
  letI : IsDomain (AdjoinRoot p) := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing (AdjoinRoot p) := LocalEtaleResidue.localDVR (A := A)
  have hc : IsAdicComplete (maximalIdeal (AdjoinRoot p)) (AdjoinRoot p) :=
    SmoothEtalePointLifting.maximalIdeal_complete (A := A)
  letI : IsLocalHom (algebraMap A (AdjoinRoot p)) := LocalEtaleResidue.scalarLocalHom (A := A)
  have hm : (maximalIdeal A).map (algebraMap A (AdjoinRoot p)) = maximalIdeal (AdjoinRoot p) :=
    Algebra.FormallyUnramified.map_maximalIdeal
  refine ⟨p,hp,hf,he,inferInstance,inferInstance,inferInstance,hc,ρ,hρ,hker.trans hm,hm,?_⟩
  exact LocalEtaleFraction.ramificationIndex_one

/-- A prime-order residue scalar has a unique exact-order integral
root in local unramified realization. No supplied unit/root/lift/model. -/
theorem finiteField_primeRoot_realization (E : Type u) [Field E] [Algebra κ E] [Finite E]
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) (z : E) (hz : orderOf z = l) :
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    ∃ p : Polynomial A, p.Monic ∧ Module.Finite A (AdjoinRoot p) ∧
      Algebra.Etale A (AdjoinRoot p) ∧
      ∃ hr : IsLocalRing (AdjoinRoot p), ∃ hd : IsDomain (AdjoinRoot p),
        letI := hr
        letI := hd
        IsDiscreteValuationRing (AdjoinRoot p) ∧
          IsAdicComplete (maximalIdeal (AdjoinRoot p)) (AdjoinRoot p) ∧
          ∃ ρ : AdjoinRoot p →ₐ[A] E, Function.Surjective ρ ∧
            RingHom.ker ρ.toRingHom = maximalIdeal (AdjoinRoot p) ∧
            (maximalIdeal A).map (algebraMap A (AdjoinRoot p)) = maximalIdeal (AdjoinRoot p) ∧
            Ideal.ramificationIdx'
              (maximalIdeal A) (maximalIdeal (AdjoinRoot p)) = 1 ∧
            IsUnit (l : AdjoinRoot p) ∧
            ∃! a : AdjoinRoot p, a ^ l = 1 ∧ ρ a = z ∧ orderOf a = l ∧ IsUnit a ∧
                      ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  letI : CharP E 2 := charP_of_injective_algebraMap (algebraMap κ E).injective 2
  have hcast : (l : E) ≠ 0 := by
    intro h
    have hdiv := (CharP.cast_eq_zero_iff E 2 l).mp h
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp hdiv).symm
  obtain ⟨p,hp,hf,he,hr,hd,hD,hc,ρ,hρ,hker,hm,hi⟩ := D.finiteField_localRealization E
  letI := hr
  letI := hd
  letI := hc
  refine ⟨p,hp,hf,he,hr,hd,hD,hc,ρ,hρ,hker,hm,hi,?_,?_⟩
  · apply HenselianPrimeRoot.isUnit_of_nonzero ρ.toRingHom hker
    simpa only [map_natCast] using hcast
  · exact HenselianPrimeRoot.existsUnique_lift ρ.toRingHom hker hρ l hl hcast z hz
end LocalDensityMass.DyadicBase
