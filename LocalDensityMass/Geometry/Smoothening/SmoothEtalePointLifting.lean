import LocalDensityMass.Foundations.LocalFields.LocalEtaleResidue
import LocalDensityMass.Foundations.Smoothness.FiniteEtaleIdempotents

/-! Smooth affine point lifting over complete DVRs and their finite étale algebras. Entire reduction maps are retained. No realization of
arbitrary residue extensions or smooth-test centre containment is assumed. -/
noncomputable section
namespace LocalDensityMass.SmoothEtalePointLifting
open IsLocalRing
universe u
variable {A S O : Type u} [CommRing A] [CommRing S] [Algebra A S]
  [CommRing O] [Algebra A O]

/-- The residue map with the A-scalars. -/
def residueMap [IsLocalRing O] : O →ₐ[A] ResidueField O :=
  { residue O with commutes' := fun _ => rfl }

@[simp] theorem residueMap_apply [IsLocalRing O] (x : O) :
    residueMap (A := A) (O := O) x = residue O x := rfl

/-- Exact surjective reduction and completeness/formal smoothness give
an integral point whose entire reduction is the point. -/
theorem exists_reduction_lift [Algebra.FormallySmooth A S]
    {k : Type u} [CommRing k] [Algebra A k] (ρ : O →ₐ[A] k)
    (hρ : Function.Surjective ρ) [IsAdicComplete (RingHom.ker ρ.toRingHom) O]
    (x : S →ₐ[A] k) : ∃ g : S →ₐ[A] O, ρ.comp g = x := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hρ
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := RingHom.ker ρ.toRingHom) (e.symm.toAlgHom.comp x)
  refine ⟨g, ?_⟩
  ext s
  have h := congrArg (fun f => e (f s)) hg
  change ρ (g s) = e (e.symm (x s)) at h
  exact (AlgHom.comp_apply ρ g s).trans (h.trans (e.apply_symm_apply (x s)))

section CompleteDVR
variable [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Module.Finite A O] [Algebra.Etale A O]

/-- All finite étale targets, including zero/nonlocal algebras, have genuine
smooth point lifts for their literal mapped-maximal-ideal quotient. -/
theorem exists_quotient_lift [Algebra.FormallySmooth A S]
    (x : S →ₐ[A] O ⧸ (maximalIdeal A).map (algebraMap A O)) :
    ∃ g : S →ₐ[A] O,
      (Ideal.Quotient.mkₐ A ((maximalIdeal A).map (algebraMap A O))).comp g = x := by
  letI := FiniteEtaleIdempotents.etaleAdicComplete (A := A) (O := O)
  exact Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete x

include A in
/-- Local finite étale completeness is at its maximal ideal. -/
theorem maximalIdeal_complete [IsLocalRing O] : IsAdicComplete (maximalIdeal O) O := by
  letI := LocalEtaleResidue.scalarLocalHom (A := A) (O := O)
  rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := A)]
  exact FiniteEtaleIdempotents.etaleAdicComplete

/-- Every residue-field point of a smooth affine test lifts to the same
local finite étale algebra, with no point-lift certificate. -/
theorem exists_residue_lift [IsLocalRing O] [Algebra.FormallySmooth A S]
    (x : S →ₐ[A] ResidueField O) :
    ∃ g : S →ₐ[A] O, (residueMap (A := A) (O := O)).comp g = x := by
  letI : IsAdicComplete (maximalIdeal O) O := maximalIdeal_complete (A := A)
  letI : IsAdicComplete (RingHom.ker (residueMap (A := A) (O := O)).toRingHom) O :=
    ker_residue (R := O) ▸ (inferInstance : IsAdicComplete (maximalIdeal O) O)
  exact exists_reduction_lift (residueMap (A := A) (O := O)) residue_surjective x

end CompleteDVR
end LocalDensityMass.SmoothEtalePointLifting
