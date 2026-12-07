import LocalDensityMass.Foundations.CommutativeAlgebra.NormStepLengths
import LocalDensityMass.Invariants.NormCongruenceIndex

noncomputable section
namespace LocalDensityMass.BasedLattice
private theorem nestedQuotient_length {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (S T : Submodule R V) (hST : S ≤ T) :
    Module.length R (V ⧸ S) =
      Module.length R (T ⧸ S.comap T.subtype) + Module.length R (V ⧸ T) := by
  let f := Submodule.factor hST
  let g : T →ₗ[R] LinearMap.ker f :=
    { toFun := fun x => ⟨S.mkQ x, (Submodule.Quotient.mk_eq_zero T).mpr x.property⟩
      map_add' := fun x y => Subtype.ext (map_add S.mkQ x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smul S.mkQ a x.val) }
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x,hx⟩ := S.mkQ_surjective z.val
    have hxT : x ∈ T := by
      apply (Submodule.Quotient.mk_eq_zero T).mp
      change f (S.mkQ x) = 0
      rw [hx]
      exact z.property
    exact ⟨⟨x,hxT⟩,Subtype.ext hx⟩
  have hk : LinearMap.ker g = S.comap T.subtype := by
    ext x
    change g x = 0 ↔ x.val ∈ S
    rw [Subtype.ext_iff]
    exact Submodule.Quotient.mk_eq_zero S
  have h := PiRelationModule.length_eq_quotient_kernel_add f
    (Submodule.factor_surjective hST) g hg
  rwa [hk] at h

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Subtraction-free length accounting on the same full lattice.
No infinite length is cancelled, and no numerical quotient formula is assumed. -/
theorem normStep_length_balance (i : ℕ) :
    letI := L.normStepModule D i
    (Module.finrank κ (L.NormStepQuotient D i) : ℕ∞) +
      L.normCongruenceIndex D (i+1) +
      Module.length A ((Fin n → A) ⧸ L.pairingLattice D.uniformizer (i+1)) =
    (n : ℕ∞) + L.normCongruenceIndex D i +
      Module.length A ((Fin n → A) ⧸ L.pairingLattice D.uniformizer i) := by
  letI := L.normStepModule D i
  let P := L.scalarLattice (L.normLattice D.uniformizer i) D.uniformizer
  have hPB : P ≤ L.normLattice D.uniformizer i := by
    rintro x ⟨y,hy,rfl⟩
    exact (L.normLattice D.uniformizer i).smul_mem _ hy
  have hPN : P ≤ L.normLattice D.uniformizer (i+1) := by
    rintro x ⟨y,hy,rfl⟩
    exact L.normLattice_pi_smul_mem D i hy
  have hold := nestedQuotient_length (L.normLattice D.uniformizer i)
    (L.pairingLattice D.uniformizer i) (fun _ hx => hx.1)
  have hnext := nestedQuotient_length (L.normLattice D.uniformizer (i+1))
    (L.pairingLattice D.uniformizer (i+1)) (fun _ hx => hx.1)
  have hr := nestedQuotient_length P (L.normLattice D.uniformizer i) hPB
  have hs := nestedQuotient_length P (L.normLattice D.uniformizer (i+1)) hPN
  have hp : P.comap (L.normLattice D.uniformizer i).subtype =
      LinearMap.range (D.uniformizer • (LinearMap.id :
        (L.normLattice D.uniformizer i) →ₗ[A] (L.normLattice D.uniformizer i))) :=
    PiRelationModule.scaled_comap D.uniformizer (L.normLattice D.uniformizer i)
  rw [hp,L.normLattice_uniformizerQuotient_length D i,hold] at hr
  change Module.length A ((Fin n → A) ⧸ P) =
    Module.length A (L.NormStepQuotient D i) +
      Module.length A ((Fin n → A) ⧸ L.normLattice D.uniformizer (i+1)) at hs
  rw [L.normStepQuotient_length_eq_finrank D i,hnext] at hs
  change Module.length A ((Fin n → A) ⧸ P) =
    (n : ℕ∞) + (L.normCongruenceIndex D i +
      Module.length A ((Fin n → A) ⧸ L.pairingLattice D.uniformizer i)) at hr
  change Module.length A ((Fin n → A) ⧸ P) =
    (Module.finrank κ (L.NormStepQuotient D i) : ℕ∞) +
      (L.normCongruenceIndex D (i+1) +
      Module.length A ((Fin n → A) ⧸ L.pairingLattice D.uniformizer (i+1))) at hs
  simpa only [add_assoc] using hs.symm.trans hr
end LocalDensityMass.BasedLattice
