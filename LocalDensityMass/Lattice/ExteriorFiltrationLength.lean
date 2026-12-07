import LocalDensityMass.Lattice.ExteriorStepLength
import Mathlib.RingTheory.Length

noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance high] exteriorAmbientAddCommGroup

private def originalStepBinomialLength (i : ℕ) : ℕ∞ :=
  letI := L.normStepModule D i
  (Module.finrank κ (L.NormStepQuotient D i)).choose 2

/-- Finite exterior-filtration index,including the empty cutoff.
All quotient maps use the same ambient field exterior space. -/
theorem exteriorFiltration_initial_quotient_length (t : ℕ) :
    Module.length A ((L.exteriorFiltration D t) ⧸
      (L.exteriorFiltration D 0).comap (L.exteriorFiltration D t).subtype) =
      ∑ i∈Finset.range t,
        (letI := L.normStepModule D i
         ((Module.finrank κ (L.NormStepQuotient D i)).choose 2 : ℕ∞)) := by
  let T := L.exteriorFiltration D t
  let P := fun i => (L.exteriorFiltration D i).comap T.subtype
  let Q := fun i => T ⧸ P i
  have hstep (i : ℕ) (hi : i<t) :
      Module.length A (Q i) =
        L.originalStepBinomialLength D i + Module.length A (Q (i+1)) := by
    let u : (L.exteriorFiltration D (i+1)) →ₗ[A] T :=
      Submodule.inclusion (L.exteriorFiltration_mono D (by omega))
    let f : L.ExteriorStepQuotient D i →ₗ[A] Q i :=
      (L.exteriorFiltrationStep D i).liftQ ((P i).mkQ.comp u) (by
        intro x hx
        apply (Submodule.Quotient.mk_eq_zero (P i)).mpr
        exact hx)
    have hf : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro z hz
      obtain ⟨x,rfl⟩ := (L.exteriorFiltrationStep D i).mkQ_surjective z
      change (P i).mkQ (u x)=0 at hz
      exact (Submodule.Quotient.mk_eq_zero (L.exteriorFiltrationStep D i)).mpr
        ((Submodule.Quotient.mk_eq_zero (P i)).mp hz)
    have hP : P i ≤ P (i+1) := by
      intro x hx
      exact L.exteriorFiltration_mono D (by omega) hx
    let g : Q i →ₗ[A] Q (i+1) := Submodule.factor hP
    have he : Function.Exact f g := by
      intro z
      obtain ⟨x,rfl⟩ := (P i).mkQ_surjective z
      constructor
      · intro hx
        have hxi : x.val ∈ L.exteriorFiltration D (i+1) :=
          (Submodule.Quotient.mk_eq_zero (P (i+1))).mp hx
        refine ⟨Submodule.Quotient.mk (⟨x.val,hxi⟩ : L.exteriorFiltration D (i+1)), ?_⟩
        rfl
      · rintro ⟨w,hw⟩
        obtain ⟨y,rfl⟩ := (L.exteriorFiltrationStep D i).mkQ_surjective w
        rw [← hw]
        apply (Submodule.Quotient.mk_eq_zero (P (i+1))).mpr
        exact y.property
    have hlen := Module.length_eq_add_of_exact f g hf
      (Submodule.factor_surjective hP) he
    have hs : Module.length A (L.ExteriorStepQuotient D i)=
        L.originalStepBinomialLength D i := by
      letI := L.normStepModule D i
      exact L.exteriorStepQuotient_length D i
    exact hlen.trans (congrArg (fun x => x+Module.length A (Q (i+1))) hs)
  have hterminal : Module.length A (Q t)=0 := by
    have hP : P t=⊤ := by
      apply top_unique
      intro x _
      exact x.property
    change Module.length A (T ⧸ P t)=0
    rw [hP]
    exact Module.length_eq_zero
  have hsum : ∀ k, k≤t → Module.length A (Q 0)=
      (∑ i∈Finset.range k,L.originalStepBinomialLength D i)+Module.length A (Q k) := by
    intro k
    induction k with
    | zero => intro _;simp
    | succ k ih =>
      intro hk
      calc
        Module.length A (Q 0) =
          (∑ i∈Finset.range k,L.originalStepBinomialLength D i)+Module.length A (Q k) :=
            ih (by omega)
        _ = (∑ i∈Finset.range (k+1),L.originalStepBinomialLength D i)+
            Module.length A (Q (k+1)) := by
          rw [hstep k (by omega),Finset.sum_range_succ,add_assoc]
  simpa only [hterminal,add_zero,originalStepBinomialLength] using hsum t le_rfl
end LocalDensityMass.BasedLattice
