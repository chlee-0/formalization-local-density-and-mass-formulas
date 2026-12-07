import LocalDensityMass.Invariants.EtaleFiniteResidueCoordinates
import LocalDensityMass.Invariants.SmoothStageResidueChart
import LocalDensityMass.LocalDensity.Dyadic.DensityPointFibers

/-! Compatible finite coordinates on the smooth-stage residue fibre. -/

noncomputable section

open IsLocalRing

namespace LocalDensityMass.Manuscript.Section07

universe u

variable {A B ι : Type u} [CommRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A] [CommRing B] [Algebra A B]

/-- One away chart describes the finite fibres at all positive powers of the
maximal ideal, compatibly with the canonical quotient maps. -/
theorem awayChart_finiteQuotientCoordinates
    (J : ℕ → Ideal A) (hJ : ∀ r, J r = maximalIdeal A ^ r)
    (f : B) (i : MvPolynomial ι A →ₐ[A] Localization.Away f)
    (he : letI : Algebra (MvPolynomial ι A) (Localization.Away f) := i.toAlgebra;
      Algebra.FormallyEtale (MvPolynomial ι A) (Localization.Away f))
    (z : B →ₐ[A] A ⧸ J 1) (z' : Localization.Away f →ₐ[A] A ⧸ J 1)
    (hz : z'.comp (Algebra.algHom A B (Localization.Away f)) = z) :
    let s (k r : ℕ) (h : k ≤ r) : A ⧸ J r →ₐ[A] A ⧸ J k :=
      Ideal.Quotient.factorₐ A (by rw [hJ r, hJ k]; exact Ideal.pow_le_pow_right h)
    let P (r : ℕ) (hr : 0 < r) := {w : B →ₐ[A] A ⧸ J r // (s 1 r hr).comp w = z}
    let C (r : ℕ) (hr : 0 < r) :=
      {v : ι → A ⧸ J r // ∀ j, s 1 r hr (v j) = z' (i (MvPolynomial.X j))}
    ∃ e : ∀ r hr, P r hr ≃ C r hr,
      (∀ r hr (w : P r hr) (y : Localization.Away f →ₐ[A] A ⧸ J r),
        y.comp (Algebra.algHom A B (Localization.Away f)) = w.val →
        ∀ j, (e r hr w).val j = y (i (MvPolynomial.X j))) ∧
      ∀ k r (hk : 0 < k) (h : k ≤ r) (w : P r (hk.trans_le h)),
        ∃ v : P k hk, v.val = (s k r h).comp w.val ∧
          (e k hk v).val = fun j => s k r h ((e r (hk.trans_le h) w).val j) := by
  have hJ' : J = fun r => maximalIdeal A ^ r := funext hJ
  subst J
  intro s P C
  let M := maximalIdeal A
  let : (M ^ 1).IsMaximal := by rw [pow_one]; infer_instance
  let : Field (A ⧸ M ^ 1) := Ideal.Quotient.field _
  have localReduction (r : ℕ) (hr : 0 < r) : IsLocalHom (s 1 r hr).toRingHom := by
    let : Nontrivial (A ⧸ M ^ r) := (s 1 r hr).toRingHom.domain_nontrivial
    let : IsLocalRing (A ⧸ M ^ r) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    apply IsLocalHom.of_surjective
    intro t
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hLevel (r : ℕ) (hr : 0 < r) :
      ∃ e : P r hr ≃ C r hr,
        ∀ (w : P r hr) (y : Localization.Away f →ₐ[A] A ⧸ M ^ r),
          y.comp (Algebra.algHom A B (Localization.Away f)) = w.val →
          ∀ j, (e w).val j = y (i (MvPolynomial.X j)) := by
    let : IsLocalHom (s 1 r hr).toRingHom := localReduction r hr
    have hnil : IsNilpotent (RingHom.ker (s 1 r hr).toRingHom) := by
      refine ⟨r, ?_⟩
      change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right hr :
        M ^ r ≤ M ^ 1)) ^ r = ⊥
      rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker,
        Ideal.mk_ker, pow_one]
    have hred : (s 1 r hr).comp (Ideal.Quotient.mkₐ A (M ^ r)) =
        Ideal.Quotient.mkₐ A (M ^ 1) := AlgHom.ext fun _ => rfl
    exact awayChart_finiteResidueCoordinates M f i he (Ideal.Quotient.mkₐ A (M ^ r))
      Ideal.Quotient.mk_surjective (s 1 r hr) hnil hred z z' hz
  choose e heval using hLevel
  refine ⟨e, heval, ?_⟩
  intro k r hk h w
  let : IsLocalHom (s 1 r (hk.trans_le h)).toRingHom := localReduction r (hk.trans_le h)
  have hcomp : (s 1 k hk).comp (s k r h) = s 1 r (hk.trans_le h) := by
    ext t
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
    rfl
  refine ⟨⟨(s k r h).comp w.val, by rw [← AlgHom.comp_assoc, hcomp, w.property]⟩, rfl, ?_⟩
  exact awayChart_finiteCoordinates_natural (s k r h) _ _ hcomp f i z z' hz
    (fun v => (e r (hk.trans_le h) v).val) (fun v => (e k hk v).val)
    (heval r (hk.trans_le h)) (heval k hk) w

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

open LocalDensityMass.Manuscript.Section07
universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- At a prescribed first-quotient point of the terminal stage,
one chart of the invariant rank gives finite coordinates at every positive
depth. The bijections commute with the comparable-depth maps. -/
theorem density_smoothStageFiniteResidueCoordinates
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (z : (L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer 1) :
    let B := (L.geometricDilatationStage D m).carrier
    let d := n * (n - 1) / 2
    let R := CongruenceRing D.uniformizer
    let s := D.densityQuotientReductionLE
    let P (r : ℕ) (hr : 0 < r) := {w : B →ₐ[A] R r // (s 1 r hr).comp w = z}
    ∃ (f : B) (i : MvPolynomial (ULift.{u} (Fin d)) A →ₐ[A] Localization.Away f)
      (z' : Localization.Away f →ₐ[A] R 1),
      z f ≠ 0 ∧ z'.comp (Algebra.algHom A B (Localization.Away f)) = z ∧
      (letI : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) :=
        i.toAlgebra; Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) A)
          (Localization.Away f)) ∧
      let C (r : ℕ) (hr : 0 < r) :=
        {v : ULift.{u} (Fin d) → R r // ∀ j, s 1 r hr (v j) = z' (i (MvPolynomial.X j))}
      ∃ e : ∀ r hr, P r hr ≃ C r hr,
        (∀ r hr (w : P r hr) (y : Localization.Away f →ₐ[A] R r),
          y.comp (Algebra.algHom A B (Localization.Away f)) = w.val →
          ∀ j, (e r hr w).val j = y (i (MvPolynomial.X j))) ∧
        ∀ k r (hk : 0 < k) (h : k ≤ r) (w : P r (hk.trans_le h)),
          ∃ v : P k hk, v.val = (s k r h).comp w.val ∧
            (e k hk v).val = fun j => s k r h ((e r (hk.trans_le h) w).val j) := by
  intro B d R s P
  obtain ⟨f, i, z', hf, hz, he, _⟩ := L.density_smoothStageResidueChart D m hm z
  refine ⟨f, i, z', hf, hz, he, ?_⟩
  let J (r : ℕ) := Ideal.span ({D.uniformizer ^ r} : Set A)
  have hJ (r : ℕ) : J r = maximalIdeal A ^ r := by
    change Ideal.span ({D.uniformizer ^ r} : Set A) = maximalIdeal A ^ r
    rw [D.uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  exact awayChart_finiteQuotientCoordinates J hJ f i he z z' hz

end LocalDensityMass.BasedLattice
