import LocalDensityMass.Invariants.SmoothStageFinitePointCylinder

/-! Centered coordinates on the whole smooth-stage cylinder. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section07

/-- Adding a multiple of the depth power of a nonzero element parametrizes
its entire coordinate coset and shifts every further reduction depth. -/
theorem principalPowerCoset_parameters {A ι : Type*} [CommRing A] [IsDomain A]
    (π : A) (hπ : π ≠ 0) (r : ℕ) (a : ι → A) :
    let J (s : ℕ) := Ideal.span ({π ^ s} : Set A)
    let red (s : ℕ) := Ideal.Quotient.mk (J s)
    ∃ e : (ι → A) ≃ {v : ι → A // ∀ j, red r (v j) = red r (a j)},
      (∀ u j, (e u).val j = a j + π ^ r * u j) ∧
      ∀ (s : ℕ) (u v : ι → A),
        (∀ j, red (r + s) ((e u).val j) = red (r + s) ((e v).val j)) ↔
          ∀ j, red s (u j) = red s (v j) := by
  classical
  intro J red
  have hp : π ^ r ≠ 0 := pow_ne_zero r hπ
  let g (u : ι → A) : {v : ι → A // ∀ j, red r (v j) = red r (a j)} :=
    ⟨fun j => a j + π ^ r * u j, fun j => Ideal.Quotient.eq.mpr (by
      change a j + π ^ r * u j - a j ∈ J r
      rw [add_sub_cancel_left]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))⟩
  have hg : Function.Bijective g := by
    constructor
    · intro u v h
      funext j
      exact mul_left_cancel₀ hp
        (add_left_cancel (congrArg (fun w => w.val j) h))
    · intro v
      have hv (j : ι) : ∃ b, v.val j - a j = π ^ r * b :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (v.property j))
      choose u hu using hv
      refine ⟨u, Subtype.ext (funext fun j => ?_)⟩
      change a j + π ^ r * u j = v.val j
      rw [← hu]
      ring
  let e := Equiv.ofBijective g hg
  refine ⟨e, fun _ _ => rfl, ?_⟩
  intro s u v
  have hs (j : ι) :
      red (r + s) ((e u).val j) = red (r + s) ((e v).val j) ↔
        red s (u j) = red s (v j) := by
    have hd : a j + π ^ r * u j - (a j + π ^ r * v j) =
        π ^ r * (u j - v j) := by ring
    change Ideal.Quotient.mk (J (r + s)) (a j + π ^ r * u j) =
      Ideal.Quotient.mk (J (r + s)) (a j + π ^ r * v j) ↔
        Ideal.Quotient.mk (J s) (u j) = Ideal.Quotient.mk (J s) (v j)
    simp only [Ideal.Quotient.eq, hd, J, Ideal.mem_span_singleton, pow_add]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, mul_left_cancel₀ hp (by simpa only [mul_assoc] using hb)⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, by rw [hb, mul_assoc]⟩
  exact forall_congr' hs

end LocalDensityMass.Manuscript.Section07

open IsLocalRing
open LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- In the determinant chart, scaling by the depth power of the
uniformizer about any chosen centre parametrizes the whole point cylinder. -/
theorem density_smoothStageCylinderScaling
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (z : (L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer 1) :
    let B := (L.geometricDilatationStage D m).carrier
    let d := n * (n - 1) / 2
    let b := L.integralInvariantBasis D m hm
    let J (r : ℕ) := Ideal.span ({D.uniformizer ^ r} : Set A)
    let R := CongruenceRing D.uniformizer
    let red (r : ℕ) : A →ₐ[A] R r := Ideal.Quotient.mkₐ A (J r)
    let s := D.densityQuotientReductionLE
    let P := {x : B →ₐ[A] A // (red 1).comp x = z}
    let Pr (r : ℕ) (hr : 0 < r) := {w : B →ₐ[A] R r // (s 1 r hr).comp w = z}
    ∃ (f : B) (i : MvPolynomial (ULift.{u} (Fin d)) A →ₐ[A] Localization.Away f)
      (z' : Localization.Away f →ₐ[A] R 1),
      z f ≠ 0 ∧ z'.comp (Algebra.algHom A B (Localization.Away f)) = z ∧
      (letI : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) :=
        i.toAlgebra; Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) A)
          (Localization.Away f)) ∧
      (∃ (ea : ULift.{u} (Fin d) ≃ Fin d)
        (c : Module.Basis (ULift.{u} (Fin d)) (Localization.Away f) Ω[Localization.Away f⁄A]),
        (∀ j, c j = KaehlerDifferential.D A (Localization.Away f) (i (MvPolynomial.X j))) ∧
          IsUnit (((awayChart_cotangentBasis b f).reindex ea.symm).det c)) ∧
      let C := {v : ULift.{u} (Fin d) → A // ∀ j, red 1 (v j) = z' (i (MvPolynomial.X j))}
      let Cr (r : ℕ) (hr : 0 < r) :=
        {v : ULift.{u} (Fin d) → R r // ∀ j, s 1 r hr (v j) = z' (i (MvPolynomial.X j))}
      ∃ (e : P ≃ C) (er : ∀ r hr, Pr r hr ≃ Cr r hr),
        (∀ (x : P) (y : Localization.Away f →ₐ[A] A),
          y.comp (Algebra.algHom A B (Localization.Away f)) = x.val →
          ∀ j, (e x).val j = y (i (MvPolynomial.X j))) ∧
        (∀ r hr (w : Pr r hr) (y : Localization.Away f →ₐ[A] R r),
          y.comp (Algebra.algHom A B (Localization.Away f)) = w.val →
          ∀ j, (er r hr w).val j = y (i (MvPolynomial.X j))) ∧
        ∀ (r : ℕ) (hr : 0 < r) (w : Pr r hr),
          let Fibre := {x : P // (red r).comp x.val = w.val}
          ∀ x : Fibre, ∃ N : (ULift.{u} (Fin d) → A) ≃ Fibre,
            N 0 = x ∧
            (∀ u j, (e (N u).val).val j =
              (e x.val).val j + D.uniformizer ^ r * u j) ∧
            ∀ (a : ℕ) (u v : ULift.{u} (Fin d) → A),
              (∀ j, red (r + a) ((e (N u).val).val j) =
                red (r + a) ((e (N v).val).val j)) ↔ ∀ j, red a (u j) = red a (v j) := by
  intro B d b J R red s P Pr
  obtain ⟨f, i, z', hf, hz, he, hb, e, er, heval, hEval, fibre⟩ :=
    L.density_smoothStageFinitePointCylinder D m hm z
  refine ⟨f, i, z', hf, hz, he, hb, e, er, heval, hEval, ?_⟩
  intro r hr w Fibre x
  obtain ⟨E, hE⟩ := fibre r hr w
  obtain ⟨G, hG, shifted⟩ :=
    principalPowerCoset_parameters D.uniformizer D.uniformizer_irreducible.ne_zero r (E x).val
  have hlabel (v : ULift.{u} (Fin d) → A) :
      (∀ j, red r (v j) = red r ((E x).val j)) ↔
        ∀ j, red r (v j) = (er r hr w).val j :=
    forall_congr' fun j => by rw [(E x).property j]
  let transfer := Equiv.subtypeEquivRight hlabel
  let N : (ULift.{u} (Fin d) → A) ≃ Fibre := G.trans (transfer.trans E.symm)
  have hN (u : ULift.{u} (Fin d) → A) : (E (N u)).val = (G u).val := by
    change (E (E.symm (transfer (G u)))).val = _
    rw [E.apply_symm_apply]
    rfl
  refine ⟨N, ?_, ?_, ?_⟩
  · apply E.injective
    apply Subtype.ext
    funext j
    rw [hN, hG]
    simp
  · intro u j
    rw [← hE (N u), hN, hG, hE x]
  · intro a u v
    rw [← hE (N u), ← hE (N v), hN, hN]
    exact shifted a u v

end LocalDensityMass.BasedLattice
