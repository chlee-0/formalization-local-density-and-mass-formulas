import LocalDensityMass.LocalDensity.Dyadic.DensitySmoothPointCount

/-! Fibres of reduction over a prescribed point of the whole Cho model. -/

noncomputable section
open IsLocalRing

namespace LocalDensityMass
universe u
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]

namespace DyadicBase
variable (D : DyadicBase A κ)

/-- Reduction between the congruence rings at arbitrary comparable levels. -/
def densityQuotientReductionLE (j r : ℕ) (h : j ≤ r) :
    CongruenceRing D.uniformizer r →ₐ[A] CongruenceRing D.uniformizer j :=
  Ideal.Quotient.factorₐ A
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow D.uniformizer h))

@[simp]
theorem density_quotientReductionLE_mk (j r : ℕ) (h : j ≤ r) (a : A) :
    D.densityQuotientReductionLE j r h
      (Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ r}) a) =
      Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ j}) a := rfl

private theorem quotientReductionLE_refl (j : ℕ) :
    D.densityQuotientReductionLE j j (le_refl j) = AlgHom.id A _ := by
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

private theorem quotientReductionLE_succ (j r : ℕ) (h : j ≤ r) :
    D.densityQuotientReductionLE j (r + 1) (h.trans (Nat.le_succ r)) =
      (D.densityQuotientReductionLE j r h).comp (D.densityQuotientReduction r) := by
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl
end DyadicBase

private def fiberCompEquiv {P Q R : Type*} (f : Q → P) (g : R → Q) (p : P) :
    {z : R // f (g z) = p} ≃ Σ y : {x : Q // f x = p}, {z : R // g z = y.val} where
  toFun z := ⟨⟨g z.val, z.property⟩, ⟨z.val, rfl⟩⟩
  invFun z := ⟨z.2.val, (congrArg f z.2.property).trans z.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    change g z = y at hz
    cases hz
    rfl

namespace BasedLattice
variable {F : Type u} [IsAdicComplete (maximalIdeal A) A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

private theorem stagePointFiber_card_add (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (j k : ℕ) (hj : 0 < j)
    (p : (L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer j) :
    Nat.card {g : (L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer (j + k) //
      (D.densityQuotientReductionLE j (j + k) (by omega)).comp g = p} =
      Nat.card κ ^ (k * (n * (n - 1) / 2)) := by
  classical
  induction k with
  | zero =>
    simp only [Nat.add_zero, DyadicBase.quotientReductionLE_refl, AlgHom.id_comp,
      Nat.zero_mul, pow_zero]
    let : Unique {g : (L.geometricDilatationStage D m).carrier →ₐ[A]
        CongruenceRing D.uniformizer j // g = p} :=
      { default := ⟨p, rfl⟩
        uniq := fun g => Subtype.ext g.property }
    exact Nat.card_unique
  | succ k ih =>
    let B := (L.geometricDilatationStage D m).carrier
    let Q := B →ₐ[A] CongruenceRing D.uniformizer (j + k)
    let R := B →ₐ[A] CongruenceRing D.uniformizer (j + k + 1)
    let d := n * (n - 1) / 2
    let f : Q → (B →ₐ[A] CongruenceRing D.uniformizer j) :=
      fun g => (D.densityQuotientReductionLE j (j + k) (by omega)).comp g
    let g : R → Q := fun z => (D.densityQuotientReduction (j + k)).comp z
    let : Finite Q := L.density_stagePoint_finite D m hm (j + k)
    let : Finite R := L.density_stagePoint_finite D m hm (j + k + 1)
    let : Fintype {y : Q // f y = p} := Fintype.ofFinite _
    change Nat.card {z : R //
      (D.densityQuotientReductionLE j (j + k + 1) (by omega)).comp z = p} =
      Nat.card κ ^ (k.succ * d)
    rw [D.quotientReductionLE_succ j (j + k) (by omega)]
    change Nat.card {z : R // f (g z) = p} = Nat.card κ ^ (k.succ * d)
    calc
      _ = Nat.card (Σ y : {x : Q // f x = p}, {z : R // g z = y.val}) :=
        Nat.card_congr (fiberCompEquiv f g p)
      _ = ∑ y : {x : Q // f x = p}, Nat.card {z : R // g z = y.val} := Nat.card_sigma
      _ = ∑ _y : {x : Q // f x = p}, Nat.card κ ^ d := by
        apply Finset.sum_congr rfl
        intro y _
        exact L.density_stagePointFiber_card D m hm (j + k) (by omega) y.val
      _ = Nat.card {y : Q // f y = p} * Nat.card κ ^ d := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card,
          Nat.cast_id]
      _ = Nat.card κ ^ (k.succ * d) := by
        rw [show Nat.card {y : Q // f y = p} = Nat.card κ ^ (k * d) from ih,
          Nat.succ_mul, Nat.pow_add]

/-- Count the lifts of a prescribed point of the whole Cho model. -/
theorem density_PointFiber_card (j r : ℕ) (hj : 0 < j) (h : j ≤ r)
    (p : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer j) :
    Nat.card {g : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r //
      (D.densityQuotientReductionLE j r h).comp g = p} =
      Nat.card κ ^ ((r - j) * (n * (n - 1) / 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  let m := L.geometricDilatationStage_identityDefect D 0
  let e := L.wholeRhoSourceAlgEquiv D m (le_refl m)
  let red := D.densityQuotientReductionLE j (j + k) h
  let p' := p.comp e.symm.toAlgHom
  let B := (L.geometricDilatationStage D m).carrier
  let pointEquiv : {g : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer (j + k) //
      red.comp g = p} ≃
      {g : B →ₐ[A] CongruenceRing D.uniformizer (j + k) // red.comp g = p'} :=
    { toFun := fun g => ⟨g.val.comp e.symm.toAlgHom, by
        apply AlgHom.ext
        intro x
        exact AlgHom.congr_fun g.property (e.symm x)⟩
      invFun := fun g => ⟨g.val.comp e.toAlgHom, by
        apply AlgHom.ext
        intro x
        have hx := AlgHom.congr_fun g.property (e x)
        change red (g.val (e x)) = p (e.symm (e x)) at hx
        change red (g.val (e x)) = p x
        simpa only [e.symm_apply_apply] using hx⟩
      left_inv := fun g => by
        apply Subtype.ext
        apply AlgHom.ext
        intro x
        change g.val (e.symm (e x)) = g.val x
        rw [e.symm_apply_apply]
      right_inv := fun g => by
        apply Subtype.ext
        apply AlgHom.ext
        intro x
        change g.val (e (e.symm x)) = g.val x
        rw [e.apply_symm_apply] }
  rw [Nat.add_sub_cancel_left]
  exact (Nat.card_congr pointEquiv).trans (stagePointFiber_card_add L D m (le_refl m) j k hj p')

end BasedLattice
end LocalDensityMass
