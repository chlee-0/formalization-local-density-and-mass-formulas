import LocalDensityMass.Invariants.SmoothEtaleResidueChart
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! Congruence cylinders in the same étale coordinates on a residue fibre. -/

noncomputable section

open IsLocalRing

namespace LocalDensityMass.Manuscript.Section07

universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- On a fixed residue branch, the coordinate values determine the whole
point over a nilpotent thickening. -/
theorem etaleChart_nilpotentPoint_eq_iff {ι T K : Type u}
    [CommRing T] [CommRing K] [Algebra A T] [Algebra A K]
    (i : MvPolynomial ι A →ₐ[A] B)
    (he : letI : Algebra (MvPolynomial ι A) B := i.toAlgebra;
      Algebra.FormallyUnramified (MvPolynomial ι A) B)
    (q : T →ₐ[A] K) (hq : IsNilpotent (RingHom.ker q.toRingHom))
    (x y : B →ₐ[A] T) (hxy : q.comp x = q.comp y) :
    x = y ↔ ∀ j, x (i (MvPolynomial.X j)) = y (i (MvPolynomial.X j)) := by
  constructor
  · rintro rfl j
    rfl
  · intro h
    let P := MvPolynomial ι A
    have hi : y.comp i = x.comp i := by
      apply MvPolynomial.algHom_ext
      intro j
      exact (h j).symm
    let : Algebra P B := i.toAlgebra
    let : Algebra P T := (x.comp i).toAlgebra
    let : Algebra.FormallyUnramified P B := he
    let x' : B →ₐ[P] T := { x.toRingHom with commutes' := fun _ => rfl }
    let y' : B →ₐ[P] T :=
      { y.toRingHom with commutes' := fun p => AlgHom.congr_fun hi p }
    have h' : x' = y' :=
      Algebra.FormallyUnramified.ext' q.toRingHom hq x' y' (AlgHom.congr_fun hxy)
    apply AlgHom.ext
    intro b
    change x' b = y' b
    exact AlgHom.congr_fun h' b

private theorem firstPowerReduction_nilpotent (J : Ideal A) {n : ℕ} (hn : 0 < n) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factorₐ A
      (Ideal.pow_le_pow_right (I := J) (show 1 ≤ n from hn))).toRingHom) := by
  refine ⟨n, ?_⟩
  change RingHom.ker (Ideal.Quotient.factor
    (Ideal.pow_le_pow_right (I := J) (show 1 ≤ n from hn))) ^ n = ⊥
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker,
    Ideal.mk_ker, pow_one]

section Depth

variable [IsLocalRing A]

/-- For two integral points in the same residue fibre, equality of
their reductions at positive depth is precisely coordinate congruence
at that depth in the fixed chart. -/
theorem awayChart_depth_eq_iff {ι : Type u} (f : B)
    (i : MvPolynomial ι A →ₐ[A] Localization.Away f)
    (he : letI : Algebra (MvPolynomial ι A) (Localization.Away f) := i.toAlgebra;
      Algebra.FormallyUnramified (MvPolynomial ι A) (Localization.Away f))
    (I : Ideal A) (hI : I = maximalIdeal A ^ 1)
    (z : B →ₐ[A] A ⧸ I) (z' : Localization.Away f →ₐ[A] A ⧸ I)
    (hz : z'.comp (Algebra.algHom A B (Localization.Away f)) = z)
    (coord : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z} → ι → A)
    (hcoord : ∀ (x : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z})
      (y : Localization.Away f →ₐ[A] A),
      y.comp (Algebra.algHom A B (Localization.Away f)) = x.val →
      ∀ j, coord x j = y (i (MvPolynomial.X j)))
    (n : ℕ) (hn : 0 < n) (J : Ideal A) (hJ : J = maximalIdeal A ^ n)
    (x y : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z}) :
    (Ideal.Quotient.mkₐ A J).comp x.val = (Ideal.Quotient.mkₐ A J).comp y.val ↔
      ∀ j, Ideal.Quotient.mk J (coord x j) = Ideal.Quotient.mk J (coord y j) := by
  subst I
  subst J
  let M := maximalIdeal A
  let j := Algebra.algHom A B (Localization.Away f)
  let red := Ideal.Quotient.mkₐ A (M ^ 1)
  let depth := Ideal.Quotient.mkₐ A (M ^ n)
  let : (M ^ 1).IsMaximal := by rw [pow_one]; infer_instance
  let : Field (A ⧸ M ^ 1) := Ideal.Quotient.field _
  let : IsLocalHom red.toRingHom :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let e := awayChart_residueFibreEquiv red f z'
  let lift (s : {x : B →ₐ[A] A // red.comp x = z}) :=
    e.symm ⟨s.val, s.property.trans hz.symm⟩
  have hlift (s : {x : B →ₐ[A] A // red.comp x = z}) : (lift s).val.comp j = s.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨s.val, s.property.trans hz.symm⟩)
  have hrestrict (s : {x : B →ₐ[A] A // red.comp x = z}) :
      (depth.comp (lift s).val).comp j = depth.comp s.val := by
    rw [AlgHom.comp_assoc, hlift]
  have hrestrictEq :
      depth.comp x.val = depth.comp y.val ↔
        depth.comp (lift x).val = depth.comp (lift y).val := by
    rw [← hrestrict x, ← hrestrict y]
    exact (awayChart_restrict_injective f).eq_iff
  let q : A ⧸ M ^ n →ₐ[A] A ⧸ M ^ 1 := Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hn)
  have hq : q.comp depth = red := AlgHom.ext fun _ => rfl
  have hred (s : {x : B →ₐ[A] A // red.comp x = z}) :
      q.comp (depth.comp (lift s).val) = z' := by
    rw [← AlgHom.comp_assoc, hq]
    exact (lift s).property
  rw [hrestrictEq]
  have h := etaleChart_nilpotentPoint_eq_iff i he q (firstPowerReduction_nilpotent M hn)
    (depth.comp (lift x).val) (depth.comp (lift y).val) ((hred x).trans (hred y).symm)
  simpa only [depth, hcoord x _ (hlift x), hcoord y _ (hlift y), AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk] using h

/-- Restrict the given full residue-chart equivalence to any positive-level
cylinder. The image is the product of congruence cosets centred at the same
chart coordinates of the chosen integral point. -/
def awayChart_depthCylinderEquiv {ι : Type u} (f : B)
    (i : MvPolynomial ι A →ₐ[A] Localization.Away f)
    (he : letI : Algebra (MvPolynomial ι A) (Localization.Away f) := i.toAlgebra;
      Algebra.FormallyUnramified (MvPolynomial ι A) (Localization.Away f))
    (I : Ideal A) (hI : I = maximalIdeal A ^ 1)
    (z : B →ₐ[A] A ⧸ I) (z' : Localization.Away f →ₐ[A] A ⧸ I)
    (hz : z'.comp (Algebra.algHom A B (Localization.Away f)) = z)
    (e : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z} ≃
      {v : ι → A // ∀ j, Ideal.Quotient.mk I (v j) = z' (i (MvPolynomial.X j))})
    (heval : ∀ (x : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z})
      (y : Localization.Away f →ₐ[A] A),
      y.comp (Algebra.algHom A B (Localization.Away f)) = x.val →
      ∀ j, (e x).val j = y (i (MvPolynomial.X j)))
    (n : ℕ) (hn : 0 < n) (J : Ideal A) (hJ : J = maximalIdeal A ^ n)
    (x₀ : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z}) :
    {x : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z} //
      (Ideal.Quotient.mkₐ A J).comp x.val = (Ideal.Quotient.mkₐ A J).comp x₀.val} ≃
    {v : ι → A // ∀ j, v j - (e x₀).val j ∈ J} := by
  let e' := e.subtypeEquiv (q := fun v => ∀ j, v.val j - (e x₀).val j ∈ J) (fun x => by
    simpa only [Ideal.Quotient.eq] using
      awayChart_depth_eq_iff f i he I hI z z' hz (fun y => (e y).val) heval n hn J hJ x x₀)
  have hJI : J ≤ I := by
    rw [hJ, hI]
    exact Ideal.pow_le_pow_right hn
  refine e'.trans {
    toFun := fun v => ⟨v.val.val, v.property⟩
    invFun := fun v => ⟨⟨v.val, ?_⟩, v.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  intro j
  exact (Ideal.Quotient.eq.mpr (hJI (v.property j))).trans ((e x₀).property j)

end Depth

end LocalDensityMass.Manuscript.Section07
