import LocalDensityMass.Invariants.CylinderRefinementSums
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-! Finite sampling error on one branch of the whole Cho model. -/

noncomputable section

open scoped BigOperators

namespace LocalDensityMass.Manuscript.Section07

/-- The error between fine and coarse samples is bounded by the mass of
one first-residue branch times the coarse oscillation bound. -/
theorem cylinderSample_sub_le {P Q W : Type*} [Fintype P] [Fintype Q]
    [Field W] [LinearOrder W] [IsStrictOrderedRing W]
    (f : Q → P) (q d j r : ℕ) (hq : 0 < q) (hj : 0 < j) (h : j ≤ r)
    (hcard : ∀ p, Nat.card {x : Q // f x = p} = q ^ ((r - j) * d))
    (hQ : Nat.card Q = q ^ ((r - 1) * d))
    (fine : Q → W) (coarse : P → W) (ε : W)
    (hε : ∀ x, |fine x - coarse (f x)| ≤ ε) :
    |(∑ x, fine x) / (q : W) ^ (r * d) -
      (∑ p, coarse p) / (q : W) ^ (j * d)| ≤ ε / (q : W) ^ d := by
  have hqW : (0 : W) < q := Nat.cast_pos.mpr hq
  have hden : 0 < (q : W) ^ (r * d) := pow_pos hqW _
  rw [← cylinderSum_div_pow_comp f q d j r hq.ne' h hcard coarse,
    ← sub_div, abs_div, abs_of_pos hden, ← Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ x, |fine x - coarse (f x)|) / (q : W) ^ (r * d) :=
      (div_le_div_iff_of_pos_right hden).mpr (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ _x : Q, ε) / (q : W) ^ (r * d) :=
      (div_le_div_iff_of_pos_right hden).mpr (Finset.sum_le_sum fun x _ => hε x)
    _ = ε / (q : W) ^ d := by
      have hd : (r - 1) * d + d = r * d := by
        calc
          _ = ((r - 1) + 1) * d := by rw [Nat.add_mul, one_mul]
          _ = _ := congrArg (· * d) (Nat.sub_add_cancel (hj.trans_le h))
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hQ,
        nsmul_eq_mul, Nat.cast_pow, ← hd, pow_add]
      exact mul_div_mul_left _ _ (pow_ne_zero _ hqW.ne')

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

open LocalDensityMass.Manuscript.Section07

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- For any integral samples of the points on one first-residue
branch, the two positive-depth weighted sums differ by at most the
coarse-cylinder oscillation bound times the mass of the branch. -/
theorem density_Cylinder_sampleBound {W : Type*}
    [Field W] [LinearOrder W] [IsStrictOrderedRing W]
    (z : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer 1)
    (j r : ℕ) (hj : 0 < j) (h : j ≤ r) :
    let B := L.wholeRhoFibreRing D
    let R := CongruenceRing D.uniformizer
    let s := D.densityQuotientReductionLE
    let red (k : ℕ) : A →ₐ[A] R k := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ k})
    let P (k : ℕ) (hk : 0 < k) := {x : B →ₐ[A] R k // (s 1 k hk).comp x = z}
    let X := {x : B →ₐ[A] A // (red 1).comp x = z}
    let hr := hj.trans_le h
    letI : Finite (B →ₐ[A] R j) := L.density_Point_finite D j
    letI : Finite (B →ₐ[A] R r) := L.density_Point_finite D r
    letI : Fintype (P j hj) := Fintype.ofFinite _
    letI : Fintype (P r hr) := Fintype.ofFinite _
    let d := n * (n - 1) / 2
    let q := (Nat.card κ : W)
    ∀ (coarse : P j hj → X) (fine : P r hr → X) (test : X → W) (ε : W),
      (∀ p, (red j).comp (coarse p).val = p.val) →
      (∀ x, (red r).comp (fine x).val = x.val) →
      (∀ x y : X, (red j).comp x.val = (red j).comp y.val → |test x - test y| ≤ ε) →
      |(∑ x, test (fine x)) / q ^ (r * d) -
        (∑ p, test (coarse p)) / q ^ (j * d)| ≤ ε / q ^ d := by
  intro B R s red P X hr d q coarse fine test ε hCoarse hFine hOsc
  let : Finite (B →ₐ[A] R j) := L.density_Point_finite D j
  let : Finite (B →ₐ[A] R r) := L.density_Point_finite D r
  let : Fintype (P j hj) := Fintype.ofFinite _
  let : Fintype (P r hr) := Fintype.ofFinite _
  have hcomp : (s 1 j hj).comp (s j r h) = s 1 r hr := by
    apply AlgHom.ext
    intro t
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
    rfl
  let f (x : P r hr) : P j hj :=
    ⟨(s j r h).comp x.val, by rw [← AlgHom.comp_assoc, hcomp, x.property]⟩
  have hcard (p : P j hj) :
      Nat.card {x : P r hr // f x = p} = Nat.card κ ^ ((r - j) * d) := by
    let e₁ :
        {x : P r hr // f x = p} ≃ {x : P r hr // (s j r h).comp x.val = p.val} :=
      Equiv.subtypeEquivRight (fun x => ⟨congrArg Subtype.val, fun eq => Subtype.ext eq⟩)
    let e₂ : {x : P r hr // (s j r h).comp x.val = p.val} ≃
        {x : B →ₐ[A] R r // (s j r h).comp x = p.val} :=
      Equiv.subtypeSubtypeEquivSubtype
        (p := fun x : B →ₐ[A] R r => (s 1 r hr).comp x = z)
        (q := fun x => (s j r h).comp x = p.val) (fun hx => by
          rw [← hcomp, AlgHom.comp_assoc, hx]
          exact p.property)
    exact (Nat.card_congr (e₁.trans e₂)).trans (L.density_PointFiber_card D j r hj h p.val)
  have hQ : Nat.card (P r hr) = Nat.card κ ^ ((r - 1) * d) :=
    L.density_PointFiber_card D 1 r Nat.one_pos hr z
  have hred : (s j r h).comp (red r) = red j := AlgHom.ext fun _ => rfl
  apply cylinderSample_sub_le f (Nat.card κ) d j r (Nat.card_pos (α := κ)) hj h
    hcard hQ (fun x => test (fine x)) (fun p => test (coarse p)) ε
  intro x
  apply hOsc
  calc
    _ = (s j r h).comp x.val := by rw [← hred, AlgHom.comp_assoc, hFine]
    _ = _ := (hCoarse (f x)).symm

end LocalDensityMass.BasedLattice
