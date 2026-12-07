import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.FiniteType
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic

/-! # O4a: invariance under the whole stabilizer after a power of two

The final export takes a finite-type commutative Hopf algebra G over a closed field of
characteristic two and its whole Hopf ideal D. Rational right invariance of a
function gives one bound N such that every power 2^n with n >= N is right invariant
under D over every value algebra. Neither G nor D is assumed reduced or smooth.

The right coaction is constructed from the two universal points on G tensor (G/D).
Its difference from the first-factor inclusion vanishes at every rational point, hence is
nilpotent by the TauCeti Nullstellensatz. Frobenius kills this difference. The
all-test endpoint uses the whole ideal and its quotient point subgroup.

This is O4a only. Finite-family coefficient invariance, projective-orbit descent,
properness, constancy, H3/H5, hB and the multiplicative-type criterion for the center are not supplied by this module.
-/

noncomputable section
open WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.WholeStabilizerInvariance

universe u v w

/-- A nilpotent difference is killed by every sufficiently high power of two. -/
theorem exists_eventually_pow_eq {A : Type*} [CommRing A] [CharP A 2]
    {a b : A} (h : IsNilpotent (a - b)) :
    ∃ N : ℕ, ∀ n ≥ N, a ^ (2 ^ n) = b ^ (2 ^ n) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpow : (a - b) ^ (2 ^ n) = 0 :=
    pow_eq_zero_of_le (hn.trans (Nat.lt_pow_self (by decide : 1 < 2)).le) hN
  rwa [sub_pow_char_pow, sub_eq_zero] at hpow

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
variable {Q : Type u} [CommRing Q] [Algebra k Q]

/-- Multiplication by the point defined by q, in the tensor product coordinates.
For q the quotient by D this is the right action of the whole closed subgroup. -/
def rightCoaction (q : H →ₐ[k] Q) : H →ₐ[k] H ⊗[k] Q :=
  (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] Q) *
    toConv ((Algebra.TensorProduct.includeRight : Q →ₐ[k] H ⊗[k] Q).comp q)).ofConv

/-- Evaluation of the universal right multiplication map after any algebra homomorphism. -/
theorem comp_rightCoaction (q : H →ₐ[k] Q) {A : Type w} [CommRing A] [Algebra k A]
    (phi : H ⊗[k] Q →ₐ[k] A) :
    phi.comp (rightCoaction q) =
      (toConv (phi.comp Algebra.TensorProduct.includeLeft) *
        toConv ((phi.comp Algebra.TensorProduct.includeRight).comp q)).ofConv := by
  exact AlgHom.comp_convMul_distrib phi _ _

/-- A tensor equality gives right invariance at arbitrary algebra-valued points. -/
theorem eval_rightCoaction_eq (q : H →ₐ[k] Q) {b : H}
    (hb : rightCoaction q b = (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] Q) b)
    {A : Type w} [CommRing A] [Algebra k A] (g : H →ₐ[k] A) (d : Q →ₐ[k] A) :
    (toConv g * toConv (d.comp q)).ofConv b = g b := by
  have hh := congrArg (Algebra.TensorProduct.productMap g d) hb
  have he := comp_rightCoaction q (Algebra.TensorProduct.productMap g d)
  rw [Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right] at he
  change ((Algebra.TensorProduct.productMap g d).comp (rightCoaction q)) b =
    ((Algebra.TensorProduct.productMap g d).comp Algebra.TensorProduct.includeLeft) b at hh
  rw [he, Algebra.TensorProduct.productMap_left] at hh
  exact hh

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k Q]

/-- Rational right invariance makes the universal difference nilpotent, with no
reducedness assumption on either factor. -/
theorem difference_isNilpotent (q : H →ₐ[k] Q) (a : H)
    (hfix : ∀ (g : H →ₐ[k] k) (d : Q →ₐ[k] k),
      (toConv g * toConv (d.comp q)).ofConv a = g a) :
    IsNilpotent (rightCoaction q a -
      (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] Q) a) := by
  letI : Algebra.FiniteType k (H ⊗[k] Q) := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k H)
    (inferInstance : Algebra.FiniteType H (H ⊗[k] Q))
  apply (TauCeti.forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := k) _).mp
  intro phi
  rw [map_sub, sub_eq_zero]
  have h := congrArg (fun f : H →ₐ[k] k ↦ f a) (comp_rightCoaction q phi)
  exact h.trans (hfix _ _)

/-- Rational right invariance yields a tensor equality for all sufficiently high
powers of two. The exponent is independent of the eventual value algebra. -/
theorem exists_eventually_rightCoaction_eq [CharP k 2] [Nontrivial Q]
    (q : H →ₐ[k] Q) (a : H)
    (hfix : ∀ (g : H →ₐ[k] k) (d : Q →ₐ[k] k),
      (toConv g * toConv (d.comp q)).ofConv a = g a) :
    ∃ N : ℕ, ∀ n ≥ N, rightCoaction q (a ^ (2 ^ n)) =
      (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] Q) (a ^ (2 ^ n)) := by
  letI : Nontrivial (H ⊗[k] Q) :=
    (Algebra.TensorProduct.productMap
      ((Algebra.ofId k Q).comp (Bialgebra.counitAlgHom k H))
      (AlgHom.id k Q)).toRingHom.domain_nontrivial
  letI : CharP (H ⊗[k] Q) 2 :=
    charP_of_injective_algebraMap (algebraMap k (H ⊗[k] Q)).injective 2
  obtain ⟨N, hN⟩ := exists_eventually_pow_eq (difference_isNilpotent q a hfix)
  exact ⟨N, fun n hn ↦ by simpa only [map_pow] using hN n hn⟩

/-- For a whole ideal, rational right invariance yields a single exponent valid over
all value algebras. Nontriviality is internal in the Hopf-ideal application below. -/
theorem exists_eventually_ideal_rightInvariant [CharP k 2]
    (I : Ideal H) [Nontrivial (H ⧸ I)] (a : H)
    (hfix : ∀ (g d : H →ₐ[k] k), (∀ x ∈ I, d x = 0) →
      (toConv g * toConv d).ofConv a = g a) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (A : Type v) [CommRing A] [Algebra k A]
      (g d : H →ₐ[k] A), (∀ x ∈ I, d x = 0) →
        (toConv g * toConv d).ofConv (a ^ (2 ^ n)) = g (a ^ (2 ^ n)) := by
  let q : H →ₐ[k] H ⧸ I := Ideal.Quotient.mkₐ k I
  have hr (g : H →ₐ[k] k) (d : H ⧸ I →ₐ[k] k) :
      (toConv g * toConv (d.comp q)).ofConv a = g a := by
    apply hfix
    intro x hx
    change d (Ideal.Quotient.mk I x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  obtain ⟨N, hN⟩ := exists_eventually_rightCoaction_eq q a hr
  refine ⟨N, fun n hn A _ _ g d hd ↦ ?_⟩
  let dQ : H ⧸ I →ₐ[k] A := Ideal.Quotient.liftₐ I d hd
  have hdQ : dQ.comp q = d := Ideal.Quotient.liftₐ_comp I d hd
  simpa only [hdQ] using eval_rightCoaction_eq q (hN n hn) g dQ

open TauCeti

/-- Rational right invariance under the whole stabilizer yields powers invariant
under that same stabilizer on all value algebras. No reducedness or caller nilpotence premise. -/
theorem exists_eventually_whole_rightInvariant [CharP k 2]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) (D : HopfIdeal k G) (a : G)
    (hfix : ∀ (g d : WithConv (G →ₐ[k] k)),
      d ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k) →
        (g * d).ofConv a = g.ofConv a) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (A : Type v) [CommRing A] [Algebra k A]
      (g d : WithConv (G →ₐ[k] A)),
      d ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k A) →
        (g * d).ofConv (a ^ (2 ^ n)) = g.ofConv (a ^ (2 ^ n)) := by
  letI : Algebra.FiniteType k G := G.property
  letI : Nontrivial (G ⧸ D.toIdeal) :=
    (Bialgebra.counitAlgHom k (FiniteTypeCommHopfAlgCat.quotient G D)).toRingHom.domain_nontrivial
  have hf (g d : G →ₐ[k] k) (hd : ∀ x ∈ D.toIdeal, d x = 0) :
      (toConv g * toConv d).ofConv a = g a := by
    apply hfix
    apply (CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj D (CommAlgCat.of k k) _).mpr
    intro x hx
    exact hd x ((HopfIdeal.mem_toIdeal (I := D)).mpr hx)
  obtain ⟨N, hN⟩ := exists_eventually_ideal_rightInvariant D.toIdeal a hf
  refine ⟨N, fun n hn A _ _ g d hd ↦ ?_⟩
  have hkill : ∀ x ∈ D.toIdeal, d.ofConv x = 0 := by
    intro x hx
    exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj D (CommAlgCat.of k A) d).mp hd
      x ((HopfIdeal.mem_toIdeal (I := D)).mp hx)
  simpa only [toConv_ofConv] using hN n hn A g.ofConv d.ofConv hkill

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.WholeStabilizerInvariance
