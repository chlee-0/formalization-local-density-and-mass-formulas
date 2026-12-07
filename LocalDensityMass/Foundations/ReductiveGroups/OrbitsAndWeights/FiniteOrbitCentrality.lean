import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.AlgebraicGeometry.Properties
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.FiniteOrbitCoefficients
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ClosedOrbitConstancy

/-! # O7: centrality from the same finite whole-stabilizer orbit

O6 gives scalar powers of the same O4b coefficients. In the domain supplied by reduced
irreducible G, IsIntegral.of_pow removes the power. The closed-field theorem is applied
only to the canonical integral closure, not under a false premise that all of G is integral.
Lift the monic O4b polynomial to k; its root functions are therefore scalar.
Evaluation at g and the identity proves centrality of the rational point z.

The whole line stabilizer, closed projective orbit, m/hm and finite conjugation
orbit are literal. No caller scalar/monic/root/permutation/centrality certificate is added
to the final endpoint. Finite orbit remains explicit for O3; O1/O2/O3 application,
H5, central quotient induction, hS/hB and the multiplicative-type criterion for the center remain open. Generic algebra lemmas have no
characteristic premise; O6/O4b application needs characteristic two.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry WithConv Polynomial

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.FiniteOrbitCentrality
universe u

section Algebra
variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [IsDomain H] [Algebra k H]

/-- The existing closed-field theorem applies to the canonical integral closure. -/
theorem scalar_of_integral (x : H) (hx : IsIntegral k x) :
    ∃ c : k, algebraMap k H c = x := by
  letI : Algebra.IsIntegral k (integralClosure k H) :=
    le_integralClosure_iff_isIntegral.mp le_rfl
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := integralClosure k H)).2 (⟨x, hx⟩ : integralClosure k H)
  exact ⟨c, congrArg Subtype.val hc⟩

/-- A positive scalar power is enough; no characteristic premise. -/
theorem scalar_of_power (x : H) (n : ℕ) (hn : 0 < n)
    (hpow : ∃ c : k, algebraMap k H c = x ^ n) :
    ∃ c : k, algebraMap k H c = x := by
  obtain ⟨c, hc⟩ := hpow
  apply scalar_of_integral x
  exact (show IsIntegral k (x ^ n) from hc ▸ isIntegral_algebraMap).of_pow hn

/-- Lift the same monic polynomial, then use its root equation. -/
theorem scalar_of_monic_root (p : H[X]) (hp : p.Monic)
    (hcoeff : ∀ j, ∃ c : k, algebraMap k H c = p.coeff j)
    (x : H) (hx : p.eval x = 0) : ∃ c : k, algebraMap k H c = x := by
  have hl : p ∈ Polynomial.lifts (algebraMap k H) :=
    (Polynomial.lifts_iff_coeff_lifts p).mpr hcoeff
  obtain ⟨q, hq, _hdeg, hmonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  apply scalar_of_integral x
  refine ⟨q, hmonic, ?_⟩
  rw [← Polynomial.eval_map, hq]
  exact hx

end Algebra

/-- The reduced irreducible spectrum supplies a domain, internally. -/
theorem domain_of_reduced_irreducible {H : Type u} [CommRing H] [IsReduced H]
    [IrreducibleSpace (PrimeSpectrum H)] : IsDomain H := by
  letI : IrreducibleSpace (AlgebraicGeometry.Spec (.of H)) := by
    change IrreducibleSpace (PrimeSpectrum H)
    infer_instance
  exact (AlgebraicGeometry.affine_isIntegral_iff (.of H)).mp
    (AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced _)

/-- Scalar conjugation functions imply centrality, by evaluation at g and 1. -/
theorem commute_of_scalar_conjugation {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (z : WithConv (H →ₐ[k] k))
    (hscalar : ∀ a : H, ∃ c : k, algebraMap k H c = FiniteOrbitCoefficients.conjugationFunction z a)
    (g : WithConv (H →ₐ[k] k)) : Commute z g := by
  have heval (a : H) : (g * z * g⁻¹).ofConv a = z.ofConv a := by
    obtain ⟨c, hc⟩ := hscalar a
    have hg := FiniteOrbitCoefficients.eval_conjugationFunction g z a
    have h1 := FiniteOrbitCoefficients.eval_conjugationFunction 1 z a
    rw [← hc, g.ofConv.commutes] at hg
    rw [← hc, (1 : WithConv (H →ₐ[k] k)).ofConv.commutes] at h1
    simpa only [one_mul, inv_one, mul_one] using hg.symm.trans h1
  have hconj : g * z * g⁻¹ = z := by
    apply WithConv.ofConv_injective
    ext a
    exact heval a
  have hz : g * z = z * g := by
    have hh := congrArg (fun x : WithConv (H →ₐ[k] k) ↦ x * g) hconj
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh
  exact hz.symm

open TauCeti TauCeti.Comodule FiniteOrbitCoefficients

section Orbit
variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) [_root_.IsReduced G]
  [IrreducibleSpace (PrimeSpectrum G)]
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

/-- The coefficient itself is scalar. No uniform bound across coefficients is needed. -/
theorem orbitCoefficient_eq_scalar (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := G) m hm)))
    (z : WithConv (G →ₐ[k] k))
    (hfin : (conjugationOrbit (CommHopfAlgCat.quotientPointsSubgroup G.obj
      ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k k)) z).Finite)
    (a : G) (j : ℕ) :
    ∃ c : k, algebraMap k G c =
      (orbitPolynomial (CommHopfAlgCat.quotientPointsSubgroup G.obj
        ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k k)) z hfin a).coeff j := by
  letI := domain_of_reduced_irreducible (H := G)
  obtain ⟨N, hN⟩ := ClosedOrbitConstancy.orbitCoefficient_exists_eventually_scalar
    G m hm hclosed z hfin a j
  exact scalar_of_power (k := k) _ (2 ^ N) (pow_pos (by decide) N) (hN N le_rfl)

/-- Every conjugation function indexed by the finite orbit is scalar. -/
theorem conjugationFunction_eq_scalar (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := G) m hm)))
    (z : WithConv (G →ₐ[k] k))
    (hfin : (conjugationOrbit (CommHopfAlgCat.quotientPointsSubgroup G.obj
      ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k k)) z).Finite)
    (a : G) (w : conjugationOrbit (CommHopfAlgCat.quotientPointsSubgroup G.obj
      ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k k)) z) :
    ∃ c : k, algebraMap k G c = conjugationFunction w.val a := by
  letI := domain_of_reduced_irreducible (H := G)
  exact scalar_of_monic_root (k := k) _ (orbitPolynomial_monic _ z hfin a)
    (fun j ↦ orbitCoefficient_eq_scalar G m hm hclosed z hfin a j)
    (conjugationFunction w.val a) (orbitPolynomial_eval_eq_zero _ z hfin a w)

/-- A point with finite orbit under the whole line stabilizer is central in G(k).
The finite-orbit premise is the intended O3 output, not a replacement for its application. -/
theorem point_central_of_finite_stabilizer_orbit (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := G) m hm)))
    (z : WithConv (G →ₐ[k] k))
    (hfin : (conjugationOrbit (CommHopfAlgCat.quotientPointsSubgroup G.obj
      ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k k)) z).Finite)
    (g : WithConv (G →ₐ[k] k)) : Commute z g := by
  have hz : z ∈ conjugationOrbit (CommHopfAlgCat.quotientPointsSubgroup G.obj
      ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k k)) z := by
    refine ⟨1, ?_⟩
    simp
  exact commute_of_scalar_conjugation z
    (fun a ↦ conjugationFunction_eq_scalar G m hm hclosed z hfin a ⟨z, hz⟩) g

end Orbit
end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.FiniteOrbitCentrality
