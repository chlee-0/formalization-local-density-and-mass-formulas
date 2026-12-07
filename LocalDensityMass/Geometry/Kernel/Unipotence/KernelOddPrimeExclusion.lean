import LocalDensityMass.Geometry.Kernel.SchemeKernel.SplitMuPrimeLift
import LocalDensityMass.Foundations.FiniteGroups.CyclicPrimeExclusion

/-!
# Odd-prime torsion exclusion in the reduced kernel

Evaluate the lifted homomorphism and use the opposite-weight pair in the
residual quotient. Taking powers of the geometric point then excludes odd
prime divisors of its order.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial
open scoped CategoryTheory.MonObj MonoidalCategory

namespace LocalDensityMass.Manuscript.Section05

universe u
attribute [local instance] Over.cartesianMonoidalCategory
open AffineEtaleReduction

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local instance kernelOddPrimeSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group

local instance kernelOddPrimeReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm

/-- Evaluation at the lifted primitive root gives the integral isometry used
in the opposite-weight contradiction. -/
theorem residualReducedKernelPoint_no_oddPrimeOrder
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) : orderOf x ≠ l := by
  intro hx
  letI : NeZero l := ⟨hl.ne_zero⟩
  let R := (L.geometricDilatationStage D m).carrier
  obtain ⟨E, hE, hFinite, hAlgebra, hlift⟩ :=
    residualReducedKernelPoint_splitMuPrimeLift L D m hm K x l hl hne hx
  letI := hE
  letI := hFinite
  letI := hAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  obtain ⟨_, _, q, _, _, _, _, p, _, hModule, hEtale, hLocal, hDomain, hlift⟩ := hlift
  letI := hModule
  letI := hEtale
  letI := hLocal
  letI := hDomain
  let O := AdjoinRoot p
  obtain ⟨hDVR, _, ρ, _, _, _, _, _, a, ha, _, _, hu, _, _, _, _, f, heval⟩ := hlift
  letI : IsDiscreteValuationRing O := hDVR
  let aPoint := IntegralMuScheme.labelledPoint O l a ha hu
    (Multiplicative.ofAdd (1 : ZMod l))
  let g := (IntegralCyclicScheme.points (A := A) R O O) (aPoint ≫ f)
  obtain ⟨_, _, _, hg, hred, _⟩ := heval
  exact L.reducedKernelLift_oddPrime_false D m hm O q ρ g hred l hl hne hg a ha hu

/-- Taking a power of the geometric point excludes each odd prime
divisor of its finite order. -/
theorem residualReducedKernelPoint_order_two_pow
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) :
    ∃ r : ℕ, orderOf x = 2^r := by
  have hn : orderOf x ≠ 0 :=
    (L.residualReducedKernelFieldPoint_isOfFinOrder D m hm K x).orderOf_pos.ne'
  refine ⟨(orderOf x).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
  intro l hl hd
  by_contra hne
  have hpow : orderOf (x ^ (orderOf x / l)) = l := orderOf_pow_orderOf_div hn hd
  exact residualReducedKernelPoint_no_oddPrimeOrder L D m hm K
    (x ^ (orderOf x / l)) l hl hne hpow

end LocalDensityMass.Manuscript.Section05
