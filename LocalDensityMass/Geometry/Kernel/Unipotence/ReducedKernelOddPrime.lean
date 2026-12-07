import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelLift
import LocalDensityMass.Foundations.FiniteGroups.CyclicPrimeExclusion

/-! Apply Conrad's Corollary B.3.5 in the split case, then evaluate at ζ as in
the proof of unipotence of the reduced kernel. The opposite-weight pair in the residual quotient gives the contradiction. -/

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

local instance reducedKernelOddPrimeSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group

local instance reducedKernelOddPrimeReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm

theorem reduced_kernelno_oddPrimeOrder
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) : orderOf x ≠ l := by
  intro hx
  letI : NeZero l := ⟨hl.ne_zero⟩
  let R := (L.geometricDilatationStage D m).carrier
  obtain ⟨E, hE, hFinite, hAlgebra, hfield⟩ :=
    L.residualReducedKernelPoint_integral_root_field D m hm K x l hl hne
  letI := hE
  letI := hFinite
  letI := hAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  obtain ⟨j, hj, q, z, hz, hqx, hqord, _, _, _, p, hp, hf, he, hr, hd, hdvr,
    hcomplete, ρ, hρ, hker, hmax, hram, hunit, hroot⟩ := hfield
  letI := hf
  letI := he
  letI := hr
  letI := hd
  let O := AdjoinRoot p
  letI : IsDiscreteValuationRing O := hdvr
  letI : IsAdicComplete (maximalIdeal O) O := hcomplete
  letI : IsAdicComplete (RingHom.ker ρ.toRingHom) O := hker ▸ inferInstance
  letI : Algebra.Smooth A R := L.geometricDilatationStage_smooth_of_initial_le D m hm
  have ht : (2 : O) ∈ RingHom.ker ρ.toRingHom := by
    rw [hker]
    exact BasedLattice.localEtale_two_mem_maximalIdeal D O
  obtain ⟨a, ⟨ha, haz, haord, _, hu⟩, _⟩ := hroot
  let q₀ := L.reducedKernelIntegralModelPoint D m hm E q
  have hq₀ : orderOf q₀ = l :=
    (L.reducedKernelIntegralModelPoint_order D m hm E q).trans (hqord.trans hx)
  let haE : (ρ a)^l = 1 := by rw [← map_pow, ha, map_one]
  let huE : ∀ i j : Fin l, i ≠ j → IsUnit ((ρ a) ^ (i : ℕ) - (ρ a) ^ (j : ℕ)) :=
    fun i j hij => by simpa only [map_sub, map_pow] using (hu i j hij).map ρ
  -- Prescribe the residue homomorphism by the image q₀ of the primitive root.
  let f₀ := reducedKernelmuMorphism R E l (CyclicPoint.hom l q₀ hq₀) (ρ a) haE huE
  have hf₀ := reduced_kernelmu_morphism_isMonHom R E l (CyclicPoint.hom l q₀ hq₀) (ρ a) haE huE
  obtain ⟨f, hf, hscalar, hred⟩ :=
    reduced_kernelconrad_b35_split R l a ha hu ρ haE huE hl hne hρ ht f₀ hf₀
  -- This is evaluation of the *lifted homomorphism*, at the point t ↦ ζ.
  let c := Multiplicative.ofAdd (1 : ZMod l)
  have hRootEvaluation := IntegralMuScheme.labelledPoint_generator_root O l a ha hu
  let g := reducedKernelmuEval l a ha hu R f c
  have hredg : pointsMap R ρ g = q₀ := by
    have h := hred c
    rw [reduced_kernelmu_morphism_evaluation, CyclicPoint.hom_generator] at h
    exact h
  let ψ := reducedKernelmuEvalHom l a ha hu R f hf
  have hgpow : g^l = 1 := by
    change (ψ c)^l = 1
    rw [← map_pow, reduced_kernelcyclic_generator_pow_order, map_one]
  have hgn : g ≠ 1 := by
    intro hg
    rw [hg, map_one] at hredg
    rw [← hredg, orderOf_one] at hq₀
    exact hl.ne_one hq₀.symm
  letI : Fact l.Prime := ⟨hl⟩
  have hg : orderOf g = l := orderOf_eq_prime hgpow hgn
  -- eq2c is the faithful tensor-isometry equivalence on this smooth A-algebra.
  have hIsometry : orderOf (L.smoothTensorPoints D m O g) = l :=
    ((L.smoothTensorPoints D m O).orderOf_eq g).trans hg
  exact L.reducedKernelLift_oddPrime_false D m hm O q ρ g hredg l hl hne hg a ha hu

/-- Exclude odd prime divisors of the finite order. -/
theorem reduced_kernelorder_two_pow
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) :
    ∃ r : ℕ, orderOf x = 2^r := by
  have hn : orderOf x ≠ 0 :=
    (L.residualReducedKernelFieldPoint_isOfFinOrder D m hm K x).orderOf_pos.ne'
  refine ⟨(orderOf x).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
  intro l hl hd
  by_contra hne
  have hpow : orderOf (x ^ (orderOf x / l)) = l := orderOf_pow_orderOf_div hn hd
  exact reduced_kernelno_oddPrimeOrder L D m hm K (x ^ (orderOf x / l)) l hl hne hpow

end LocalDensityMass.Manuscript.Section05
