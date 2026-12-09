import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelMuLift
import LocalDensityMass.Geometry.Kernel.Unipotence.KernelGeometricUnipotence
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelMuMorphism
import LocalDensityMass.Geometry.Kernel.Unipotence.ReducedKernelCyclicHom

/-! Proposition 5b. Lift the whole prescribed homomorphism by Conrad B.3.5
before evaluating at the primitive root, then use the opposite-weight
contradiction and the characteristic-two unipotence criterion. -/

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial Module
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct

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

local instance conradOddPrimeSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group

local instance conradOddPrimeReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm

theorem reducedKernel_no_oddPrimeOrder_of_cobarComparison
    (comparison_of_upstream : ReducedKernelKernelCobarComparisons.{u})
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
  haveI sourceSmooth : Algebra.Smooth A R := L.geometricDilatationStage_smooth_of_initial_le D m hm
  haveI baseNoetherian : IsNoetherianRing O := inferInstance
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
  obtain ⟨f, hf, _, hred⟩ :=
    of_inputs_reduced_kernelconrad_b35_split R l a ha hu ρ haE huE comparison_of_upstream hρ f₀ hf₀
  -- This is evaluation of the *lifted homomorphism*, at the point t ↦ ζ.
  let c := Multiplicative.ofAdd (1 : ZMod l)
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

/-- Exclude all odd prime divisors of the order of a geometric point. -/
theorem reducedKernel_order_two_pow_of_cobarComparison
    (comparison_of_upstream : ReducedKernelKernelCobarComparisons.{u})
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) :
    ∃ r : ℕ, orderOf x = 2^r := by
  have hn : orderOf x ≠ 0 :=
    (L.residualReducedKernelFieldPoint_isOfFinOrder D m hm K x).orderOf_pos.ne'
  refine ⟨(orderOf x).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
  intro l hl hd
  by_contra hne
  have hpow : orderOf (x ^ (orderOf x / l)) = l := orderOf_pow_orderOf_div hn hd
  exact reducedKernel_no_oddPrimeOrder_of_cobarComparison L D m hm comparison_of_upstream K (x ^ (orderOf x / l)) l hl hne hpow

local instance conradUnipotenceReducedAffine :
    IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance conradUnipotenceReducedFinite :
    LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- A geometric point of the U acts unipotently in every representation by the characteristic-two power identity at its 2-power order. -/
theorem reducedKernel_operator_sub_one_nilpotent_of_cobarComparison
    (comparison_of_upstream : ReducedKernelKernelCobarComparisons.{u})
    {V : Type u} [AddCommGroup V] [Module κ V] {N : ℕ}
    (b : Basis (Fin N) κ V)
    (r : SchemeLinear.Representation (L.residualReducedKernelObject D m hm) b)
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.residualReducedKernelObject D m hm) :
    IsNilpotent
      (SchemeLinear.operators (L.residualReducedKernelObject D m hm) b r
        (AlgebraicClosure κ) p - 1) := by
  let ρ := SchemeLinear.operators (L.residualReducedKernelObject D m hm) b r
    (AlgebraicClosure κ)
  obtain ⟨s, hs⟩ := reducedKernel_order_two_pow_of_cobarComparison L D m hm comparison_of_upstream (AlgebraicClosure κ) p
  have hp : p ^ (2^s) = 1 := by rw [← hs, pow_orderOf_eq_one]
  exact CharacteristicTwoUnipotence.sub_one_nilpotent (k := AlgebraicClosure κ) (ρ p) s
    (by rw [← map_pow, hp, map_one])

/-- Unipotence of U, using smoothness of the residual product map and
the geometric-point criterion with the characteristic-two operator calculation. -/
theorem reducedKernel_smooth_unipotent_of_cobarComparison
    (comparison_of_upstream : ReducedKernelKernelCobarComparisons.{u}) :
    Smooth (L.residualReducedKernelObject D m hm).hom ∧
      SchemeLinear.IsUnipotent (L.residualReducedKernelObject D m hm) := by
  have hsmooth : Smooth (L.residualReducedKernelObject D m hm).hom := by
    letI : GrpObj (L.componentResidueObject D m) :=
      L.componentResidueGroupObject D m
    letI : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
    let f := L.residualProductMap D m hm
    letI : IsMonHom f := L.residualProductMap_isMonHom D m hm
    letI : Smooth (GroupSchemeKernel.baseProjection f).left :=
      MorphismProperty.of_isPullback (P := @Smooth) (GroupSchemeKernel.scheme_isPullback f)
        (L.residual_product_map_smooth_surjective D m hm).1
    letI : Smooth (𝟙_ (Over (NaiveOrthogonal.Base (A := κ)))).hom := by
      change Smooth (𝟙 (NaiveOrthogonal.Base (A := κ)))
      infer_instance
    haveI : Smooth (L.residualKernelObject D m hm).hom := by
      change Smooth (GroupSchemeKernel.object f).hom
      rw [← (GroupSchemeKernel.baseProjection f).w]
      infer_instance
    let e := L.residualKernelReductionIsoOfSmoothness D m hm (AlgebraicClosure κ)
      (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
    letI : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
    rw [← e.inv.w]
    infer_instance
  refine ⟨hsmooth, isUnipotent_of_geometricPoint_nilpotent
    (L.residualReducedKernelObject D m hm) hsmooth ?_⟩
  intro V _ _ _ _ N b r p
  exact reducedKernel_operator_sub_one_nilpotent_of_cobarComparison L D m hm
    comparison_of_upstream b r p

end LocalDensityMass.Manuscript.Section05
