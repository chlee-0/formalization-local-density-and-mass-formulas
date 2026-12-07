import LocalDensityMass.LocalDensity.Basic.LinearHaarLatticeIndex
import LocalDensityMass.LocalDensity.Odd.GramTransverseProductIndex
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! The normalized local Haar pushforward on the odd Gram-tube chart. -/

noncomputable section

open Filter Metric Set Topology MeasureTheory
open scoped Matrix.Norms.Elementwise BigOperators ENNReal

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => Lower n → K
local notation "V" => Upper n → K

private theorem isOpen_source_lattice (A : Subring K) (hA : IsOpen (A : Set K)) :
    IsOpen (gramTubeSourceLattice n A : Set (L × V)) := by
  have hset : (gramTubeSourceLattice n A : Set (L × V)) =
      (⋂ p : Lower n, (fun x : L × V => x.1 p) ⁻¹' (A : Set K)) ∩
        (⋂ p : Upper n, (fun x : L × V => x.2 p) ⁻¹' (A : Set K)) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨v, _, rfl⟩
      exact ⟨fun p => (v.1 p).property, fun p => (v.2 p).property⟩
    · rintro ⟨hl, hu⟩
      exact ⟨(fun p => ⟨x.1 p, hl p⟩, fun p => ⟨x.2 p, hu p⟩), trivial, rfl⟩
  rw [hset]
  exact (isOpen_iInter_of_finite fun p => hA.preimage ((continuous_apply p).comp continuous_fst)).inter
    (isOpen_iInter_of_finite fun p => hA.preimage ((continuous_apply p).comp continuous_snd))

private theorem isOpen_target_lattice (A : Subring K) (hA : IsOpen (A : Set K)) :
    IsOpen (gramTubeTargetLattice n A : Set M) := by
  have hset : (gramTubeTargetLattice n A : Set M) =
      ⋂ i : Fin n, ⋂ j : Fin n, (fun X : M => X i j) ⁻¹' (A : Set K) := by
    ext X
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨Y, _, rfl⟩
      exact fun i j => (Y i j).property
    · intro hX
      exact ⟨(fun i j => ⟨X i j, hX i j⟩ : Matrix (Fin n) (Fin n) A), trivial, rfl⟩
  rw [hset]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    hA.preimage ((continuous_apply j).comp (continuous_apply i))

variable [CompleteSpace K] [ProperSpace K]
variable [MeasurableSpace ((Lower n → K) × (Upper n → K))]
  [BorelSpace ((Lower n → K) × (Upper n → K))]

/-- For Haar measures giving mass one to the coordinate lattice and
the ambient integral matrix lattice, the product chart has local
pushforward factor equal to the computed index of its derivative image. -/
theorem integralGramTube_productAtIsometry_normalizedHaar
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (μ : Measure (L × V)) (ν : Measure M) [μ.IsAddHaarMeasure] [hνHaar : ν.IsAddHaarMeasure]
    (hμ : μ (gramTubeSourceLattice n A : Set (L × V)) = 1)
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (I : Ideal A) [IsAdicComplete I A] (π : A) (hπirred : Irreducible π) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (hsorted : Monotone s) (u : Fin n → Aˣ)
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j) (z : Upper n → A)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * g =
      Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) :
    let incl : (Upper n → A) → V := fun x q => (x q : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    let a : L × V := (0, incl (E z))
    ∃ (φ : L → M) (ψ : V → V) (D : (L × V) ≃L[K] M) (ρ : ℝ),
      let f := fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
      φ 0 = g ∧ ψ (incl (E z)) = incl z ∧
      (∀ᶠ x in 𝓝 (0 : L), (φ x).transpose * G * φ x = G ∧ ∀ a b, φ x a b ∈ A) ∧
      (∀ᶠ y in 𝓝 (incl (E z)), ∀ t : Upper n → A, incl t = y → ψ y = incl (E.symm t)) ∧
      HasStrictFDerivAt f D.toContinuousLinearMap a ∧ 0 < ρ ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
        Measure.map f (μ.restrict (closedBall a r)) =
          ((LocalDensityMass.Hanke.DVR.q A ^ (∑ p : Upper n, (j - s p.val.1)) : ℕ) : ℝ≥0∞) •
            ν.restrict (D '' closedBall (D.symm (f a)) r) := by
  dsimp only
  obtain ⟨φ, ψ, D, hdet, hφ, hψ, hgroup, hinverse, hderiv, hle, hindex, hfinite⟩ :=
    integralGramTube_productAtIsometry_with_index A hA hball I π hπirred hπ hna hπnorm
      hTwo hTwoNorm s hsorted u hu j hs z g hgA hg
  let e := gramTubeDerivativeContinuousEquiv D hdet
  let a : L × V := (0, fun p => ((integralCoordinatesEquiv I π s u j hπ hTwo hs z p : A) : K))
  let f : L × V → M := fun p => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
  let P := gramTubeSourceLattice n A
  let Q := gramTubeTargetLattice n A
  let U := P.map e.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom
  have hFI : (U.addSubgroupOf Q).FiniteIndex :=
    AddSubgroup.isFiniteRelIndex_iff_finiteIndex.mp hfinite
  have hLC : LocallyCompactSpace M := by
    change LocallyCompactSpace (Fin n → Fin n → K)
    infer_instance
  have hSC : SecondCountableTopology M := by
    change SecondCountableTopology (Fin n → Fin n → K)
    infer_instance
  have hstrict : HasStrictFDerivAt f e.toContinuousLinearMap a := by
    rw [gramTubeDerivativeContinuousEquiv_toContinuousLinearMap]
    exact hderiv
  letI : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hna
  letI : IsUltrametricDist (L × V) := ⟨by
    intro x y z
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    apply max_le
    · exact (dist_triangle_max x.1 y.1 z.1).trans (max_le_max (le_max_left _ _) (le_max_left _ _))
    · exact (dist_triangle_max x.2 y.2 z.2).trans (max_le_max (le_max_right _ _) (le_max_right _ _))⟩
  obtain ⟨ρ, hρ, hmap⟩ :=
    @map_restrict_addHaar_strictDerivative_latticeIndex K (L × V) M inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance mM bM hLC hSC
      μ ν inferInstance hνHaar f e a hstrict P Q (isOpen_source_lattice A hA)
      (isOpen_target_lattice A hA) hle hFI hμ hν
  refine ⟨φ, ψ, e, ρ, hφ, hψ, hgroup, hinverse, hstrict, hρ, fun r hr hrρ => ?_⟩
  have heq := hmap r hr hrρ
  change Measure.map f (μ.restrict (closedBall a r)) =
    (U.relIndex Q : ℝ≥0∞) • ν.restrict (e '' closedBall (e.symm (f a)) r) at heq
  change U.relIndex Q = _ at hindex
  rw [hindex] at heq
  exact heq

end LocalDensity.Odd.GramTransverseCoordinates
