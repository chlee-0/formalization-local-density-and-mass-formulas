import LocalDensityMass.LocalDensity.Odd.GramTransverseJordanDVRHaar
import LocalDensityMass.LocalDensity.Odd.GramTransverseUniformGroupChart

/-! The checked chart chain with one group chart for all transverse points.

Each theorem repeats the proof of the corresponding per-point theorem
(`integralGramTube_productAtIsometry_with_lattice`, `_with_index`,
`_normalizedHaar`, `_gramErrorHaar`, `_gramErrorDVRHaar` and
`sortedGramTube_productAtIsometry_gramErrorDVRHaar_Nodd`). The only change is the
order of the quantifiers: the group factor `φ`, with `φ 0 = g` and its integral
isometry property near `0`, is chosen before the integral transverse point `z`.
The transverse inverse `ψ`, the derivative `D` and the radius `ρ` still depend on
`z`. The transverse-inverse clause is kept at every level. -/

noncomputable section

open Filter Metric Set Topology MeasureTheory
open scoped Matrix.Norms.Elementwise BigOperators ENNReal

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => Lower n → K
local notation "V" => Upper n → K

private theorem uniform_isOpen_source_lattice (A : Subring K) (hA : IsOpen (A : Set K)) :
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

private theorem uniform_isOpen_target_lattice (A : Subring K) (hA : IsOpen (A : Set K)) :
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

section Lattice

variable [CompleteSpace K]

/-- `integralGramTube_productAtIsometry_with_lattice` with the translated group
chart `x ↦ g * φ x` chosen before the transverse point. -/
theorem integralGramTube_productAtIsometry_with_lattice_uniform
    (A : Subring K) (hA : IsOpen (A : Set K)) (I : Ideal A) [IsAdicComplete I A]
    (π : A) (hπK : (π : K) ≠ 0) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (u : Fin n → Aˣ) (hu : ∀ a, ‖((u a : A) : K)‖ = 1)
    (j : ℕ) (hs : ∀ a, s a < j)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * g =
      Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) :
    let incl : (Upper n → A) → V := fun x q => (x q : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    ∃ φ : L → M, (φ 0 = g ∧
      φ = fun x => g * gramIdentityChart (fun a => (π : K) ^ s a * ((u a : A) : K)) x) ∧
      (∀ᶠ x in nhds (0 : L), (φ x).transpose * G * φ x = G ∧ ∀ a b, φ x a b ∈ A) ∧
      ∀ z : Upper n → A, (∀ p, ‖(z p : K)‖ ≤ 1) →
        ∃ (ψ : V → V) (D : L × V →L[K] M),
          ψ (incl (E z)) = incl z ∧
          (∀ᶠ y in nhds (incl (E z)), ∀ t : Upper n → A, incl t = y → ψ y = incl (E.symm t)) ∧
          HasStrictFDerivAt (fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2)))
            D (0, incl (E z)) ∧
          ‖(gramTubeMatrixOfDerivative D).det‖ =
            ‖(π : K)‖ ^ (∑ p : Upper n, (j - s p.val.1)) ∧
          (Monotone s → (∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1) →
            ∀ v : L × V, (∀ q, v.1 q ∈ A) → (∀ q, v.2 q ∈ A) →
            ∀ a b, D v a b ∈ A) := by
  dsimp only
  obtain ⟨φ, Dφ, ⟨hφ0, hφχ⟩, _, hnear, hrest⟩ :=
    integralGramTube_productAtIdentity_uniformGroupChart
      A hA I π hπK hπ hna hπnorm hTwo hTwoNorm s u hu j hs
  let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
  have hG : G.det ≠ 0 := by
    dsimp only [G]
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    exact mul_ne_zero (pow_ne_zero _ hπK) (Units.map A.subtype.toMonoidHom (u a)).ne_zero
  refine ⟨fun x => g * φ x, ⟨?_, by rw [hφχ]⟩, ?_, fun z hz => ?_⟩
  · change g * φ 0 = g
    rw [hφ0, mul_one]
  · filter_upwards [hnear] with x hx
    refine ⟨?_, fun a b => ?_⟩
    · calc
        (g * φ x).transpose * G * (g * φ x) =
          (φ x).transpose * (g.transpose * G * g) * φ x := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = G := by rw [hg, hx.1]
    · change (g * φ x) a b ∈ A
      rw [Matrix.mul_apply]
      exact A.sum_mem fun k _ => A.mul_mem (hgA a k) (hx.2 k b)
  · obtain ⟨ψ, T, hψ, hinverse, hderiv, hnorm, hlattice⟩ := hrest z hz
    let U : M := 1 + scaledUpper (π : K) s j (fun q => (z q : K))
    let c : Fin n → K := fun a => (π : K) ^ (j - s a)
    let D' : L × V →L[K] M :=
      (gramTubeLeftMul g).comp (gramTubeProductDerivative (1 : M) U Dφ ((upperEmbedding c).comp T))
    refine ⟨ψ, D', hψ, hinverse, ?_, ?_, ?_⟩
    · simpa only [D', mul_assoc] using hasStrictFDerivAt_gramTubeLeftTranslate g _ _ _ hderiv
    · dsimp only [D']
      rw [gramTubeMatrixOfDerivative_left_norm_det G g hG hg,
        gramTubeMatrixOfDerivative_productAtIdentity]
      exact hnorm
    · intro hsorted hball v hvL hvV a b
      change (g * gramTubeProductDerivative 1 U Dφ ((upperEmbedding c).comp T) v) a b ∈ A
      rw [Matrix.mul_apply]
      exact A.sum_mem fun k _ => A.mul_mem (hgA a k) (hlattice hsorted hball v hvL hvV k b)

/-- `integralGramTube_productAtIsometry_with_index` with the group chart chosen
before the transverse point. -/
theorem integralGramTube_productAtIsometry_with_index_uniform
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (I : Ideal A) [IsAdicComplete I A] (π : A) (hπirred : Irreducible π) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (hsorted : Monotone s) (u : Fin n → Aˣ)
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * g =
      Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) :
    let incl : (Upper n → A) → V := fun x q => (x q : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    ∃ φ : L → M, (φ 0 = g ∧
      φ = fun x => g * gramIdentityChart (fun a => (π : K) ^ s a * ((u a : A) : K)) x) ∧
      (∀ᶠ x in nhds (0 : L), (φ x).transpose * G * φ x = G ∧ ∀ a b, φ x a b ∈ A) ∧
      ∀ z : Upper n → A,
        ∃ (ψ : V → V) (D : L × V →L[K] M)
          (hdet : (gramTubeMatrixOfDerivative D).det ≠ 0),
          ψ (incl (E z)) = incl z ∧
          (∀ᶠ y in nhds (incl (E z)), ∀ t : Upper n → A, incl t = y → ψ y = incl (E.symm t)) ∧
          HasStrictFDerivAt (fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2)))
            D (0, incl (E z)) ∧
          let e := gramTubeDerivativeContinuousEquiv D hdet
          let Q := gramTubeTargetLattice n A
          let U := (gramTubeSourceLattice n A).map e.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom
          U ≤ Q ∧ U.relIndex Q = LocalDensityMass.Hanke.DVR.q A ^ (∑ p : Upper n, (j - s p.val.1)) ∧
            U.IsFiniteRelIndex Q := by
  dsimp only
  have hπK : (π : K) ≠ 0 := fun hz => hπirred.ne_zero (Subtype.ext hz)
  obtain ⟨φ, hφ, hgroup, hrest⟩ :=
    integralGramTube_productAtIsometry_with_lattice_uniform
      A hA I π hπK hπ hna hπnorm hTwo hTwoNorm s u hu j hs g hgA hg
  refine ⟨φ, hφ, hgroup, fun z => ?_⟩
  obtain ⟨ψ, D, hψ, hinverse, hderiv, hnorm, hD⟩ :=
    hrest z (fun p => (hball (z p : K)).mp (z p).property)
  have hdet : (gramTubeMatrixOfDerivative D).det ≠ 0 :=
    norm_ne_zero_iff.mp (hnorm.symm ▸ pow_ne_zero _ (norm_ne_zero_iff.mpr hπK))
  obtain ⟨hle, hindex⟩ := gramTubeIntegralDerivative_image_index
    A hball π hπirred hπnorm D (hD hsorted hball) hdet _ hnorm
  refine ⟨ψ, D, hdet, hψ, hinverse, hderiv, hle, hindex, ?_⟩
  apply AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
  rw [hindex]
  exact pow_ne_zero _ (Nat.card_pos (α := IsLocalRing.ResidueField A)).ne'

end Lattice

section Haar

variable [CompleteSpace K] [ProperSpace K]
variable [MeasurableSpace ((Lower n → K) × (Upper n → K))]
  [BorelSpace ((Lower n → K) × (Upper n → K))]

/-- `integralGramTube_productAtIsometry_normalizedHaar` with the group chart chosen
before the transverse point. -/
theorem integralGramTube_productAtIsometry_normalizedHaar_uniform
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
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * g =
      Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) :
    let incl : (Upper n → A) → V := fun x q => (x q : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    ∃ φ : L → M, (φ 0 = g ∧
      φ = fun x => g * gramIdentityChart (fun a => (π : K) ^ s a * ((u a : A) : K)) x) ∧
      (∀ᶠ x in 𝓝 (0 : L), (φ x).transpose * G * φ x = G ∧ ∀ a b, φ x a b ∈ A) ∧
      ∀ z : Upper n → A,
        let a : L × V := (0, incl (E z))
        ∃ (ψ : V → V) (D : (L × V) ≃L[K] M) (ρ : ℝ),
          let f := fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
          ψ (incl (E z)) = incl z ∧
          (∀ᶠ y in 𝓝 (incl (E z)), ∀ t : Upper n → A, incl t = y → ψ y = incl (E.symm t)) ∧
          HasStrictFDerivAt f D.toContinuousLinearMap a ∧ 0 < ρ ∧
          ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
            Measure.map f (μ.restrict (closedBall a r)) =
              ((LocalDensityMass.Hanke.DVR.q A ^ (∑ p : Upper n, (j - s p.val.1)) : ℕ) : ℝ≥0∞) •
                ν.restrict (D '' closedBall (D.symm (f a)) r) := by
  dsimp only
  obtain ⟨φ, hφ, hgroup, hrest⟩ :=
    integralGramTube_productAtIsometry_with_index_uniform A hA hball I π hπirred hπ hna hπnorm
      hTwo hTwoNorm s hsorted u hu j hs g hgA hg
  refine ⟨φ, hφ, hgroup, fun z => ?_⟩
  obtain ⟨ψ, D, hdet, hψ, hinverse, hderiv, hle, hindex, hfinite⟩ := hrest z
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
      μ ν inferInstance hνHaar f e a hstrict P Q (uniform_isOpen_source_lattice A hA)
      (uniform_isOpen_target_lattice A hA) hle hFI hμ hν
  refine ⟨ψ, e, ρ, hψ, hinverse, hstrict, hρ, fun r hr hrρ => ?_⟩
  have heq := hmap r hr hrρ
  change Measure.map f (μ.restrict (closedBall a r)) =
    (U.relIndex Q : ℝ≥0∞) • ν.restrict (e '' closedBall (e.symm (f a)) r) at heq
  change U.relIndex Q = _ at hindex
  rw [hindex] at heq
  exact heq

set_option maxHeartbeats 700000 in
/-- `integralGramTube_productAtIsometry_gramErrorHaar` with the group chart chosen
before the transverse point; the group and transverse-inverse clauses are kept. -/
theorem integralGramTube_productAtIsometry_gramErrorHaar_uniform
    [mV : MeasurableSpace V] [bV : @BorelSpace V _ mV]
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (μ : Measure (L × V)) (ν : Measure M) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hμ : μ (gramTubeSourceLattice n A : Set (L × V)) = 1)
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (I : Ideal A) [IsAdicComplete I A] (π : A) (hπirred : Irreducible π) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (hsorted : Monotone s) (u : Fin n → Aˣ)
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * g =
      Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) :
    let incl : (Upper n → A) → V := fun x q => (x q : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    let gramError : M → V := fun X t => (X.transpose * G * X - G) t.val.1 t.val.2
    let errorCoords : L × V → V := fun p t => (π : K) ^ j * p.2 t
    let c : ℝ≥0∞ := (LocalDensityMass.Hanke.DVR.q A ^ (∑ t : Upper n, (j - s t.val.1)) : ℕ)
    ∃ φ : L → M, (φ 0 = g ∧
      φ = fun x => g * gramIdentityChart (fun a => (π : K) ^ s a * ((u a : A) : K)) x) ∧
      (∀ᶠ x in 𝓝 (0 : L), (φ x).transpose * G * φ x = G ∧ ∀ a b, φ x a b ∈ A) ∧
      ∀ z : Upper n → A,
        let a : L × V := (0, incl (E z))
        ∃ (ψ : V → V) (D : (L × V) ≃L[K] M) (ρ : ℝ),
          let f := fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
          ψ (incl (E z)) = incl z ∧
          (∀ᶠ y in 𝓝 (incl (E z)), ∀ t : Upper n → A, incl t = y → ψ y = incl (E.symm t)) ∧
          HasStrictFDerivAt f D.toContinuousLinearMap a ∧
          0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
            (∀ p ∈ closedBall a r, gramError (f p) = errorCoords p) ∧
            Measure.map gramError (ν.restrict (D '' closedBall (D.symm (f a)) r)) =
              c⁻¹ • Measure.map errorCoords (μ.restrict (closedBall a r)) := by
  dsimp only
  obtain ⟨φ, hφ, hgroup, hrest⟩ :=
    integralGramTube_productAtIsometry_normalizedHaar_uniform (mM := mM) (bM := bM)
      A hA hball μ ν hμ hν I π hπirred hπ hna hπnorm hTwo hTwoNorm s hsorted u hu j hs g hgA hg
  refine ⟨φ, hφ, hgroup, fun z => ?_⟩
  let incl : (Upper n → A) → V := fun x t => (x t : K)
  let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
  let G : M := Matrix.diagonal (fun i => (π : K) ^ s i * ((u i : A) : K))
  let a : L × V := (0, incl (E z))
  let gramError : M → V := fun X t => (X.transpose * G * X - G) t.val.1 t.val.2
  let errorCoords : L × V → V := fun p t => (π : K) ^ j * p.2 t
  let c : ℝ≥0∞ := (LocalDensityMass.Hanke.DVR.q A ^ (∑ t : Upper n, (j - s t.val.1)) : ℕ)
  obtain ⟨ψ, D, ρ, hψ, hinverse, hderiv, hρ, hmap⟩ := hrest z
  let f : L × V → M := fun p => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
  have hfirst : Tendsto (Prod.fst : L × V → L) (𝓝 a) (𝓝 (0 : L)) :=
    continuous_fst.continuousAt
  have hsecond : Tendsto (Prod.snd : L × V → V) (𝓝 a) (𝓝 (incl (E z))) :=
    continuous_snd.continuousAt
  let S : Set V := {y | ∀ t, y t ∈ A}
  have hopen : IsOpen S := by
    have hset : S = ⋂ t : Upper n, (fun y : V => y t) ⁻¹' (A : Set K) := by
      ext y
      simp [S]
    rw [hset]
    exact isOpen_iInter_of_finite fun t => hA.preimage (continuous_apply t)
  have hmem : S ∈ 𝓝 (incl (E z)) :=
    hopen.mem_nhds (show ∀ t, incl (E z) t ∈ A from fun t => (E z t).property)
  have herr : ∀ᶠ p in 𝓝 a, gramError (f p) = errorCoords p := by
    filter_upwards [hfirst.eventually hgroup, hsecond.eventually hinverse, hsecond.eventually hmem]
      with p hg' hψ' hy
    let t : Upper n → A := fun q => ⟨p.2 q, hy q⟩
    have ht : incl t = p.2 := rfl
    have hψp : ψ p.2 = incl (E.symm t) := hψ' t ht
    have hpoly : normalizedCoordinates π s u j (E.symm t) = t := E.apply_symm_apply t
    have hlift := normalizedCoordinates_map A.subtype π s u j (E.symm t)
    rw [hpoly] at hlift
    let uK : Fin n → Kˣ := fun i => Units.map A.subtype.toMonoidHom (u i)
    have hcoord : normalizedCoordinates (π : K) s uK j (ψ p.2) = p.2 := by
      rw [hψp]
      exact hlift.trans ht
    funext q
    change ((f p).transpose * G * f p - G) q.val.1 q.val.2 = _
    calc
      _ = (π : K) ^ j * normalizedCoordinates (π : K) s uK j (ψ p.2) q :=
        gramTubeProduct_gramError_entry (π : K) s uK j (fun i => (hs i).le)
          (φ p.1) (ψ p.2) q hg'.1
      _ = _ := congrArg (fun y : V => (π : K) ^ j * y q) hcoord
  have hstrict : HasStrictFDerivAt f D.toContinuousLinearMap a := hderiv
  obtain ⟨C, T, hT, hLip⟩ := hstrict.exists_lipschitzOnWith
  have hneigh : T ∩ {p | gramError (f p) = errorCoords p} ∈ 𝓝 a := inter_mem hT herr
  obtain ⟨δ, hδ, hballδ⟩ := Metric.mem_nhds_iff.mp hneigh
  let ρ' := min ρ (δ / 2)
  refine ⟨ψ, D, ρ', hψ, hinverse, hstrict, lt_min hρ (by positivity), fun r hr hrρ => ?_⟩
  let B := closedBall a r
  let Y := D '' closedBall (D.symm (f a)) r
  have hsmall : B ⊆ T ∩ {p | gramError (f p) = errorCoords p} := by
    intro p hp
    exact hballδ (mem_ball.mpr ((mem_closedBall.mp hp).trans_lt
      (lt_of_le_of_lt (hrρ.trans (min_le_right _ _)) (by linarith))))
  have hpoint : ∀ p ∈ B, gramError (f p) = errorCoords p := fun p hp => (hsmall hp).2
  refine ⟨hpoint, ?_⟩
  have hfOn : ContinuousOn f B :=
    hLip.continuousOn.mono (fun _ hp => (hsmall hp).1)
  have hf : AEMeasurable f (μ.restrict B) :=
    @ContinuousOn.aemeasurable (L × V) M inferInstance inferInstance inferInstance mM
      inferInstance bM f B μ hfOn measurableSet_closedBall
  haveI : @OpensMeasurableSpace M _ mM := @BorelSpace.opensMeasurable M _ mM bM
  have hgram : Continuous (fun X : M => X.transpose * G * X - G) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).sub continuous_const
  have he : @Measurable M V mM mV gramError := by
    apply Continuous.measurable
    exact continuous_pi fun t =>
      (continuous_apply t.val.2).comp ((continuous_apply t.val.1).comp hgram)
  have hcomp : Measure.map (gramError ∘ f) (μ.restrict B) =
      Measure.map errorCoords (μ.restrict B) :=
    Measure.map_congr ((ae_restrict_mem measurableSet_closedBall).mono hpoint)
  have hp : Measure.map f (μ.restrict B) = c • ν.restrict Y :=
    hmap r hr (hrρ.trans (min_le_left _ _))
  rw [← AEMeasurable.map_map_of_aemeasurable he.aemeasurable hf, hp,
    Measure.map_smul _ he.aemeasurable] at hcomp
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr
    (pow_ne_zero _ (Nat.card_pos (α := IsLocalRing.ResidueField A)).ne')
  have htop : c ≠ ∞ := ENNReal.natCast_ne_top _
  have hcancel : c⁻¹ * c = 1 := by
    rw [mul_comm, ENNReal.mul_inv_cancel hc htop]
  change Measure.map gramError (ν.restrict Y) =
    c⁻¹ • Measure.map errorCoords (μ.restrict B)
  rw [← hcomp, smul_smul, hcancel, one_smul]

end Haar

section DVRHaar

variable [CompleteSpace K] [ProperSpace K]

private theorem uniform_sourceLattice_eq_prod (A : Subring K) :
    (gramTubeSourceLattice n A : Set (L × V)) =
      (dvrCoordinateLattice (ι := Lower n) A : Set L) ×ˢ
        (dvrCoordinateLattice (ι := Upper n) A : Set V) := by
  ext x
  simp only [Set.mem_prod, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨l, v⟩, _, rfl⟩
    exact ⟨⟨l, trivial, rfl⟩, ⟨v, trivial, rfl⟩⟩
  · rintro ⟨⟨l, _, hl⟩, ⟨v, _, hv⟩⟩
    exact ⟨(l, v), trivial, Prod.ext hl hv⟩

variable [mL : MeasurableSpace (Lower n → K)] [bL : @BorelSpace (Lower n → K) _ mL]
  [mV : MeasurableSpace (Upper n → K)] [bV : @BorelSpace (Upper n → K) _ mV]

private theorem uniform_map_errorCoords_restrict_prod
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hA : IsOpen (A : Set K)) (π : A) (hπ : Irreducible π) (j : ℕ)
    (μL : Measure L) (μV : Measure V) [μL.IsAddHaarMeasure] [μV.IsAddHaarMeasure]
    (hV : μV (dvrCoordinateLattice (ι := Upper n) A : Set V) = 1)
    (y : V) (r : ℝ) :
    let f : V → V := fun x t => (π : K) ^ j * x t
    Measure.map (f ∘ Prod.snd) ((μL.prod μV).restrict (closedBall (0, y) r)) =
      (μL (closedBall 0 r) *
        ((LocalDensityMass.Hanke.DVR.q A ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞)) •
        μV.restrict (f '' closedBall y r) := by
  dsimp only
  let f : V → V := fun x t => (π : K) ^ j * x t
  have hf : Measurable f :=
    (continuous_pi fun t => continuous_const.mul (continuous_apply t)).measurable
  change Measure.map (f ∘ Prod.snd) ((μL.prod μV).restrict (closedBall (0, y) r)) = _
  rw [← closedBall_prod_same, ← Measure.prod_restrict, ← Measure.map_map hf measurable_snd,
    Measure.map_snd_prod, Measure.restrict_apply_univ, Measure.map_smul _ hf.aemeasurable]
  rw [map_restrict_addHaar_uniformizerPow A hA π hπ j μV hV _ measurableSet_closedBall,
    smul_smul]

set_option maxHeartbeats 800000 in
/-- `integralGramTube_productAtIsometry_gramErrorDVRHaar` with the group chart
chosen before the transverse point; the group and transverse-inverse clauses are
kept. -/
theorem integralGramTube_productAtIsometry_gramErrorDVRHaar_uniform
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (μL : Measure L) (μV : Measure V) (ν : Measure M)
    [μL.IsAddHaarMeasure] [μV.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hL : μL (dvrCoordinateLattice (ι := Lower n) A : Set L) = 1)
    (hV : μV (dvrCoordinateLattice (ι := Upper n) A : Set V) = 1)
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (I : Ideal A) [IsAdicComplete I A] (π : A) (hπirred : Irreducible π) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (hsorted : Monotone s) (u : Fin n → Aˣ)
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * g =
      Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) :
    let incl : (Upper n → A) → V := fun x t => (x t : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    let gramError : M → V := fun X t => (X.transpose * G * X - G) t.val.1 t.val.2
    let dilation : V → V := fun x t => (π : K) ^ j * x t
    let q := LocalDensityMass.Hanke.DVR.q A
    ∃ φ : L → M, (φ 0 = g ∧
      φ = fun x => g * gramIdentityChart (fun a => (π : K) ^ s a * ((u a : A) : K)) x) ∧
      (∀ᶠ x in 𝓝 (0 : L), (φ x).transpose * G * φ x = G ∧ ∀ a b, φ x a b ∈ A) ∧
      ∀ z : Upper n → A,
        let a : L × V := (0, incl (E z))
        ∃ (ψ : V → V) (D : (L × V) ≃L[K] M) (ρ : ℝ),
          let f := fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
          ψ a.2 = incl z ∧
          (∀ᶠ y in 𝓝 a.2, ∀ t : Upper n → A, incl t = y → ψ y = incl (E.symm t)) ∧
          HasStrictFDerivAt f D.toContinuousLinearMap a ∧
          0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
            (∀ p ∈ closedBall a r, gramError (f p) = dilation p.2) ∧
            Measure.map gramError (ν.restrict (D '' closedBall (D.symm (f a)) r)) =
              (((q ^ (∑ t : Upper n, s t.val.1) : ℕ) : ℝ≥0∞) * μL (closedBall 0 r)) •
                μV.restrict (dilation '' closedBall a.2 r) := by
  dsimp only
  have hprod : (μL.prod μV) (gramTubeSourceLattice n A : Set (L × V)) = 1 := by
    rw [uniform_sourceLattice_eq_prod, Measure.prod_prod, hL, hV, mul_one]
  obtain ⟨φ, hφ, hgroup, hrest⟩ :=
    integralGramTube_productAtIsometry_gramErrorHaar_uniform (mM := mM) (bM := bM)
      A hA hball (μL.prod μV) ν hprod hν I π hπirred hπ hna hπnorm hTwo hTwoNorm
      s hsorted u hu j hs g hgA hg
  refine ⟨φ, hφ, hgroup, fun z => ?_⟩
  obtain ⟨ψ, D, ρ, hψ, hinverse, hderiv, hρ, hmap⟩ := hrest z
  let y : V := fun t => ((integralCoordinatesEquiv I π s u j hπ hTwo hs z t : A) : K)
  let dilation : V → V := fun x t => (π : K) ^ j * x t
  let q := LocalDensityMass.Hanke.DVR.q A
  let k := ∑ t : Upper n, (j - s t.val.1)
  let S := ∑ t : Upper n, s t.val.1
  have hsum : k + S = j * Fintype.card (Upper n) := by
    calc
      k + S = ∑ _t : Upper n, j := by
        dsimp only [k, S]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun t _ => Nat.sub_add_cancel (hs t.val.1).le)
      _ = _ := by simp [Nat.mul_comm]
  let c : ℝ≥0∞ := (q ^ k : ℕ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr
    (pow_ne_zero _ (Nat.card_pos (α := IsLocalRing.ResidueField A)).ne')
  have htop : c ≠ ∞ := ENNReal.natCast_ne_top _
  have hcancel : c⁻¹ * c = 1 := by
    rw [mul_comm, ENNReal.mul_inv_cancel hc htop]
  have hpow : ((q ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞) =
      c * ((q ^ S : ℕ) : ℝ≥0∞) := by
    rw [← hsum, pow_add, Nat.cast_mul]
  refine ⟨ψ, D, ρ, hψ, hinverse, hderiv, hρ, fun r hr hrρ => ?_⟩
  obtain ⟨hpoint, heq⟩ := hmap r hr hrρ
  refine ⟨hpoint, heq.trans ?_⟩
  have hd := uniform_map_errorCoords_restrict_prod A hA π hπirred j μL μV hV y r
  change c⁻¹ • Measure.map (dilation ∘ Prod.snd)
      ((μL.prod μV).restrict (closedBall (0, y) r)) = _
  rw [hd, hpow, smul_smul, show c⁻¹ * (μL (closedBall 0 r) *
      (c * ((q ^ S : ℕ) : ℝ≥0∞))) =
      ((q ^ S : ℕ) : ℝ≥0∞) * μL (closedBall 0 r) by
        calc
          _ = (c⁻¹ * c) * (((q ^ S : ℕ) : ℝ≥0∞) * μL (closedBall 0 r)) := by ac_rfl
          _ = _ := by rw [hcancel, one_mul]]

end DVRHaar

end LocalDensity.Odd.GramTransverseCoordinates

namespace LocalDensity.Odd.JordanBasis

open LocalDensityMass GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => Lower n → K
local notation "V" => Upper n → K

private theorem uniform_norm_unit_eq_one (A : Subring K) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (u : Aˣ) : ‖((u : A) : K)‖ = 1 := by
  have h1 : ‖((u : A) : K)‖ ≤ 1 := (hball _).1 (u : A).2
  have h2 : ‖(((u⁻¹ : Aˣ) : A) : K)‖ ≤ 1 := (hball _).1 ((u⁻¹ : Aˣ) : A).2
  have hmul : ((u : A) : K) * (((u⁻¹ : Aˣ) : A) : K) = 1 := by
    have h := congrArg (fun x : A => (x : K)) u.mul_inv
    simpa only [Subring.coe_mul, Subring.coe_one] using h
  have hn : ‖((u : A) : K)‖ * ‖(((u⁻¹ : Aˣ) : A) : K)‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  refine le_antisymm h1 ?_
  calc (1 : ℝ) = ‖((u : A) : K)‖ * ‖(((u⁻¹ : Aˣ) : A) : K)‖ := hn.symm
    _ ≤ ‖((u : A) : K)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖((u : A) : K)‖ := mul_one _

variable [mW : MeasurableSpace (Lower n → K)] [bW : @BorelSpace (Lower n → K) _ mW]
  [mV : MeasurableSpace (Upper n → K)] [bV : @BorelSpace (Upper n → K) _ mV]

set_option maxHeartbeats 800000 in
/-- `sortedGramTube_productAtIsometry_gramErrorDVRHaar_Nodd` with one group chart
`φ` (with `φ 0 = g`, integral isometries of the sorted Jordan Gram near `0`)
chosen before the integral transverse point `z`. For each `z` the transverse
inverse, the linear chart `D` and the radius `ρ` give the same `q ^ J.Nodd` law. -/
theorem sortedGramTube_productAtIsometry_gramErrorDVRHaar_Nodd_uniform
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    [IsFractionRing A K] {L : BasedLattice A K n} {π : A} (J : JordanBasis L π)
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (μL : Measure W) (μV : Measure V) (ν : Measure M)
    [μL.IsAddHaarMeasure] [μV.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hL : μL (dvrCoordinateLattice (ι := Lower n) A : Set W) = 1)
    (hV : μV (dvrCoordinateLattice (ι := Upper n) A : Set V) = 1)
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (I : Ideal A) [IsAdicComplete I A] (hπirred : Irreducible π) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (j : ℕ) (hj : ∀ i, J.scale i < j)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose *
        (LinearMap.BilinForm.toMatrix (J.basis.reindex (Tuple.sort J.scale).symm) L.h).map
          (fun x : A => (x : K)) * g =
      (LinearMap.BilinForm.toMatrix (J.basis.reindex (Tuple.sort J.scale).symm) L.h).map
          (fun x : A => (x : K))) :
    let s : Fin n → ℕ := fun a => J.scale (Tuple.sort J.scale a)
    let u : Fin n → Aˣ := fun a => J.unit (Tuple.sort J.scale a)
    let incl : (Upper n → A) → V := fun x t => (x t : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo (fun a => hj (Tuple.sort J.scale a))
    let G : M := (LinearMap.BilinForm.toMatrix
      (J.basis.reindex (Tuple.sort J.scale).symm) L.h).map (fun x : A => (x : K))
    let gramError : M → V := fun X t => (X.transpose * G * X - G) t.val.1 t.val.2
    let dilation : V → V := fun x t => (π : K) ^ j * x t
    let q := LocalDensityMass.Hanke.DVR.q A
    ∃ φ : W → M, φ 0 = g ∧
      (∀ᶠ x in 𝓝 (0 : W), (φ x).transpose * G * φ x = G ∧ ∀ a b, φ x a b ∈ A) ∧
      ∀ z : Upper n → A,
        let a : W × V := (0, incl (E z))
        ∃ (ψ : V → V) (D : (W × V) ≃L[K] M) (ρ : ℝ),
          let f := fun p : W × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
          ψ a.2 = incl z ∧
          (∀ᶠ y in 𝓝 a.2, ∀ t : Upper n → A, incl t = y → ψ y = incl (E.symm t)) ∧
          HasStrictFDerivAt f D.toContinuousLinearMap a ∧
          0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
            (∀ p ∈ closedBall a r, gramError (f p) = dilation p.2) ∧
            Measure.map gramError (ν.restrict (D '' closedBall (D.symm (f a)) r)) =
              (((q ^ J.Nodd : ℕ) : ℝ≥0∞) * μL (closedBall 0 r)) •
                μV.restrict (dilation '' closedBall a.2 r) := by
  have hG0 : LinearMap.BilinForm.toMatrix (J.basis.reindex (Tuple.sort J.scale).symm) L.h =
      Matrix.diagonal (fun i => π ^ J.scale (Tuple.sort J.scale i) *
        (J.unit (Tuple.sort J.scale i) : A)) :=
    J.gram_in_sorted_scale_basis
  have hGram : (LinearMap.BilinForm.toMatrix
      (J.basis.reindex (Tuple.sort J.scale).symm) L.h).map (fun x : A => (x : K)) =
      Matrix.diagonal (fun i => (π : K) ^ J.scale (Tuple.sort J.scale i) *
        ((J.unit (Tuple.sort J.scale i) : A) : K)) := by
    rw [hG0]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, Subring.coe_mul, Subring.coe_pow]
    · simp only [Matrix.map_apply, Matrix.diagonal_apply_ne _ hab, Subring.coe_zero]
  have hNodd := J.sortedUpperRowScaleSum_eq_Nodd
  have h := integralGramTube_productAtIsometry_gramErrorDVRHaar_uniform (mM := mM) (bM := bM)
    A hA hball μL μV ν hL hV hν I π hπirred hπ hna hπnorm hTwo hTwoNorm
    (fun a => J.scale (Tuple.sort J.scale a)) (Tuple.monotone_sort J.scale)
    (fun a => J.unit (Tuple.sort J.scale a)) (fun a => uniform_norm_unit_eq_one A hball _)
    j (fun a => hj (Tuple.sort J.scale a)) g hgA (by simpa only [hGram] using hg)
  dsimp only at h ⊢
  rw [hGram]
  rw [hNodd] at h
  obtain ⟨φ, hφ, hrest⟩ := h
  exact ⟨φ, hφ.1, hrest⟩

end LocalDensity.Odd.JordanBasis
