import LocalDensityMass.LocalDensity.Odd.GramTransverseIntegralProduct

/-! The identity product chart with one group chart for every transverse point.
The group factor `φ` of the identity chart comes from the field identity chart of
the diagonal Gram fibre and does not depend on the integral transverse
point `z`. This statement chooses `φ` and its derivative before `z`; only the
transverse inverse `ψ` depends on `z`. -/

noncomputable section

open Filter Set Topology
open scoped Matrix.Norms.Elementwise BigOperators

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] {n : ℕ}

local notation "V" => Upper n → K
local notation "L" => Lower n → K
local notation "M" => Matrix (Fin n) (Fin n) K

/-- One group chart at the identity serves every integral transverse point: the same
`φ` and derivative `D` give, with the transverse inverse `ψ` at `z`, the strict
product derivative, its determinant modulus and its integral lattice. -/
theorem integralGramTube_productAtIdentity_uniformGroupChart
    (A : Subring K) (hA : IsOpen (A : Set K)) (I : Ideal A) [IsAdicComplete I A]
    (π : A) (hπK : (π : K) ≠ 0) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (u : Fin n → Aˣ) (hu : ∀ a, ‖((u a : A) : K)‖ = 1)
    (j : ℕ) (hs : ∀ a, s a < j) :
    let incl : (Upper n → A) → V := fun x q => (x q : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    let c : Fin n → K := fun a => (π : K) ^ (j - s a)
    ∃ (φ : L → M) (D : L →L[K] M),
      (φ 0 = 1 ∧ φ = gramIdentityChart (fun a => (π : K) ^ s a * ((u a : A) : K))) ∧
      HasStrictFDerivAt φ D 0 ∧
      (∀ᶠ x in 𝓝 (0 : L), (φ x).transpose * G * φ x = G ∧ ∀ a b, φ x a b ∈ A) ∧
      ∀ z : Upper n → A, (∀ p, ‖(z p : K)‖ ≤ 1) →
        ∃ (ψ : V → V) (T : V →L[K] V),
          ψ (incl (E z)) = incl z ∧
          (∀ᶠ y in 𝓝 (incl (E z)), ∀ t : Upper n → A, incl t = y → ψ y = incl (E.symm t)) ∧
          HasStrictFDerivAt (fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2)))
            (gramTubeProductDerivative 1 (1 + scaledUpper (π : K) s j (incl z)) D
              ((upperEmbedding c).comp T)) (0, incl (E z)) ∧
          ‖(gramTubeProductDerivativeMatrix (1 + scaledUpper (π : K) s j (incl z)) D c T).det‖ =
            ‖(π : K)‖ ^ (∑ p : Upper n, (j - s p.val.1)) ∧
          (Monotone s → (∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1) →
            ∀ v : L × V, (∀ q, v.1 q ∈ A) → (∀ q, v.2 q ∈ A) →
            ∀ a b, gramTubeProductDerivative 1 (1 + scaledUpper (π : K) s j (incl z)) D
              ((upperEmbedding c).comp T) v a b ∈ A) := by
  dsimp only
  let incl : (Upper n → A) → V := fun x q => (x q : K)
  let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
  let uK : Fin n → Kˣ := fun a => Units.map A.subtype.toMonoidHom (u a)
  let g : Fin n → K := fun a => (π : K) ^ s a * ((u a : A) : K)
  have hg (a : Fin n) : g a ≠ 0 := mul_ne_zero (pow_ne_zero _ hπK) (uK a).ne_zero
  have h2 : (2 : K) ≠ 0 := by
    intro h
    simp [h] at hTwoNorm
  obtain ⟨hφ0, hφ, hD, hnear, -⟩ := gramIdentityChart_spec g hg h2
  let φ : L → M := gramIdentityChart g
  let D : L →L[K] M := (gramIdentityCoordinateLinearEquiv g hg h2).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl K L V)
  have hf : HasStrictFDerivAt φ D 0 := hφ
  have hφzero : φ 0 = 1 := hφ0
  let S : Set M := {X | ∀ a b, X a b ∈ A}
  have hS : IsOpen S := by
    have heq : S = ⋂ a : Fin n, ⋂ b : Fin n, (fun X : M => X a b) ⁻¹' (A : Set K) := by
      ext X
      simp [S]
    rw [heq]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      hA.preimage ((continuous_apply b).comp (continuous_apply a))
  have hS1 : (1 : M) ∈ S := by
    intro a b
    by_cases he : a = b <;> simp [Matrix.one_apply, he]
  let φEntries : L → (Fin n → Fin n → K) := φ
  let DEntries : L →L[K] (Fin n → Fin n → K) := D
  have hEntries : HasStrictFDerivAt φEntries DEntries 0 := hf
  have hc : ContinuousAt φ (0 : L) := hEntries.continuousAt
  have hInt : ∀ᶠ x in 𝓝 (0 : L), φ x ∈ S :=
    hc.eventually_mem (hS.mem_nhds (hφzero.symm ▸ hS1))
  refine ⟨φ, D, ⟨hφzero, rfl⟩, hf, ?_, ?_⟩
  · filter_upwards [hnear, hInt] with x hx hxi
    exact ⟨hx.2, hxi⟩
  intro z hz
  have hnorm := normalizedDerivative_norm_det (π : K) hπK hna hπnorm hTwoNorm s uK hu j hs (incl z) hz
  have hdet : (LinearMap.toMatrix'
      (normalizedDerivative (π : K) s uK j (incl z)).toLinearMap).det ≠ 0 := by
    intro h
    simp [h] at hnorm
  obtain ⟨ψ, T, hψ0, hψ, hDT, hψnear⟩ :=
    integralCoordinatesEquiv_localStrictInverse A hA I π hπK hπ s u j hTwo hs z hdet
  refine ⟨ψ, T, hψ0, hψnear, ?_, ?_, ?_⟩
  · have hp := hasStrictFDerivAt_gramTubeProduct φ ψ D T (π : K) s j 0 (incl (E z)) hf hψ
    rw [hφzero, hψ0] at hp
    exact hp
  · exact gramTubeProductDerivativeMatrix_norm_det (π : K) hπK hna hπnorm hTwoNorm s uK hu j hs
      (incl z) hz D T hD hDT
  · intro hsorted hball v hvL hvV a b
    let c : Fin n → K := fun t => (π : K) ^ (j - s t)
    let U : M := 1 + scaledUpper (π : K) s j (incl z)
    have hLower (t r : Fin n) : D v.1 t r ∈ A :=
      gramIdentityLowerDerivative_mem_subring A π s hsorted u g hg (fun _ => rfl)
        h2 v.1 hvL t r
    have hUpper (q : Upper n) : T v.2 q ∈ A :=
      normalizedDerivative_rightInverse_mem_subring A hball π hπK hna hπnorm hTwoNorm
        s u hu j hs z T hDT v.2 hvV q
    have hScaled (x : V) (hx : ∀ q, x q ∈ A) (t r : Fin n) :
        upperEmbedding c x t r ∈ A := by
      rw [upperEmbedding_apply]
      apply A.mul_mem (π ^ (j - s t)).property
      unfold upperEntry
      split
      · exact hx _
      · exact A.zero_mem
    have hU (t r : Fin n) : U t r ∈ A := by
      have hone : (1 : M) t r ∈ A := by
        by_cases h : t = r <;> simp [Matrix.one_apply, h, A.one_mem, A.zero_mem]
      change (1 : M) t r + c t * upperEntry (incl z) t r ∈ A
      rw [← upperEmbedding_apply]
      exact A.add_mem hone (hScaled (incl z) (fun q => (z q).property) t r)
    change ((D v.1 : M) * U + (1 : M) * (upperEmbedding c (T v.2) : M)) a b ∈ A
    rw [Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    exact A.add_mem (A.sum_mem fun t _ => A.mul_mem (hLower a t) (hU t b))
      (hScaled (T v.2) hUpper a b)

end LocalDensity.Odd.GramTransverseCoordinates
