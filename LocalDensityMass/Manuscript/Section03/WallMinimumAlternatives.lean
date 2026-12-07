import LocalDensityMass.Geometry.WallForm.WallMinimumBlock

/-! Lem3c: minimum valuation, integral norm quotient unit, and the
same-scale normalized binary alternative on the unsaturated Wall image. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Matrix
open Matrix
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [CharZero A] [IsDiscreteValuationRing A]
    {n : ℕ} (L : BasedLattice A F n) (π : A) (hπ : Irreducible π)

include hπ

/-- The minimum diagonal valuation gives B_s and its field quotient unit. -/
theorem wallMinimum_line_of_value
    (g : NaiveOrthogonal.Point L.gram A) (s : ℕ)
    (hs : WallMinimumBlock.valueIdeal (L.wallForm g) = Ideal.span {π^s})
    (v : L.wallSpace g)
    (hv : IsDiscreteValuationRing.addVal A (L.wallForm g v v) = (s : ℕ∞)) :
    v.val ∈ L.normLattice π s ∧
      ∃ u : Aˣ, L.Q v.val = (2 * π^s) * (u : A) ∧
        algebraMap A F (L.Q v.val) / (2 * (algebraMap A F π)^s) =
          algebraMap A F (u : A) := by
  obtain ⟨u, hu⟩ := (IsDiscreteValuationRing.addVal_eq_iff_associated
    (π^s) (L.wallForm g v v)).mp ((hπ.addVal_pow s).trans hv.symm)
  have hn := L.wallMinimum_line_norm π g s hs v (u : A) hu.symm
  have hden : (2 : F) * (algebraMap A F π)^s ≠ 0 := by
    intro hz
    apply (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0) (pow_ne_zero s hπ.ne_zero))
    apply IsFractionRing.injective A F
    simpa only [map_mul, map_pow, map_ofNat, map_zero] using hz
  refine ⟨hn.1, u, hn.2, ?_⟩
  apply (div_eq_iff hden).mpr
  rw [hn.2]
  simp only [map_mul, map_pow, map_ofNat]
  ring

/-- The minimum-scale block is a line or a plane with the stated normalized coefficients. -/
theorem wallMinimum_line_or_binary_block
    (g : NaiveOrthogonal.Point L.gram A) (hg : g.matrix ≠ 1) (s : ℕ)
    (hs : WallMinimumBlock.valueIdeal (L.wallForm g) = Ideal.span {π^s}) :
    (∃ v : L.wallSpace g,
      IsDiscreteValuationRing.addVal A (L.wallForm g v v) = (s : ℕ∞) ∧
      v.val ∈ L.normLattice π s ∧
      ∃ u : Aˣ, L.Q v.val = (2 * π^s) * (u : A) ∧
        algebraMap A F (L.Q v.val) / (2 * (algebraMap A F π)^s) =
          algebraMap A F (u : A)) ∨
    (∃ v w : L.wallSpace g, ∃ E : Matrix (Fin 2) (Fin 2) A,
      v.val ∈ L.normLattice π s ∧ w.val ∈ L.normLattice π s ∧
      (∀ r c : Fin 2,
        L.wallForm g (![v,w] r) (![v,w] c) = π^s * E r c) ∧
      (∀ r c : Fin 2, algebraMap A F (E r c) =
        algebraMap A F (L.wallForm g (![v,w] r) (![v,w] c)) /
          (algebraMap A F π)^s) ∧
      IsUnit E.det ∧ π ∣ E 0 0 ∧ π ∣ E 1 1 ∧
      π ∣ (E 0 1 + E 1 0) ∧ IsUnit (E 0 1) ∧ IsUnit (E 1 0)) := by
  let B := WallMinimumBlock.normalized (L.wallForm g) (π^s) (pow_ne_zero s hπ.ne_zero)
    (WallMinimumBlock.divides (L.wallForm g) (π^s) hs)
  have hB (x y : L.wallSpace g) : L.wallForm g x y = π^s * B x y :=
    WallMinimumBlock.normalized_spec _ _ _ _ x y
  have he : ∃ x y, IsUnit (B x y) :=
    WallMinimumBlock.normalized_unit_value π hπ (L.wallForm g) s hs
  rcases WallMinimumBlock.line_or_plane π hπ B he with
    ⟨v, hv⟩ | ⟨v, w, ha, hb, hcross, hc, hd, hdet⟩
  · obtain ⟨u, hu⟩ := hv
    have hvu : L.wallForm g v v = (u : A) * π^s := by
      rw [hB, ← hu]
      exact mul_comm _ _
    have hval : IsDiscreteValuationRing.addVal A (L.wallForm g v v) = (s : ℕ∞) :=
      IsDiscreteValuationRing.addVal_def _ u hπ s hvu
    exact Or.inl ⟨v, hval, L.wallMinimum_line_of_value π hπ g s hs v hval⟩
  · let E : Matrix (Fin 2) (Fin 2) A := !![B v v, B v w; B w v, B w w]
    have hE (r c : Fin 2) : E r c = B (![v,w] r) (![v,w] c) := by
      fin_cases r <;> fin_cases c <;> rfl
    have hwall (r c : Fin 2) :
        L.wallForm g (![v,w] r) (![v,w] c) = π^s * E r c := by
      rw [hE]
      exact hB _ _
    have hp : algebraMap A F π ≠ 0 := by
      intro hz
      apply hπ.ne_zero
      apply IsFractionRing.injective A F
      simpa only [map_zero] using hz
    have hquot (r c : Fin 2) : algebraMap A F (E r c) =
        algebraMap A F (L.wallForm g (![v,w] r) (![v,w] c)) /
          (algebraMap A F π)^s := by
      apply (eq_div_iff (pow_ne_zero s hp)).mpr
      rw [hwall, map_mul, map_pow]
      ring
    have hvn := L.wallMinimum_line_norm π g s hs v (B v v) (hB v v)
    have hwn := L.wallMinimum_line_norm π g s hs w (B w w) (hB w w)
    exact Or.inr ⟨v, w, E, hvn.1, hwn.1, hwall, hquot, hdet, ha, hb, hcross, hc, hd⟩

end LocalDensityMass.BasedLattice
