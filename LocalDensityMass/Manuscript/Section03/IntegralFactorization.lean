import LocalDensityMass.Geometry.WallForm.WallFactorization

/-! Conditions for the selected Wall factors.
The accepted ordered factorization and rank sum are reused without a new induction. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open Matrix
open scoped Matrix
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [CharZero A] [IsDiscreteValuationRing A]
    {n : ℕ} (L : BasedLattice A F n) (π : A) (hπ : Irreducible π)

/-- Every selected column satisfies B_s and every normalized coefficient law. -/
theorem wallMinimumData_source_conditions
    {g : NaiveOrthogonal.Point L.gram A} (B : L.WallMinimumData π g) :
    (∀ r : Fin B.rank,
      (L.wallImage g (fun i => B.W i r)).val ∈ L.normLattice π B.scale ∧
        L.Q (L.wallImage g (fun i => B.W i r)).val = (2*π^B.scale)*B.E r r) ∧
    (∀ r c : Fin B.rank,
      L.wallForm g (L.wallImage g (fun i => B.W i r))
        (L.wallImage g (fun i => B.W i c)) = π^B.scale*B.E r c) ∧
    (∀ r c : Fin B.rank, algebraMap A F (B.E r c) =
      algebraMap A F (L.wallForm g (L.wallImage g (fun i => B.W i r))
        (L.wallImage g (fun i => B.W i c))) / (algebraMap A F π)^B.scale) ∧
    (L.integralWallBlockZ g B.W).transpose*L.gram = π^B.scale • B.Y ∧
    B.Y*L.integralWallBlockZ g B.W = B.E+B.E.transpose ∧
    (B.point L π hπ.ne_zero).matrix = 1-L.integralWallBlockZ g B.W*B.E⁻¹*B.Y ∧
    (B.point L π hπ.ne_zero).inverse = 1-L.integralWallBlockZ g B.W*(B.E⁻¹).transpose*B.Y := by
  have hwall (r c : Fin B.rank) :
      L.wallForm g (L.wallImage g (fun i => B.W i r))
        (L.wallImage g (fun i => B.W i c)) = π^B.scale*B.E r c := by
    rw [← L.integralWallBlockC_wallForm g B.W r c, B.block]
    rfl
  have hp : algebraMap A F π ≠ 0 := by
    intro hz
    apply hπ.ne_zero
    apply IsFractionRing.injective A F
    simpa only [map_zero] using hz
  refine ⟨?_, hwall, ?_, B.rows, ?_, ?_, ?_⟩
  · intro r
    exact L.wallMinimum_line_norm π g B.scale B.minimum_scale
      (L.wallImage g (fun i => B.W i r)) (B.E r r) (hwall r r)
  · intro r c
    apply (eq_div_iff (pow_ne_zero B.scale hp)).mpr
    rw [hwall, map_mul, map_pow]
    ring
  · exact L.integralWallBlock_YZ π B.scale hπ.ne_zero g B.W B.E B.Y B.block B.rows
  · exact L.integralWallBlockPoint_matrix π B.scale hπ.ne_zero g B.W B.E B.Y
      B.unit B.block B.rows
  · exact L.integralWallBlockPoint_inverse π B.scale hπ.ne_zero g B.W B.E B.Y
      B.unit B.block B.rows

/-- Every binary factor in the ordered Wall factorization satisfies the stated binary conditions. -/
theorem integralWallFactorization
    (g : NaiveOrthogonal.Point L.gram A) :
    ∃ l : List (NaiveOrthogonal.Point L.gram A), l.prod = g ∧
      (∀ u ∈ l,
        (∃ s : ℕ, ∃ v : L.normLattice π s, ∃ hv : IsUnit (L.integralQValue π s v),
          u = L.integralReflectionNaivePoint π s hπ.ne_zero v hv) ∨
        (∃ g₀ : NaiveOrthogonal.Point L.gram A, ∃ B : L.WallMinimumData π g₀,
          B.rank = 2 ∧ u = B.point L π hπ.ne_zero ∧ IsUnit B.E.det ∧
          (∀ r : Fin B.rank, π ∣ B.E r r) ∧
          (∀ r c : Fin B.rank, r ≠ c → π ∣ (B.E r c+B.E c r) ∧ IsUnit (B.E r c)) ∧
          (∀ r : Fin B.rank,
            (L.wallImage g₀ (fun i => B.W i r)).val ∈ L.normLattice π B.scale ∧
              L.Q (L.wallImage g₀ (fun i => B.W i r)).val = (2*π^B.scale)*B.E r r) ∧
          (∀ r c : Fin B.rank,
            L.wallForm g₀ (L.wallImage g₀ (fun i => B.W i r))
              (L.wallImage g₀ (fun i => B.W i c)) = π^B.scale*B.E r c) ∧
          (∀ r c : Fin B.rank, algebraMap A F (B.E r c) =
            algebraMap A F (L.wallForm g₀ (L.wallImage g₀ (fun i => B.W i r))
              (L.wallImage g₀ (fun i => B.W i c))) / (algebraMap A F π)^B.scale) ∧
          (L.integralWallBlockZ g₀ B.W).transpose*L.gram = π^B.scale • B.Y ∧
          B.Y*L.integralWallBlockZ g₀ B.W = B.E+B.E.transpose ∧
          u.matrix = 1-L.integralWallBlockZ g₀ B.W*B.E⁻¹*B.Y ∧
          u.inverse = 1-L.integralWallBlockZ g₀ B.W*(B.E⁻¹).transpose*B.Y)) ∧
      (l.map L.wallMovedRank).sum = L.wallMovedRank g := by
  obtain ⟨l, hprod, hclass, hsum⟩ := L.exists_integralWallFactorization π hπ g
  refine ⟨l, hprod, ?_, hsum⟩
  intro u hu
  rcases hclass u hu with href | ⟨g₀, B, hr, hup⟩
  · exact Or.inl href
  · obtain ⟨hn, hw, hq, hrows, hyz, hmat, hinv⟩ := L.wallMinimumData_source_conditions π hπ B
    refine Or.inr ⟨g₀, B, hr, hup, B.unit, (B.binary_shape hr).1,
      (B.binary_shape hr).2, hn, hw, hq, hrows, hyz, ?_, ?_⟩
    · rw [hup]
      exact hmat
    · rw [hup]
      exact hinv

end LocalDensityMass.BasedLattice
