import LocalDensityMass.Geometry.Residual.ResidualDimensionRows
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OddQuotientOccupiedOneHead
import LocalDensityMass.Geometry.Kernel.Quotients.OddQuotientRadicalQuotient
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OddQuotientTwoHeadDimension

/-! The Proposition 7.3 via its revised principal-minor argument. -/

noncomputable section
open Classical
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible

/-- The vertex/edge parity, using Lemma 7.2(a) in the
strict, occupied, even-rank branch outside the vertex. -/
theorem residualDimension_odd_iff_vertex_or_edge_principalMinors (i : ℕ) :
    Odd (L.residualDimension D i) ↔ L.VertexCondition D i ∨ L.EdgeCondition D i := by
  by_cases hv : L.VertexCondition D i
  · exact iff_of_true (L.vertexCondition_residualDimension_odd D i hv) (Or.inl hv)
  by_cases hocc : i ∈ L.jordanScales D
  · have hpos := (L.mem_jordanScales D i).mp hocc
    by_cases hν : L.canonicalNormExponent π hπ i < D.ramificationIndex + i
    · by_cases hs : L.canonicalNormExponent π hπ i < L.radicalNormExponent π hπ i
      · rcases Nat.even_or_odd (L.jordanRank D i) with he | ho
        · let J := L.jordanAssembly π hπ
          rw [L.jordanScales_eq D J.toFiniteModularAssembly] at hocc
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hocc
          have hSigned := (J.occupied_oneHead_radical_nonzero_iff_signed_defect D j
            (L.jordanRank_eq_block D J j ▸ he) hv hν hs).2
          let Q := L.normImageQuadratic D (J.scale j) hv
          have hPair : L.normImagePairing D (J.scale j) = Q.polarBilin := by
            apply LinearMap.ext
            intro x
            apply LinearMap.ext
            intro y
            rw [QuadraticMap.polarBilin_apply_apply]
            exact L.normImagePairing_eq_polar D (J.scale j) hv x y
          have hPolar : Odd (L.residualDimension D (J.scale j)) ↔
              ∃ z ∈ Quadratic.polarRadical Q, Q z ≠ 0 := by
            rw [L.residualDimension_odd_iff_normImagePolar_nonzero D (J.scale j) hv]
            have hMem (z : L.NormImage D (J.scale j)) :
                z ∈ LinearMap.ker (L.normImagePairing D (J.scale j)) ↔
                  z ∈ Quadratic.polarRadical Q := by
              rw [hPair]
              rfl
            constructor
            · rintro ⟨z, hz⟩
              exact ⟨z.val, (hMem z.val).mp z.property, hz⟩
            · rintro ⟨z, hz, hQz⟩
              exact ⟨⟨z, (hMem z).mpr hz⟩, hQz⟩
          have hEdge : L.EdgeCondition D (J.scale j) ↔
              J.determinantDefect D (J.scale j) =
                ((D.ramificationIndex + L.canonicalNormExponent π hπ (J.scale j) -
                  J.scale j : ℕ) : ℕ∞) := by
            simp only [EdgeCondition, hpos, he, hs, hν, true_and]
            rfl
          exact (hPolar.trans hSigned).trans (hEdge.symm.trans (or_iff_right hv).symm)
        · have h := (L.strictNormImage_dimension_of_odd_rank D i hv hocc hν hs ho).2
          exact iff_of_false (Nat.not_odd_iff_even.mpr h)
            (fun h' => h'.elim hv (fun he => Nat.not_even_iff_odd.mpr ho he.2.1))
      · have hle := L.canonicalNormExponent_le_radical π hπ i
        have heq : L.radicalNormExponent π hπ i = L.canonicalNormExponent π hπ i := by omega
        have h := (L.lowNorm_noVertex_equalNorm_dimension D i hv hocc hν heq).2
        exact iff_of_false (Nat.not_odd_iff_even.mpr h)
          (fun h' => h'.elim hv (fun he => hs he.2.2.1))
    · have h := L.residualDimension_even_of_canonicalNorm_bound_noVertex D i
        (Nat.le_of_not_gt hν) hv
      exact iff_of_false (Nat.not_odd_iff_even.mpr h)
        (fun h' => h'.elim hv (fun he => hν he.2.2.2.1))
  · rw [L.residualDimension_odd_iff_vertex_of_missing D i hocc]
    exact (or_iff_left (fun he : L.EdgeCondition D i =>
      hocc ((L.mem_jordanScales D i).mpr he.1))).symm

/-- Proposition 7.3 gives the bound, parity, three dimension cases, and support cutoff
for the residual spaces in terms of the canonical norm data. -/
theorem odd_quotient_principalMinors (i : ℕ) :
    0 ≤ L.normImageDefect D i ∧ L.normImageDefect D i ≤ min 2 (L.jordanRank D i) ∧
    (Odd (L.residualDimension D i) ↔ L.VertexCondition D i ∨ L.EdgeCondition D i) ∧
    (L.normImageDefect D i ≤ 1 →
      L.residualDimension D i =
        2 * ((L.jordanRank D i - L.normImageDefect D i) / 2) +
          (if L.VertexCondition D i ∨ L.EdgeCondition D i then 1 else 0)) ∧
    (L.normImageDefect D i = 2 → Odd (L.jordanRank D i) →
      L.residualDimension D i = L.jordanRank D i - 2) ∧
    (L.normImageDefect D i = 2 → Even (L.jordanRank D i) →
      L.residualDimension D i = L.jordanRank D i + 2 *
        (if L.jordanDeterminantDefect D i =
          ((L.canonicalNormExponent π hπ i + L.canonicalWeightExponent π hπ i - 2 * i : ℕ) : ℕ∞)
        then 1 else 0) - 3) ∧
    (L.jordanScaleBound π hπ + D.ramificationIndex < i → L.residualDimension D i = 0) :=
  ⟨Nat.zero_le _, L.normImageDefect_le_rank D i,
    L.residualDimension_odd_iff_vertex_or_edge_principalMinors D i,
    (fun hμ => L.residualDimension_eq_of_normImageDefect_le_one_of_odd_iff D i hμ
      (L.residualDimension_odd_iff_vertex_or_edge_principalMinors D i)),
    L.residualDimension_eq_of_normImageDefect_two_odd D i,
    L.residualDimension_evenRow_of_normImageDefect_two_principalMinor D i,
    L.residualDimension_zero_above_jordanScaleBound D i⟩

end LocalDensityMass.BasedLattice

namespace LocalDensityMass.FiniteExtension

local instance principalMinorsPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance principalMinorsNormedField : NontriviallyNormedField F := normedFieldStructure F
local instance principalMinorsUltrametric : IsUltrametricDist F := ultrametric F
local instance principalMinorsProper : ProperSpace F := proper F
local instance principalMinorsCharZero : CharZero F := charZero F
local instance principalMinorsDVR : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance principalMinorsResidueFintype : Fintype (Residue F) := residueFintype F
local instance principalMinorsResidueChar : CharP (Residue F) 2 := residue_charTwo F
variable {n : ℕ} (L : BasedLattice (Integers F) F n)

/-- Proposition 7.3 over every finite extension of the dyadic field. -/
theorem odd_quotient_principalMinors (i : ℕ) :
    0 ≤ L.normImageDefect (base F) i ∧ L.normImageDefect (base F) i ≤ min 2 (L.jordanRank (base F) i) ∧
    (Odd (L.residualDimension (base F) i) ↔ L.VertexCondition (base F) i ∨ L.EdgeCondition (base F) i) ∧
    (L.normImageDefect (base F) i ≤ 1 →
      L.residualDimension (base F) i =
        2 * ((L.jordanRank (base F) i - L.normImageDefect (base F) i) / 2) +
          (if L.VertexCondition (base F) i ∨ L.EdgeCondition (base F) i then 1 else 0)) ∧
    (L.normImageDefect (base F) i = 2 → Odd (L.jordanRank (base F) i) →
      L.residualDimension (base F) i = L.jordanRank (base F) i - 2) ∧
    (L.normImageDefect (base F) i = 2 → Even (L.jordanRank (base F) i) →
      L.residualDimension (base F) i = L.jordanRank (base F) i + 2 *
        (if L.jordanDeterminantDefect (base F) i =
          ((L.canonicalNormExponent (base F).uniformizer (base F).uniformizer_irreducible i +
            L.canonicalWeightExponent (base F).uniformizer (base F).uniformizer_irreducible i - 2 * i : ℕ) : ℕ∞)
        then 1 else 0) - 3) ∧
    (L.jordanScaleBound (base F).uniformizer (base F).uniformizer_irreducible + (base F).ramificationIndex < i → L.residualDimension (base F) i = 0) :=
  BasedLattice.odd_quotient_principalMinors L (base F) i

end LocalDensityMass.FiniteExtension
