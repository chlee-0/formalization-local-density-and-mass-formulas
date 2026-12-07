import LocalDensityMass.MassFormula.GanYuLocalCoefficients
import LocalDensityMass.LocalDensity.Odd.GanYuDensityFormula

/-! The coefficient limit that the global formula needs at an odd place. -/

noncomputable section

open Filter Topology
open LocalDensityMass

namespace LocalDensityMass.MassFormula

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The finite coefficient count on the quotient of the source Gram. -/
def ganYuCoefficientCount (π : A) (H : Matrix (Fin n) (Fin n) A) (k : ℕ) : ℕ :=
  let Hbar := H.map (Ideal.Quotient.mk (Ideal.span {π ^ k}))
  Nat.card {X : Matrix (Fin n) (Fin n) (CongruenceRing π k) //
    ganYuColumnCoefficients Hbar X = ganYuQuadraticCoefficients Hbar}

/-- The two receiver conditions give the same matrix count at every level when
two is a unit. -/
theorem ganYuCoefficientCount_eq_gram (π : A) (H : Matrix (Fin n) (Fin n) A)
    (hH : H.IsSymm) (htwo : IsUnit (2 : A)) (k : ℕ) :
    ganYuCoefficientCount π H k = LocalDensity.congruenceCount π H k := by
  let f := Ideal.Quotient.mk (Ideal.span {π ^ k})
  have hbar : (H.map f).IsSymm := hH.map f
  have htwoBar : IsUnit (2 : CongruenceRing π k) := by
    simpa only [map_ofNat] using htwo.map f
  unfold ganYuCoefficientCount LocalDensity.congruenceCount LocalDensity.CongruenceSolutions
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun X =>
    ganYuColumnCoefficients_eq_iff_gram _ X hbar htwoBar)

/-- The half-normalized Gan–Yu value is the limit of the polynomial coefficient counts on the same odd completed lattice. -/
theorem exists_tendsto_ganYuCoefficientCount
    {F : Type*} [IsDomain A] [IsDiscreteValuationRing A]
    [Fintype (IsLocalRing.ResidueField A)] [Field F] [Algebra A F] [IsFractionRing A F]
    (L : BasedLattice A F n) (π : A) (hπ : Irreducible π) (htwo : IsUnit (2 : A)) :
    ∃ J : LocalDensity.Odd.JordanBasis L π,
      Tendsto (fun k : ℕ =>
        (1 / 2 : ℝ) * (Fintype.card (IsLocalRing.ResidueField A) : ℝ) ^
          (-((k * (n * (n - 1) / 2) : ℕ) : ℤ)) *
          (ganYuCoefficientCount π L.gram k : ℝ)) atTop (𝓝 J.ganYuDensity) := by
  obtain ⟨J, hJ⟩ := LocalDensity.Odd.exists_hasLocalDensity_eq_ganYu L π hπ htwo
  refine ⟨J, ?_⟩
  unfold LocalDensity.HasLocalDensity LocalDensity.densitySequence
    LocalDensity.unhalvedDensitySequence at hJ
  simpa only [ganYuCoefficientCount_eq_gram π L.gram L.gram_symmetric htwo, mul_assoc] using hJ

end LocalDensityMass.MassFormula
