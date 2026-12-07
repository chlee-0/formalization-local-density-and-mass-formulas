import LocalDensityMass.LocalDensity.Odd.WeightedGramScalarFibres

/-! Fibres of the weighted matrix map on the congruence quotients. -/

noncomputable section

open LocalDensityMass

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π) {r : ℕ}

local notation "Q" => CongruenceRing π r
local notation "t" => algebraMap A Q π

/-- The independent weighted arrays whose image is the specified ordinary matrix. -/
abbrev WeightedEndFibre (X : Matrix J.GroupedIndex J.GroupedIndex Q) :=
  {W : J.WeightedEndCoordinates Q // J.weightedEnd (J.weightedEndEntries W) = X}

/-- A preimage identifies the matrix fibre with the product of the
scalar quotients at the ordered positive differences of scales. -/
def weightedEndFibreEquiv (hπ : π ≠ 0)
    (hscale : ∀ i : J.ScaleIndex, i.val ≤ r)
    (X : Matrix J.GroupedIndex J.GroupedIndex Q) (W₀ : J.WeightedEndFibre X) :
    J.WeightedEndFibre X ≃
      ((p : J.EntryIndex) → CongruenceRing π (p.2.1.val - p.1.1.val)) := by
  let EntryFibre (p : J.EntryIndex) :=
    {x : Q // t ^ (p.2.1.val - p.1.1.val) * x = X p.1 p.2}
  let entries : J.WeightedEndFibre X ≃ ((p : J.EntryIndex) → EntryFibre p) :=
    { toFun := fun W p => ⟨J.blockEntries (J.weightedEndEntries W.val) p,
        congrFun (congrFun W.property p.1) p.2⟩
      invFun := fun f => ⟨fun i j a b => (f (⟨i, a⟩, ⟨j, b⟩)).val, by
        ext a b
        exact (f (a, b)).property⟩
      left_inv := by
        intro W
        apply Subtype.ext
        funext i j a b
        rfl
      right_inv := by
        intro f
        funext p
        apply Subtype.ext
        rfl }
  refine entries.trans (Equiv.piCongrRight fun p => ?_)
  let w := entries W₀ p
  exact (congruenceRingPowFibreEquiv hπ ((Nat.sub_le ..).trans (hscale p.2.1))
    w.val (X p.1 p.2) w.property).symm

/-- Every attainable ordinary matrix has a weighted fibre of the same
cardinality, with one scalar factor for each ordered entry. -/
theorem weightedEndFibre_card
    [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hπ : Irreducible π) (hscale : ∀ i : J.ScaleIndex, i.val ≤ r)
    (X : Matrix J.GroupedIndex J.GroupedIndex Q)
    (hX : ∃ W : J.WeightedEndCoordinates Q, J.weightedEnd (J.weightedEndEntries W) = X) :
    Nat.card (J.WeightedEndFibre X) =
      LocalDensityMass.Hanke.DVR.q A ^ ∑ p : J.EntryIndex, (p.2.1.val - p.1.1.val) := by
  classical
  obtain ⟨W,hW⟩ := hX
  rw [Nat.card_congr (J.weightedEndFibreEquiv hπ.ne_zero hscale X ⟨W,hW⟩), Nat.card_pi]
  simp_rw [LocalDensityMass.Hanke.DVR.card_quot_pow π hπ]
  rw [Finset.prod_pow_eq_pow_sum]

end LocalDensity.Odd.JordanBasis
