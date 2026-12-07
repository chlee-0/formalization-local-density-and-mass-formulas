import LocalDensityMass.Lattice.GramRecurrence
import LocalDensityMass.LocalDensity.Dyadic.Density

/-! Comparison of Hanke's chosen-lift solution subtypes with
`CongruenceSolutions D L r`. A residue vector x is a solution at level K
exactly when its matrix X satisfies X^t (G mod π^K) X = G mod π^K. The chosen
lift reduces to x, reduction preserves matrix products, and symmetry of
X^t G X and G extends the upper-coordinate congruence to every entry.
The equivalence transports the count recurrence at every sufficiently
deep level. -/
noncomputable section
namespace LocalDensityMass
namespace BasedLattice

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Flattening of coefficient vectors to matrices over any coefficient type. -/
def gramFlatEquiv (R : Type*) : (Fin n × Fin n → R) ≃ Matrix (Fin n) (Fin n) R :=
  (Equiv.curry (Fin n) (Fin n) R).trans Matrix.of

/-- A residue vector is a Hanke solution at level K iff its matrix solves the Gram congruence modulo π^K. -/
theorem gram_sol_iff [IsDiscreteValuationRing A] (π : A) (K : ℕ)
    (x : Fin n × Fin n → A ⧸ Ideal.span {π ^ K}) :
    (∀ j, π ^ K ∣ L.gramFlatValue (QuadFormsKB.LocalDensity.DVR.liftI π K x) j -
        L.gramUpperTarget j) ↔
      (gramFlatEquiv _ x).transpose *
          (L.gram.map (Ideal.Quotient.mk (Ideal.span {π ^ K}))) * gramFlatEquiv _ x =
        L.gram.map (Ideal.Quotient.mk (Ideal.span {π ^ K})) := by
  have hlift : (gramFlatMatrix (QuadFormsKB.LocalDensity.DVR.liftI π K x)).map
      (Ideal.Quotient.mk (Ideal.span {π ^ K})) = gramFlatEquiv _ x := by
    ext i j
    change Ideal.Quotient.mk (Ideal.span {π ^ K})
      (QuadFormsKB.LocalDensity.DVR.liftI π K x (i, j)) = x (i, j)
    exact Function.surjInv_eq Ideal.Quotient.mk_surjective (x (i, j))
  have hmap : (L.gramValue
      (gramFlatMatrix (QuadFormsKB.LocalDensity.DVR.liftI π K x))).map
        (Ideal.Quotient.mk (Ideal.span {π ^ K})) =
      (gramFlatEquiv _ x).transpose *
        (L.gram.map (Ideal.Quotient.mk (Ideal.span {π ^ K}))) * gramFlatEquiv _ x := by
    rw [← hlift]
    simp only [gramValue, Matrix.map_mul, Matrix.transpose_map]
  constructor
  · intro h
    rw [← hmap]
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      (L.gramValue_entrywise_dvd_of_upper π K _ h i j))
  · intro h p
    have hHG := hmap.trans h
    have hp : Ideal.Quotient.mk (Ideal.span {π ^ K})
        (L.gramValue (gramFlatMatrix
          (QuadFormsKB.LocalDensity.DVR.liftI π K x)) p.val.1 p.val.2) =
        Ideal.Quotient.mk (Ideal.span {π ^ K}) (L.gram p.val.1 p.val.2) :=
      congrFun (congrFun hHG p.val.1) p.val.2
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hp)

/-- The explicit equivalence of Hanke's level-K solution subtype with the Gram-congruence solutions over A ⧸ (π^K). -/
def gramSolEquiv [IsDiscreteValuationRing A] (π : A) (K : ℕ) :
    {x : Fin n × Fin n → A ⧸ Ideal.span {π ^ K} //
        ∀ j, π ^ K ∣ L.gramFlatValue (QuadFormsKB.LocalDensity.DVR.liftI π K x) j -
          L.gramUpperTarget j} ≃
      {X : Matrix (Fin n) (Fin n) (A ⧸ Ideal.span {π ^ K}) //
        X.transpose * (L.gram.map (Ideal.Quotient.mk (Ideal.span {π ^ K}))) * X =
          L.gram.map (Ideal.Quotient.mk (Ideal.span {π ^ K}))} :=
  Equiv.subtypeEquiv (gramFlatEquiv _) (fun x => L.gram_sol_iff π K x)

variable [IsDiscreteValuationRing A] [CharZero A]
    {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2]

/-- Hanke's level-K count is the same congruence count. -/
theorem gram_sol_card_eq (D : DyadicBase A κ) (K : ℕ) :
    Nat.card {x : Fin n × Fin n → A ⧸ Ideal.span {D.uniformizer ^ K} //
        ∀ j, D.uniformizer ^ K ∣
          L.gramFlatValue (QuadFormsKB.LocalDensity.DVR.liftI D.uniformizer K x) j -
            L.gramUpperTarget j} =
      congruenceCount D L K :=
  Nat.card_congr (L.gramSolEquiv D.uniformizer K)

/-- The multiplied count recurrence for the congruence counts at every deep
level. The q-power exponents are the upper and full matrix index counts. -/
theorem congruenceCount_recurrence (D : DyadicBase A κ) :
    ∃ d : ℕ, ∀ K : ℕ, 2 * d + 1 ≤ K →
      congruenceCount D L (K + 1) *
          LocalDensityMass.Hanke.DVR.q A ^ Fintype.card (GramUpperIndex n) =
        LocalDensityMass.Hanke.DVR.q A ^ Fintype.card (Fin n × Fin n) *
          congruenceCount D L K := by
  obtain ⟨d, hd⟩ := L.gram_recurrence D
  refine ⟨d, fun K hK => ?_⟩
  rw [← L.gram_sol_card_eq D (K + 1), ← L.gram_sol_card_eq D K]
  exact hd K hK

end BasedLattice
end LocalDensityMass
