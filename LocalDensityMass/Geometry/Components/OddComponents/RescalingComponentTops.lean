import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRelations

/-! Paths of indices in `prop:beta-all-relations`. The edges are the
rescaling indices and an invariant function identifies vertices joined by
a path. -/
noncomputable section

namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Each upward edge starts at an odd residual index. -/
theorem rescalingIndices_subset_oddResidualIndices :
    L.rescalingIndices D ⊆ L.oddResidualIndices D := by
  intro i hi
  exact (L.rescalingCondition_odd_endpoints D i
    ((L.mem_rescalingIndices D i).mp hi)).1

/-- The source J: odd vertices with no outgoing upward edge. -/
def topIndices : Finset ℕ := L.oddResidualIndices D \ L.rescalingIndices D

@[simp] theorem mem_topIndices (i : ℕ) :
    i ∈ L.topIndices D ↔
      i ∈ L.oddResidualIndices D ∧ i ∉ L.rescalingIndices D :=
  Finset.mem_sdiff

/-- The number of path tops, using the proved edge-start inclusion. -/
theorem topIndices_card :
    (L.topIndices D).card =
      (L.oddResidualIndices D).card - (L.rescalingIndices D).card :=
  Finset.card_sdiff_of_subset (L.rescalingIndices_subset_oddResidualIndices D)

/-- The rescaling cutoff terminates every upward arithmetic path. -/
private theorem componentTop_exists_distance (i : ℕ) :
    ∃ m : ℕ, i + 2*m ∉ L.rescalingIndices D := by
  refine ⟨L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
    D.ramificationIndex + 1, ?_⟩
  intro hi
  have hb := L.rescaling_index_bound D _ ((L.mem_rescalingIndices D _).mp hi)
  omega

/-- First vertex with no upward edge on i, i+2, i+4, …. The rescaling path terminates. -/
def componentTop (i : ℕ) : ℕ :=
  i + 2 * Nat.find (L.componentTop_exists_distance D i)

/-- All preceding edges of the path exist, and its endpoint has no upward edge. -/
theorem componentTop_spec (i : ℕ) :
    L.componentTop D i ∉ L.rescalingIndices D ∧
      ∃ m : ℕ, L.componentTop D i = i + 2*m ∧
        ∀ t < m, i + 2*t ∈ L.rescalingIndices D := by
  refine ⟨Nat.find_spec (L.componentTop_exists_distance D i),
    Nat.find (L.componentTop_exists_distance D i), rfl, ?_⟩
  intro t ht
  by_contra hn
  exact Nat.find_min (L.componentTop_exists_distance D i) ht hn

/-- Starting at an odd vertex reaches an odd top of the same path. -/
theorem componentTop_mem_topIndices (i : ℕ) (hi : i ∈ L.oddResidualIndices D) :
    L.componentTop D i ∈ L.topIndices D := by
  obtain ⟨hnot, m, heq, hpath⟩ := L.componentTop_spec D i
  apply (L.mem_topIndices D _).mpr
  refine ⟨?_, hnot⟩
  cases m with
  | zero => simpa only [heq, Nat.mul_zero, Nat.add_zero] using hi
  | succ t =>
      have hend := (L.rescalingCondition_odd_endpoints D (i + 2*t)
        ((L.mem_rescalingIndices D _).mp (hpath t (Nat.lt_succ_self t)))).2
      simpa only [heq, Nat.mul_succ, Nat.add_assoc] using hend

/-- A vertex with no upward edge is already its path top. -/
theorem componentTop_eq_self (i : ℕ) (hi : i ∉ L.rescalingIndices D) :
    L.componentTop D i = i := by
  have hm : Nat.find (L.componentTop_exists_distance D i) = 0 :=
    (Nat.find_eq_zero _).mpr (by simpa only [Nat.mul_zero, Nat.add_zero] using hi)
  simp only [componentTop, hm, Nat.mul_zero, Nat.add_zero]

/-- Every function respecting the edge relations equals its value at
the path top. Concrete classes may instantiate f once their edge law is proved. -/
theorem eq_componentTop_of_rescaling_invariant {α : Type*} (f : ℕ → α)
    (hf : ∀ i ∈ L.rescalingIndices D, f i = f (i+2)) (i : ℕ) :
    f i = f (L.componentTop D i) := by
  obtain ⟨_, m, heq, hpath⟩ := L.componentTop_spec D i
  have hchain : ∀ t ≤ m, f i = f (i + 2*t) := by
    intro t
    induction t with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]
    | succ t ih =>
        intro htm
        calc
          f i = f (i + 2*t) := ih (by omega)
          _ = f ((i + 2*t) + 2) := hf _ (hpath t (by omega))
          _ = f (i + 2*Nat.succ t) := by rw [Nat.mul_succ, Nat.add_assoc]
  rw [heq]
  exact hchain m le_rfl

end LocalDensityMass.BasedLattice
