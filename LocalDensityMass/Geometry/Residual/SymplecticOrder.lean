import LocalDensityMass.Geometry.Residual.SymplecticPairRecurrence
import LocalDensityMass.Geometry.Residual.SymplecticPairCount

/-! Closed order of the full alternating-isometry group. Every normalized
pair and true complement used by the rank induction is constructed internally. -/
noncomputable section
open Module Submodule
open scoped BigOperators
universe u v
namespace LocalDensityMass.Quadratic

private theorem symplecticGroup_finite {K : Type u} {W : Type v}
    [Field K] [Fintype K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : LinearMap.BilinForm K W) : Finite (polarIsometryGroup B) := by
  classical
  letI : Fintype W := Fintype.ofEquiv (Fin (finrank K W) → K)
    (Module.finBasis K W).equivFun.toEquiv.symm
  exact Finite.of_injective (fun g : polarIsometryGroup B => fun x : W => g.val x) (by
    intro g h hgh
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact congrFun hgh x)

private theorem symplecticOrder_step (q r : ℕ) :
    ((q^(2*(r+1))-1)*q^(2*(r+1)-1)) *
      (q^(r*r)*∏ j ∈ Finset.range r, (q^(2*(j+1))-1)) =
        q^((r+1)*(r+1))*∏ j ∈ Finset.range (r+1), (q^(2*(j+1))-1) := by
  have he : 2*(r+1)-1+r*r = (r+1)*(r+1) := by
    have hs : 2*(r+1)-1 = 2*r+1 := by omega
    rw [hs]
    ring
  have hp : q^((r+1)*(r+1)) = q^(2*(r+1)-1)*q^(r*r) := by
    rw [← pow_add, he]
  rw [hp, Finset.prod_range_succ]
  ring

private theorem symplecticOrder_all (K : Type u) [Field K] [Fintype K] [CharP K 2]
    (r : ℕ) : ∀ {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (B : LinearMap.BilinForm K W) (hB : B.IsAlt) (hN : B.Nondegenerate)
      (hdim : finrank K W = 2*r),
      Nat.card (polarIsometryGroup B) =
        Nat.card K ^ (r*r) *
          ∏ j ∈ Finset.range r, (Nat.card K ^ (2*(j+1))-1) := by
  induction r with
  | zero =>
    intro W _ _ _ B hB hN hdim
    have hz : finrank K W = 0 := by simpa using hdim
    letI : Subsingleton W := Module.finrank_zero_iff.mp hz
    letI : Subsingleton (polarIsometryGroup B) := ⟨by
      intro g h
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      exact Subsingleton.elim _ _⟩
    simpa using (Nat.card_unique (α := polarIsometryGroup B))
  | succ r ih =>
    intro W _ _ _ B hB hN hdim
    letI : Finite (polarIsometryGroup B) := symplecticGroup_finite B
    have hp : 0 < finrank K W := by omega
    obtain ⟨e,he⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
    have hBe : B e ≠ 0 := by
      intro h
      apply he
      apply hN.1 e
      intro w
      exact congrArg (fun f : Module.Dual K W => f w) h
    obtain ⟨f,hef⟩ := LinearMap.surjective hBe (1 : K)
    let C := B.orthogonal (span K ({e,f} : Set W))
    obtain ⟨_,_,_,hCN,hCd⟩ := symplecticPair_stabilizer_equiv B hB hN e f hef
    change finrank K C + 2 = finrank K W at hCd
    have hdC : finrank K C = 2*r := by omega
    have hCA : (B.restrict C).IsAlt := fun x => hB.self_eq_zero x.val
    letI : Finite (polarIsometryGroup (B.restrict C)) := symplecticGroup_finite (B.restrict C)
    have hc := symplectic_card_pair_recurrence B hB hN e f hef
    rw [symplecticPair_card_of_finrank_eq_two_mul B hB hN (r+1) (by omega) hdim,
      ih (B.restrict C) hCA hCN hdC] at hc
    exact hc.trans (symplecticOrder_step (Nat.card K) r)

/-- Full symplectic order over every finite characteristic-two field, including
rank zero. No basis, normalized pair, complement or counting certificate is input. -/
theorem symplectic_card {K : Type u} {W : Type v}
    [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
    [Fintype K] [FiniteDimensional K W]
    (B : LinearMap.BilinForm K W) (hB : B.IsAlt) (hN : B.Nondegenerate)
    (r : ℕ) (hdim : finrank K W = 2*r) :
    Nat.card (polarIsometryGroup B) =
      Nat.card K ^ (r*r) *
        ∏ j ∈ Finset.range r, (Nat.card K ^ (2*(j+1))-1) := by
  exact symplecticOrder_all K r B hB hN hdim

end LocalDensityMass.Quadratic
