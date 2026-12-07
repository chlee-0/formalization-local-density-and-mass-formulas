import LocalDensityMass.Geometry.WallForm.WallUnaryReflection
import LocalDensityMass.Geometry.WallForm.WallMovedSpace

/-! Integral factorization in the same h-point group.
The F moved rank drives induction and gives the exact rank sum. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open Matrix
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [CharZero A] {n : ℕ} (L : BasedLattice A F n)

/-- The F moved rank of an integral point. -/
def wallMovedRank (g : NaiveOrthogonal.Point L.gram A) : ℕ :=
  (1-g.matrix.map (algebraMap A F)).rank

omit [CharZero A] in
/-- Group correction retains both matrices and F scalars. -/
theorem wallMovedRank_corrected (u g : NaiveOrthogonal.Point L.gram A) :
    L.wallMovedRank (u⁻¹*g)=
      (1-u.inverse.map (algebraMap A F)*g.matrix.map (algebraMap A F)).rank := by
  simp only [wallMovedRank,NaiveOrthogonal.Point.mul_matrix,NaiveOrthogonal.Point.inv_matrix,Matrix.map_mul]

/-- Factors are integral reflections or selected binary Wall blocks. -/
def IsIntegralWallFactor (π : A) (hπ : π ≠ 0) (u : NaiveOrthogonal.Point L.gram A) : Prop :=
  (∃ s : ℕ, ∃ v : L.normLattice π s, ∃ hv : IsUnit (L.integralQValue π s v),
      u=L.integralReflectionNaivePoint π s hπ v hv) ∨
  (∃ g : NaiveOrthogonal.Point L.gram A, ∃ B : L.WallMinimumData π g,
      B.rank=2 ∧ u=B.point L π hπ)

variable [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π)

include hπ in
/-- Every selected factor has the reflection/binary classification. -/
theorem wallMinimumPoint_isFactor (g : NaiveOrthogonal.Point L.gram A) (hg : g.matrix ≠ 1) :
    L.IsIntegralWallFactor π hπ.ne_zero (L.wallMinimumPoint π hπ g hg) := by
  let B := L.wallMinimumData π hπ g hg
  rcases B.rank_small with h|h
  · obtain ⟨v,hv,hvpoint⟩ := B.unary_reflection L π hπ.ne_zero h
    exact Or.inl ⟨B.scale,v,hv,hvpoint⟩
  · exact Or.inr ⟨g,B,h,rfl⟩

include hπ in
omit [CharZero A] in
/-- Exact additive rank balance for the internally selected factor and group correction. -/
theorem wallMinimumPoint_rank_balance (g : NaiveOrthogonal.Point L.gram A) (hg : g.matrix ≠ 1) :
    L.wallMovedRank ((L.wallMinimumPoint π hπ g hg)⁻¹*g)+
      L.wallMovedRank (L.wallMinimumPoint π hπ g hg)=L.wallMovedRank g := by
  let B := L.wallMinimumData π hπ g hg
  rw [wallMovedRank_corrected]
  change (1-(B.point L π hπ.ne_zero).inverse.map (algebraMap A F)*g.matrix.map (algebraMap A F)).rank+
    (1-(B.point L π hπ.ne_zero).matrix.map (algebraMap A F)).rank=_
  exact L.integralWallBlockPoint_movedSpace_rank_balance π B.scale hπ.ne_zero g
    B.W B.E B.Y B.unit B.block B.rows

include hπ in
omit [CharZero A] in
/-- Strict decrease on the corrected integral point, measured on F. -/
theorem wallMinimumPoint_corrected_lt (g : NaiveOrthogonal.Point L.gram A) (hg : g.matrix ≠ 1) :
    L.wallMovedRank ((L.wallMinimumPoint π hπ g hg)⁻¹*g)<L.wallMovedRank g := by
  let B := L.wallMinimumData π hπ g hg
  have hu : L.wallMovedRank (L.wallMinimumPoint π hπ g hg) = B.rank :=
    (B.ranks L π hπ.ne_zero).1
  have hj : 0 < B.rank := by rcases B.rank_small with hr | hr <;> omega
  have hbalance := L.wallMinimumPoint_rank_balance π hπ g hg
  omega

include hπ in
/-- Full integral factorization and exact F rank sum, including the empty identity product. -/
theorem exists_integralWallFactorization (g : NaiveOrthogonal.Point L.gram A) :
    ∃ l : List (NaiveOrthogonal.Point L.gram A), l.prod=g ∧
      (∀ u ∈ l, L.IsIntegralWallFactor π hπ.ne_zero u) ∧
      (l.map L.wallMovedRank).sum=L.wallMovedRank g := by
  have main : ∀ r : ℕ, ∀ g : NaiveOrthogonal.Point L.gram A, L.wallMovedRank g=r →
      ∃ l : List (NaiveOrthogonal.Point L.gram A), l.prod=g ∧
        (∀ u ∈ l, L.IsIntegralWallFactor π hπ.ne_zero u) ∧
        (l.map L.wallMovedRank).sum=L.wallMovedRank g := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro g hr
      by_cases hg : g=1
      · subst g
        refine ⟨[],rfl,by simp,?_⟩
        change 0=(1-(1 : Matrix (Fin n) (Fin n) A).map (algebraMap A F)).rank
        rw [Matrix.map_one (algebraMap A F) (map_zero _) (map_one _),sub_self,Matrix.rank_zero]
      · have hgm : g.matrix ≠ 1 := fun hm => hg ((L.wallPoint_matrix_eq_one_iff g).mp hm)
        let u := L.wallMinimumPoint π hπ g hgm
        let g' := u⁻¹*g
        have hlt : L.wallMovedRank g'<r := by
          rw [← hr]
          exact L.wallMinimumPoint_corrected_lt π hπ g hgm
        obtain ⟨l,hprod,hclass,hsum⟩ := ih (L.wallMovedRank g') hlt g' rfl
        refine ⟨u::l,?_,?_,?_⟩
        · rw [List.prod_cons,hprod]
          exact mul_inv_cancel_left u g
        · intro x hx
          rcases List.mem_cons.mp hx with hxu|hxl
          · subst x
            exact L.wallMinimumPoint_isFactor π hπ g hgm
          · exact hclass x hxl
        · rw [List.map_cons,List.sum_cons,hsum]
          exact (Nat.add_comm _ _).trans (L.wallMinimumPoint_rank_balance π hπ g hgm)
  exact main (L.wallMovedRank g) g rfl

variable {T : Type*} [CommRing T] [Algebra A T]

omit [CharZero A] [IsDiscreteValuationRing A] in
/-- The entire same ordered product is retained over every scalar algebra, including nonflat tests. -/
theorem integralWallFactorization_scalar_product (g : NaiveOrthogonal.Point L.gram A)
    (l : List (NaiveOrthogonal.Point L.gram A)) (hl : l.prod=g) :
    (l.map (NaiveOrthogonal.Point.mapHom L.gram (Algebra.ofId A T))).prod=
      NaiveOrthogonal.Point.map L.gram (Algebra.ofId A T) g := by
  rw [← MonoidHom.map_list_prod,hl]
  rfl

variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]

/-- The uniformizer of the dyadic base gives the integral Wall factorization. -/
theorem uniformizer_integralWallFactorization (D : DyadicBase A κ)
    (g : NaiveOrthogonal.Point L.gram A) :
    ∃ l : List (NaiveOrthogonal.Point L.gram A), l.prod=g ∧
      (∀ u ∈ l, L.IsIntegralWallFactor D.uniformizer D.uniformizer_irreducible.ne_zero u) ∧
      (l.map L.wallMovedRank).sum=L.wallMovedRank g :=
  L.exists_integralWallFactorization D.uniformizer D.uniformizer_irreducible g
end LocalDensityMass.BasedLattice
