import LocalDensityMass.Invariants.QuotientBorelFlagSchubertGaussianStep

/-! Receiving graphs after the Gaussian pivot step.
The permutation extension fixes every old prefix slot. Full finite compatible
induction and the affine-cell cover are still separate obligations. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SchubertGaussianGraph
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (b : Basis (I ⊕ J) k V)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- The tensor-unit map preserves every split-basis coordinate. -/
theorem lid_coordinate (z : k ⊗[k] V) (i : I ⊕ J) :
    b.repr ((TensorProduct.lid k V) z) i = (b.baseChange k).repr z i := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul a v => simp [Basis.baseChange_repr_tmul,mul_comm]

omit [DecidableEq I] [DecidableEq J] in
/-- The OLD rational graph retains its coordinate equations. -/
theorem mem_graph (A : Matrix J I k) (x : V) :
    x ∈ SubspaceGraphChart.rationalGraphSubspace b A ↔
      ∀ j, b.repr x (Sum.inr j) = ∑ i, A j i * b.repr x (Sum.inl i) := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    intro j
    change b.repr ((TensorProduct.lid k V) z) (Sum.inr j) =
      ∑ i, A j i * b.repr ((TensorProduct.lid k V) z) (Sum.inl i)
    simpa only [lid_coordinate] using (SubspaceGraphChart.mem_scalarGraph b k A z).mp hz j
  · intro h
    refine ⟨(TensorProduct.lid k V).symm x,?_,(TensorProduct.lid k V).apply_symm_apply x⟩
    apply (SubspaceGraphChart.mem_scalarGraph b k A _).mpr
    simpa only [← lid_coordinate,LinearEquiv.apply_symm_apply] using h

/-- The left-coordinate projection on the entire receiving subspace. -/
def leftCoordinates (Q : Submodule k V) : Q →ₗ[k] (I → k) where
  toFun x i := b.repr x.val (Sum.inl i)
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp

/-- Equal ranks turn coordinate detection into the inverse coordinates. -/
def coordinateEquiv (Q : Submodule k V) (hdim : finrank k Q = Fintype.card I)
    (hinj : ∀ x ∈ Q, (∀ i, b.repr x (Sum.inl i) = 0) → x = 0) : Q ≃ₗ[k] (I → k) := by
  let := Module.Finite.of_basis b
  have hi : Function.Injective (leftCoordinates b Q) := by
    apply (leftCoordinates b Q).ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have hz : x.val = 0 := hinj x.val x.property (congrFun hx)
    exact Subtype.ext hz
  exact LinearMap.linearEquivOfInjective (leftCoordinates b Q) hi (by simpa using hdim)

/-- OLD coefficients are the right coordinates after the inverse left projection. -/
def graphMatrix (Q : Submodule k V) (hdim : finrank k Q = Fintype.card I)
    (hinj : ∀ x ∈ Q, (∀ i, b.repr x (Sum.inl i) = 0) → x = 0) : Matrix J I k :=
  LinearMap.toMatrix' ((show Q →ₗ[k] (J → k) from
    { toFun := fun x j => b.repr x.val (Sum.inr j)
      map_add' := by intros; ext j; simp
      map_smul' := by intros; ext j; simp }).comp (coordinateEquiv b Q hdim hinj).symm.toLinearMap)

/-- Coordinate detection constructs the entire OLD receiving graph, not just a frame. -/
theorem graphMatrix_eq (Q : Submodule k V) (hdim : finrank k Q = Fintype.card I)
    (hinj : ∀ x ∈ Q, (∀ i, b.repr x (Sum.inl i) = 0) → x = 0) :
    Q = SubspaceGraphChart.rationalGraphSubspace b (graphMatrix b Q hdim hinj) := by
  let := Module.Finite.of_basis b
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    apply (mem_graph b _ x).mpr
    intro j
    have he := LinearMap.toMatrix'_mulVec
      ((show Q →ₗ[k] (J → k) from
        { toFun := fun x j => b.repr x.val (Sum.inr j)
          map_add' := by intros; ext j; simp
          map_smul' := by intros; ext j; simp }).comp (coordinateEquiv b Q hdim hinj).symm.toLinearMap)
      ((coordinateEquiv b Q hdim hinj) ⟨x,hx⟩)
    have hj := congrFun he j
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at hj
    exact hj.symm
  · rw [SubspaceGraphChart.rationalGraphSubspace_finrank,hdim]

variable {N : ℕ}

omit [DecidableEq I] [DecidableEq J] in
/-- Equality of OLD rational graphs determines the matrix. -/
theorem graphMatrix_unique (A B : Matrix J I k)
    (h : SubspaceGraphChart.rationalGraphSubspace b A =
      SubspaceGraphChart.rationalGraphSubspace b B) : A = B := by
  apply SubspaceGraphChart.scalarGraph_injective b k
  exact Submodule.map_injective_of_injective (TensorProduct.lid k V).injective h

variable (e : Basis (Fin N) k V)

/-- The OLD pivot split has exactly the unextended coordinates. -/
theorem pivot_coordinate (w : Equiv.Perm (Fin N)) (r : ℕ) (x : V)
    (i : SchubertPivot.column (n := N) r ⊕ SchubertPrefix.suffix N r) :
    (SchubertNormalization.pivotBasis e w r).repr x i =
      e.repr x (w (SchubertPrefix.splitEquiv r i)) := by
  have h := SchubertNormalization.pivotBasis_repr e k w r ((TensorProduct.lid k V).symm x) i
  change ((SchubertNormalization.pivotBasis e w r).baseChange k).repr
    ((TensorProduct.lid k V).symm x) i =
      (e.baseChange k).repr ((TensorProduct.lid k V).symm x) (w (SchubertPrefix.splitEquiv r i)) at h
  simpa only [← lid_coordinate,← SchubertGaussianStep.lid_repr,LinearEquiv.apply_symm_apply] using h

/-- Swap only the next slot and the unused pivot's old slot, in the same permutation. -/
def appendPermutation (w : Equiv.Perm (Fin N)) (r : ℕ) (hr : r < N) (j : Fin N) :
    Equiv.Perm (Fin N) := (Equiv.swap ⟨r,hr⟩ (w.symm j)).trans w

/-- Every previous literal prefix label is unchanged. -/
theorem appendPermutation_old (w : Equiv.Perm (Fin N)) (r : ℕ) (hr : r < N) (j : Fin N)
    (hj : ∀ i : SchubertPivot.column (n := N) r, w i.val ≠ j)
    (i : Fin N) (hi : i.val < r) : appendPermutation w r hr j i = w i := by
  have h1 : i ≠ ⟨r,hr⟩ := by
    intro h
    have hh : i.val = r := congrArg Fin.val h
    omega
  have h2 : i ≠ w.symm j := by
    intro h
    exact hj ⟨i,hi⟩ ((congrArg w h).trans (w.apply_symm_apply j))
  change w (Equiv.swap ⟨r,hr⟩ (w.symm j) i) = w i
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The new prefix slot is exactly the chosen pivot. -/
theorem appendPermutation_new (w : Equiv.Perm (Fin N)) (r : ℕ) (hr : r < N) (j : Fin N) :
    appendPermutation w r hr j ⟨r,hr⟩ = j := by
  change w (Equiv.swap ⟨r,hr⟩ (w.symm j) ⟨r,hr⟩) = j
  rw [Equiv.swap_apply_left,w.apply_symm_apply]

/-- Extended coordinate detection gives the unique next OLD receiving graph. -/
theorem extended_graph (w : Equiv.Perm (Fin N)) (r : ℕ) (hr : r < N)
    (P Q : Submodule k V) (j : Fin N) (v : V)
    (hdim : finrank k Q = r+1)
    (hinj : ∀ x ∈ P, (∀ i : SchubertPivot.column (n := N) r, e.repr x (w i.val) = 0) → x = 0)
    (hzero : ∀ i : SchubertPivot.column (n := N) r, e.repr v (w i.val) = 0)
    (hunit : e.repr v j = 1)
    (hnew : ∀ i : SchubertPivot.column (n := N) r, w i.val ≠ j)
    (hspan : P ⊔ Submodule.span k {v} = Q) :
    ∃! M : Matrix (SchubertPrefix.suffix N (r+1)) (SchubertPivot.column (n := N) (r+1)) k,
      Q = SubspaceGraphChart.rationalGraphSubspace
        (SchubertNormalization.pivotBasis e (appendPermutation w r hr j) (r+1)) M := by
  let c := SchubertNormalization.pivotBasis e (appendPermutation w r hr j) (r+1)
  have hdetect : ∀ x ∈ Q, (∀ i : SchubertPivot.column (n := N) (r+1),
      c.repr x (Sum.inl i) = 0) → x = 0 := by
    intro x hx hz
    apply SchubertGaussianStep.extend_coordinates_zero e (fun i : SchubertPivot.column (n := N) r => w i.val)
      j P Q v hinj hzero hunit hspan x hx
    intro i
    cases i with
    | inl i =>
      have hh := hz ⟨i.val,by have := i.property; omega⟩
      rw [pivot_coordinate] at hh
      change e.repr x (appendPermutation w r hr j i.val) = 0 at hh
      rw [appendPermutation_old w r hr j hnew i.val i.property] at hh
      exact hh
    | inr i =>
      have hh := hz ⟨⟨r,hr⟩,by simp⟩
      rw [pivot_coordinate] at hh
      change e.repr x (appendPermutation w r hr j ⟨r,hr⟩) = 0 at hh
      rw [appendPermutation_new] at hh
      exact hh
  have hd : finrank k Q = Fintype.card (SchubertPivot.column (n := N) (r+1)) := by
    rw [SchubertPivot.prefix_card ⟨r+1,by omega⟩]
    exact hdim
  refine ⟨graphMatrix c Q hd hdetect,graphMatrix_eq c Q hd hdetect,?_⟩
  intro M hM
  exact graphMatrix_unique c M _ (hM.symm.trans (graphMatrix_eq c Q hd hdetect))

/-- The OLD graph supplies every detection premise for the next graph internally. -/
theorem graph_step (w : Equiv.Perm (Fin N)) (r : ℕ) (hr : r < N)
    (A : Matrix (SchubertPrefix.suffix N r) (SchubertPivot.column (n := N) r) k)
    (Q : Submodule k V)
    (hPQ : SubspaceGraphChart.rationalGraphSubspace (SchubertNormalization.pivotBasis e w r) A ≤ Q)
    (hQ : finrank k Q = r+1) :
    ∃ (j : Fin N) (v : V), v ∈ Q ∧ e.repr v j = 1 ∧
      (∀ i : SchubertPivot.column (n := N) r, e.repr v (w i.val) = 0) ∧
      (∀ i, j < i → e.repr v i = 0) ∧
      (∀ i : Fin N, i.val < r → appendPermutation w r hr j i = w i) ∧
      SubspaceGraphChart.rationalGraphSubspace (SchubertNormalization.pivotBasis e w r) A ⊔
        Submodule.span k {v} = Q ∧
      ∃! M : Matrix (SchubertPrefix.suffix N (r+1)) (SchubertPivot.column (n := N) (r+1)) k,
        Q = SubspaceGraphChart.rationalGraphSubspace
          (SchubertNormalization.pivotBasis e (appendPermutation w r hr j) (r+1)) M := by
  obtain ⟨j,v,hv,hu,hz,hl,hn,_,hs⟩ :=
    SchubertGaussianStep.graph_pivot_step e w ⟨r,by omega⟩ A Q hPQ hQ
  exact ⟨j,v,hv,hu,hz,hl,appendPermutation_old w r hr j hn,hs,
    extended_graph e w r hr _ Q j v hQ (SchubertGaussianStep.graph_coordinates_zero e w r A) hz hu hn hs⟩

/-- The first rank-one space supplies its permutation and unique OLD graph internally. -/
theorem first_graph (Q : Submodule k V) (hQ : finrank k Q = 1) :
    ∃ (hr : 0 < N) (j : Fin N) (v : V), v ∈ Q ∧ e.repr v j = 1 ∧
      (∀ i, j < i → e.repr v i = 0) ∧ Submodule.span k {v} = Q ∧
      ∃! M : Matrix (SchubertPrefix.suffix N 1) (SchubertPivot.column (n := N) 1) k,
        Q = SubspaceGraphChart.rationalGraphSubspace
          (SchubertNormalization.pivotBasis e (appendPermutation (Equiv.refl _) 0 hr j) 1) M := by
  let := Module.Finite.of_basis e
  have hN : finrank k Q ≤ N := by
    have he := finrank_eq_card_basis e
    simpa only [he,Fintype.card_fin] using Submodule.finrank_le Q
  have hr : 0 < N := by omega
  obtain ⟨j,v,hv,hu,hl,hs⟩ := SchubertGaussianStep.first_pivot e Q hQ
  have hz (i : SchubertPivot.column (n := N) 0) : False := by have := i.property; omega
  refine ⟨hr,j,v,hv,hu,hl,hs,?_⟩
  exact extended_graph e (Equiv.refl _) 0 hr ⊥ Q j v hQ
    (by intro x hx _; exact hx)
    (by intro i; exact (hz i).elim) hu (by intro i; exact (hz i).elim) (by simpa using hs)
end LocalDensityMass.SchubertGaussianGraph

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open SchubertGaussianGraph SchubertNormalization SubspaceGraphChart
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "bs" => (fun t : Fin s.length => L.quotientFieldSubspaceGraphBasis D m hm K (s.get t))
local notation "P" => L.quotientFieldFlagRationalSubspace D m hm K s bs

/-- The next stage has a unique receiving graph with every old pivot slot fixed. -/
theorem quotientFieldFlagGaussian_graph_step
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (w : Equiv.Perm (Fin N)) (t u : Fin s.length)
    (hstep : finrank K (s.get u) = finrank K (s.get t)+1)
    (M : Matrix (SchubertPrefix.suffix N (finrank K (s.get t)))
      (SchubertPivot.column (n := N) (finrank K (s.get t))) K)
    (hgraph : P q t = rationalGraphSubspace (pivotBasis e w (finrank K (s.get t))) M) :
    ∃ (hr : finrank K (s.get t) < N) (j : Fin N)
      (v : L.quotientFieldBorelLineIndex D m hm K → K),
      v ∈ P q u ∧ e.repr v j = 1 ∧
      (∀ i : SchubertPivot.column (n := N) (finrank K (s.get t)), e.repr v (w i.val) = 0) ∧
      (∀ i, j < i → e.repr v i = 0) ∧
      (∀ i : Fin N, i.val < finrank K (s.get t) →
        appendPermutation w (finrank K (s.get t)) hr j i = w i) ∧
      P q t ⊔ Submodule.span K {v} = P q u ∧
      ∃! B : Matrix (SchubertPrefix.suffix N (finrank K (s.get t)+1))
        (SchubertPivot.column (n := N) (finrank K (s.get t)+1)) K,
        P q u = rationalGraphSubspace
          (pivotBasis e (appendPermutation w (finrank K (s.get t)) hr j) (finrank K (s.get t)+1)) B := by
  have hbound : finrank K (s.get u) ≤ N := by
    have he := finrank_eq_card_basis e
    simpa only [he,Fintype.card_fin] using Submodule.finrank_le (s.get u)
  have hr : finrank K (s.get t) < N := by omega
  obtain ⟨j,v,hv,hu,hz,hl,hn,_,hs⟩ :=
    L.quotientFieldFlagGaussian_step D m hm K e s q w t u hstep M hgraph
  have hd : finrank K (P q u) = finrank K (s.get t)+1 :=
    (L.quotientFieldFlagRationalSubspace_finrank D m hm K s bs q u).trans hstep
  have hi : ∀ x ∈ P q t, (∀ i : SchubertPivot.column (n := N) (finrank K (s.get t)),
      e.repr x (w i.val) = 0) → x = 0 := by
    rw [hgraph]
    exact SchubertGaussianStep.graph_coordinates_zero e w _ M
  exact ⟨hr,j,v,hv,hu,hz,hl,appendPermutation_old w _ hr j hn,hs,
    extended_graph e w _ hr (P q t) (P q u) j v hd hi hz hu hn hs⟩

/-- Completeness supplies the next graph stage, retaining all previous pivot slots. -/
theorem quotientFieldFlagGaussian_graph_next
    (hc : ∀ j : Fin N, ∃ u : Fin s.length, finrank K (s.get u) = j.val+1)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (w : Equiv.Perm (Fin N)) (t : Fin s.length) (hb : finrank K (s.get t) < N)
    (M : Matrix (SchubertPrefix.suffix N (finrank K (s.get t)))
      (SchubertPivot.column (n := N) (finrank K (s.get t))) K)
    (hgraph : P q t = rationalGraphSubspace (pivotBasis e w (finrank K (s.get t))) M) :
    ∃ u : Fin s.length, finrank K (s.get u) = finrank K (s.get t)+1 ∧
      ∃ (hr : finrank K (s.get t) < N) (j : Fin N)
      (v : L.quotientFieldBorelLineIndex D m hm K → K),
      v ∈ P q u ∧ e.repr v j = 1 ∧
      (∀ i : SchubertPivot.column (n := N) (finrank K (s.get t)), e.repr v (w i.val) = 0) ∧
      (∀ i, j < i → e.repr v i = 0) ∧
      (∀ i : Fin N, i.val < finrank K (s.get t) →
        appendPermutation w (finrank K (s.get t)) hr j i = w i) ∧
      P q t ⊔ Submodule.span K {v} = P q u ∧
      ∃! B : Matrix (SchubertPrefix.suffix N (finrank K (s.get t)+1))
        (SchubertPivot.column (n := N) (finrank K (s.get t)+1)) K,
        P q u = rationalGraphSubspace
          (pivotBasis e (appendPermutation w (finrank K (s.get t)) hr j) (finrank K (s.get t)+1)) B := by
  obtain ⟨u,hu⟩ := hc ⟨finrank K (s.get t),hb⟩
  exact ⟨u,hu,L.quotientFieldFlagGaussian_graph_step D m hm K e s q w t u hu M hgraph⟩

/-- A numerical rank-one stage supplies its first OLD receiving graph. -/
theorem quotientFieldFlagGaussian_first_graph
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (t : Fin s.length) (ht : finrank K (s.get t) = 1) :
    ∃ (hr : 0 < N) (j : Fin N) (v : L.quotientFieldBorelLineIndex D m hm K → K),
      v ∈ P q t ∧ e.repr v j = 1 ∧ (∀ i, j < i → e.repr v i = 0) ∧
      Submodule.span K {v} = P q t ∧
      ∃! M : Matrix (SchubertPrefix.suffix N 1) (SchubertPivot.column (n := N) 1) K,
        P q t = rationalGraphSubspace (pivotBasis e (appendPermutation (Equiv.refl _) 0 hr j) 1) M :=
  first_graph e (P q t)
    ((L.quotientFieldFlagRationalSubspace_finrank D m hm K s bs q t).trans ht)

/-- Same chosen Borel supplies the basis and first graph stage internally. -/
theorem quotientFieldBorelGaussian_first_graph :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∀ q : L.quotientFieldFlagClass D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K)
        (X := SpecPoint), 0 < N →
        ∃ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
          finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t) = 1 ∧
          ∃ (hr : 0 < N) (j : Fin N) (v : L.quotientFieldBorelLineIndex D m hm K → K),
            let Q := L.quotientFieldFlagRationalSubspace D m hm K
              (L.quotientFieldBorelChevalleyFlag D m hm K)
              (fun i => L.quotientFieldSubspaceGraphBasis D m hm K
                ((L.quotientFieldBorelChevalleyFlag D m hm K).get i)) q t
            v ∈ Q ∧ e.repr v j = 1 ∧ (∀ i, j < i → e.repr v i = 0) ∧
            Submodule.span K {v} = Q ∧
            ∃! M : Matrix (SchubertPrefix.suffix N 1) (SchubertPivot.column (n := N) 1) K,
              Q = rationalGraphSubspace (pivotBasis e (appendPermutation (Equiv.refl _) 0 hr j) 1) M := by
  obtain ⟨N,e,he,_,hc,_⟩ := L.quotientFieldBorelSchubertRecovery D m hm K
  refine ⟨N,e,he,?_⟩
  intro q hn
  obtain ⟨t,ht⟩ := hc ⟨0,hn⟩
  exact ⟨t,ht,L.quotientFieldFlagGaussian_first_graph D m hm K e _ q t ht⟩
end LocalDensityMass.BasedLattice
