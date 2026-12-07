import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionConjugation
import LocalDensityMass.Manuscript.Section04.ReflectionGeneration

/-! Prop4a centrality on the same terminal component group.
Integral point conjugation and proved A coverage supply the
conjugating point. No centrality or commutativity certificate is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance centralityGeometricGroup (m : ℕ) : GrpObj (L.geometricModelGroup D m) :=
  L.geometricGroupObject D m
local instance centralityComponentGroup (m : ℕ) : Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m

/-- The integral hom fixes the same canonical reflection under
conjugation; its transformed vector is in the unsaturated B_i. -/
theorem integralComponent_reflection_conjugate (m i : ℕ)
    (hi : i ∈ L.residualIndices D) (g : NaiveOrthogonal.Point L.gram A) :
    L.integralIsometryComponentHom D m g * L.reflectionComponentElement D m i hi *
      (L.integralIsometryComponentHom D m g)⁻¹ =
      L.reflectionComponentElement D m i hi := by
  obtain ⟨v, hv⟩ := L.exists_unitNormalizedNorm_of_mem_residualIndices D i hi
  let f : NaiveOrthogonal.Point L.gram A →* L.geometricComponentGroup D m :=
    L.integralIsometryComponentHom D m
  let w := ((L.originalPointIsometry g).normEquiv D.uniformizer i) v
  have hw := L.reflectionNorm_unit D.uniformizer i D.uniformizer_irreducible.ne_zero
    (L.originalPointIsometry g) v hv
  let r := L.integralReflectionNaivePoint D.uniformizer i D.uniformizer_irreducible.ne_zero v hv
  let r' := L.integralReflectionNaivePoint D.uniformizer i D.uniformizer_irreducible.ne_zero w hw
  let c := L.reflectionComponentElement D m i hi
  have hr : f r = c := L.integralIsometryComponentHom_reflection D m i v hv
  have hr' : f r' = c := L.integralIsometryComponentHom_reflection D m i w hw
  have hgr : g * r = r' * g := mul_inv_eq_iff_eq_mul.mp
    (L.integralReflectionNaivePoint_conjugate D.uniformizer i
      D.uniformizer_irreducible.ne_zero g v hv)
  apply mul_inv_eq_iff_eq_mul.mpr
  calc
    f g * c = f g * f r := congrArg (fun x => f g * x) hr.symm
    _ = f (g * r) := (f.map_mul g r).symm
    _ = f (r' * g) := congrArg f hgr
    _ = f r' * f g := f.map_mul r' g
    _ = c * f g := congrArg (fun x => x * f g) hr'


/-- The canonical reflection commutes with every terminal geometric component (`prop4a`). -/
theorem reflectionComponentElement_commute (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (i : ℕ) (hi : i ∈ L.residualIndices D) (c : L.geometricComponentGroup D m) :
    Commute c (L.reflectionComponentElement D m i hi) := by
  obtain ⟨g, rfl⟩ := L.integralComponent_surjective D m hm c
  change L.integralIsometryComponentHom D m g * L.reflectionComponentElement D m i hi =
    L.reflectionComponentElement D m i hi * L.integralIsometryComponentHom D m g
  exact mul_inv_eq_iff_eq_mul.mp
    (L.integralComponent_reflection_conjugate D m i hi g)

/-- The terminal component group is abelian because its generating reflections are central. -/
theorem component_mul_comm (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (c d : L.geometricComponentGroup D m) : c * d = d * c := by
  obtain ⟨indices, rfl⟩ := L.component_product D m hm d
  have main : ∀ indices : List {i : ℕ // i ∈ L.residualIndices D},
      Commute c (indices.map (fun i => L.reflectionComponentElement D m i.val i.property)).prod := by
    intro indices
    induction indices with
    | nil => exact Commute.one_right c
    | cons i indices ih =>
      exact (L.reflectionComponentElement_commute D m hm i.val i.property c).mul_right ih
  exact (main indices).eq

/-- Commutative group structure extending the same group. -/
def componentCommGroup (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    CommGroup (L.geometricComponentGroup D m) where
  __ := L.componentGroupStructure D m
  mul_comm := L.component_mul_comm D m hm

/-- Every terminal geometric component has square one, including the empty product. -/
theorem component_mul_self (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (c : L.geometricComponentGroup D m) :
    c * c = 1 := by
  obtain ⟨indices, rfl⟩ := L.component_product D m hm c
  have main : ∀ indices : List {i : ℕ // i ∈ L.residualIndices D},
      let p := (indices.map (fun i => L.reflectionComponentElement D m i.val i.property)).prod
      p * p = 1 := by
    intro indices
    induction indices with
    | nil => exact one_mul 1
    | cons i indices ih =>
      simp only [List.map_cons, List.prod_cons]
      let a := L.reflectionComponentElement D m i.val i.property
      let b := (indices.map (fun i => L.reflectionComponentElement D m i.val i.property)).prod
      have hc := L.component_mul_comm D m hm b a
      change (a * b) * (a * b) = 1
      calc
        (a * b) * (a * b) = (a * a) * (b * b) := by
          simp only [mul_assoc]
          rw [← mul_assoc b a b, hc, mul_assoc]
        _ = 1 := by rw [L.reflectionComponentElement_mul_self D m i.val i.property, ih, one_mul]
  exact main indices

/-- Repetition-free supported reflection products cover every terminal component.
This is an upper bound on generators, not an independence assertion. -/
theorem component_finset_product (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (c : L.geometricComponentGroup D m) :
    letI := L.componentCommGroup D m hm
    ∃ s : Finset {i : ℕ // i ∈ L.residualIndices D},
      (∏ i ∈ s, L.reflectionComponentElement D m i.val i.property) = c := by
  classical
  letI := L.componentCommGroup D m hm
  obtain ⟨indices, rfl⟩ := L.component_product D m hm c
  have main : ∀ indices : List {i : ℕ // i ∈ L.residualIndices D},
      ∃ s : Finset {i : ℕ // i ∈ L.residualIndices D},
        (∏ i ∈ s, L.reflectionComponentElement D m i.val i.property) =
          (indices.map (fun i => L.reflectionComponentElement D m i.val i.property)).prod := by
    intro indices
    induction indices with
    | nil => exact ⟨∅, rfl⟩
    | cons i indices ih =>
      obtain ⟨s, hs⟩ := ih
      simp only [List.map_cons, List.prod_cons]
      by_cases hi : i ∈ s
      · refine ⟨s.erase i, ?_⟩
        rw [← hs, ← Finset.mul_prod_erase s _ hi]
        let a : L.geometricComponentGroup D m := L.reflectionComponentElement D m i.val i.property
        let p : L.geometricComponentGroup D m :=
          ∏ x ∈ s.erase i, L.reflectionComponentElement D m x.val x.property
        change p = a * (a * p)
        have ha : a * a = 1 := L.reflectionComponentElement_mul_self D m i.val i.property
        calc
          p = 1 * p := (one_mul p).symm
          _ = (a * a) * p := congrArg (fun z => z * p) ha.symm
          _ = a * (a * p) := mul_assoc a a p
      · refine ⟨insert i s, ?_⟩
        rw [Finset.prod_insert hi, hs]
        rfl
  exact main indices

/-- Honest finite cardinal upper bound; exact component relations remain separate. -/
theorem component_card_le (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Nat.card (L.geometricComponentGroup D m) ≤ 2 ^ (L.residualIndices D).card := by
  classical
  letI := L.componentCommGroup D m hm
  letI := L.componentGroup_finite D m
  letI := Fintype.ofFinite (L.geometricComponentGroup D m)
  let f : Finset {i : ℕ // i ∈ L.residualIndices D} → L.geometricComponentGroup D m :=
    fun s => ∏ i ∈ s, L.reflectionComponentElement D m i.val i.property
  have hf : Function.Surjective f := L.component_finset_product D m hm
  have h := Fintype.card_le_of_surjective f hf
  simpa only [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_coe] using h
end LocalDensityMass.BasedLattice
