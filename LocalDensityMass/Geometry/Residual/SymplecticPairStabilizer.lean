import LocalDensityMass.Geometry.Residual.SymplecticGeneration
import Mathlib.GroupTheory.GroupAction.Basic

/-! The ordered-pair stabilizer in the full alternating-isometry group.
The maps extend by identity and restrict to the true polar complement. -/
noncomputable section
open Module Submodule
universe u v
namespace LocalDensityMass.Quadratic
variable {K : Type u} {W : Type v} [Field K] [CharP K 2]
  [AddCommGroup W] [Module K W]

/-- The true complement group is the literal full-group pair stabilizer.
Both summand actions, complement nondegeneracy and exact dimension are outputs. -/
theorem symplecticPair_stabilizer_equiv [FiniteDimensional K W]
    (B : LinearMap.BilinForm K W) (hB : B.IsAlt) (hN : B.Nondegenerate)
    (e f : W) (hef : B e f = 1) :
    let P := span K ({e,f} : Set W)
    let C := B.orthogonal P
    ∃ E : polarIsometryGroup (B.restrict C) ≃*
        MulAction.stabilizer (polarIsometryGroup B) (e,f),
      (∀ (g : polarIsometryGroup (B.restrict C)) (p : P) (c : C),
        (E g).val.val ((p:W)+(c:W)) = (p:W)+(g.val c:W)) ∧
      (∀ (g : MulAction.stabilizer (polarIsometryGroup B) (e,f)) (p : P) (c : C),
        g.val.val ((p:W)+(c:W)) = (p:W)+((E.symm g).val c:W)) ∧
      (B.restrict C).Nondegenerate ∧ finrank K C + 2 = finrank K W := by
  classical
  let P := span K ({e,f} : Set W)
  let C := B.orthogonal P
  obtain ⟨hPC,hCN,_⟩ := symplecticPair_complement B hB hN e f hef
  let ext := complementExtensionHom B hB P C hPC
    (fun p c => c.property p p.property)
  have happ (g : polarIsometryGroup (B.restrict C)) (p : P) (c : C) :
      (ext g).val ((p:W)+(c:W)) = (p:W)+(g.val c:W) :=
    complementExtension_sum P C hPC g.val p c
  let F : polarIsometryGroup (B.restrict C) →*
      MulAction.stabilizer (polarIsometryGroup B) (e,f) :=
    { toFun := fun g => ⟨ext g, by
        rw [MulAction.mem_stabilizer_iff]
        change ((ext g).val e,(ext g).val f) = (e,f)
        apply Prod.ext
        · have h := happ g ⟨e,subset_span (by simp)⟩ 0
          simpa only [ZeroMemClass.coe_zero,map_zero,add_zero] using h
        · have h := happ g ⟨f,subset_span (by simp)⟩ 0
          simpa only [ZeroMemClass.coe_zero,map_zero,add_zero] using h⟩
      map_one' := by apply Subtype.ext; exact map_one ext
      map_mul' g h := by apply Subtype.ext; exact map_mul ext g h }
  have hFc (g : polarIsometryGroup (B.restrict C)) (c : C) :
      (F g).val.val (c:W) = (g.val c:W) := by
    change (ext g).val (c:W) = (g.val c:W)
    have h := happ g 0 c
    simpa only [ZeroMemClass.coe_zero,zero_add] using h
  have hinj : Function.Injective F := by
    intro g h hgh
    apply Subtype.ext
    apply LinearEquiv.ext
    intro c
    apply Subtype.ext
    have hv := congrArg
      (fun x : MulAction.stabilizer (polarIsometryGroup B) (e,f) => x.val.val (c:W)) hgh
    rw [hFc,hFc] at hv
    exact hv
  have hsurj : Function.Surjective F := by
    intro g
    have hgpair := MulAction.mem_stabilizer_iff.mp g.property
    change (g.val.val e,g.val.val f) = (e,f) at hgpair
    have hg := polarIsometry_fix_pair_span B e f g.val
      (congrArg Prod.fst hgpair) (congrArg Prod.snd hgpair)
    refine ⟨orthogonalRestriction B P g.val hg,?_⟩
    apply Subtype.ext
    exact extension_orthogonalRestriction B hB P hPC g.val hg
  let E := MulEquiv.ofBijective F ⟨hinj,hsurj⟩
  have hinverse (g : MulAction.stabilizer (polarIsometryGroup B) (e,f))
      (p : P) (c : C) :
      g.val.val ((p:W)+(c:W)) = (p:W)+((E.symm g).val c:W) := by
    have h := happ (E.symm g) p c
    change (E (E.symm g)).val.val ((p:W)+(c:W)) = _ at h
    simpa only [E.apply_symm_apply] using h
  have hfe : B f e = 1 := (alternating_pairing_symm B hB f e).trans hef
  have hi : LinearIndependent K ![e,f] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hb : b = 0 := by
      have h := congrArg (B e) hab
      simpa [hB.self_eq_zero,hef] using h
    have ha : a = 0 := by
      have h := congrArg (B f) hab
      simpa [hB.self_eq_zero,hfe] using h
    exact ⟨ha,hb⟩
  have hPdim : finrank K P = 2 := by
    have h := finrank_span_eq_card hi
    rw [Matrix.range_cons_cons_empty] at h
    exact h
  have hdim := Submodule.finrank_add_eq_of_isCompl hPC
  refine ⟨E,happ,hinverse,hCN,?_⟩
  rw [hPdim] at hdim
  omega

/-- Cardinal equality for the stabilizer and full true-complement group.
No finite-field assumption or transitivity/count certificate is needed. -/
theorem symplecticPair_stabilizer_card [FiniteDimensional K W]
    (B : LinearMap.BilinForm K W) (hB : B.IsAlt) (hN : B.Nondegenerate)
    (e f : W) (hef : B e f = 1) :
    Nat.card (MulAction.stabilizer (polarIsometryGroup B) (e,f)) =
      Nat.card (polarIsometryGroup
        (B.restrict (B.orthogonal (span K ({e,f} : Set W))))) := by
  obtain ⟨E,_,_,_,_⟩ := symplecticPair_stabilizer_equiv B hB hN e f hef
  exact (Nat.card_congr E.toEquiv).symm

end LocalDensityMass.Quadratic
