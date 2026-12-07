import LocalDensityMass.Geometry.Residual.SymplecticTransvections

/-! Orthogonal-complement extension and restriction on the same
bilinear isometry groups. All complementary-space hypotheses are explicit. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {K W : Type*} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  (B : LinearMap.BilinForm K W) (hB : B.IsAlt)
  (P C : Submodule K W) (hPC : IsCompl P C)
  (horth : ∀ (p : P) (c : C), B p c = 0)

/-- Extend a true complement automorphism by identity using direct-sum coordinates. -/
def complementExtension (g : C ≃ₗ[K] C) : W ≃ₗ[K] W :=
  (P.prodEquivOfIsCompl C hPC).symm.trans
    (((LinearEquiv.refl K P).prodCongr g).trans (P.prodEquivOfIsCompl C hPC))

omit [CharP K 2] in
@[simp] theorem complementExtension_sum (g : C ≃ₗ[K] C) (p : P) (c : C) :
    complementExtension P C hPC g ((p : W) + c) = (p : W) + g c := by
  change (P.prodEquivOfIsCompl C hPC)
    (((LinearEquiv.refl K P).prodCongr g)
      ((P.prodEquivOfIsCompl C hPC).symm ((P.prodEquivOfIsCompl C hPC) (p,c)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

include hB horth in
/-- Bilinear preservation of extension, including both cross terms. -/
theorem complementExtension_preserves (g : polarIsometryGroup (B.restrict C)) (x y : W) :
    B (complementExtension P C hPC g.val x) (complementExtension P C hPC g.val y) = B x y := by
  obtain ⟨⟨p,c⟩,rfl⟩ := (P.prodEquivOfIsCompl C hPC).surjective x
  obtain ⟨⟨q,d⟩,rfl⟩ := (P.prodEquivOfIsCompl C hPC).surjective y
  change B (complementExtension P C hPC g.val ((p:W)+c))
    (complementExtension P C hPC g.val ((q:W)+d)) = B ((p:W)+c) ((q:W)+d)
  rw [complementExtension_sum,complementExtension_sum]
  have hrev (u : C) (v : P) : B u v = 0 :=
    (alternating_pairing_symm B hB u v).trans (horth v u)
  have hg := g.property c d
  change B (g.val c : W) (g.val d : W) = B (c:W) (d:W) at hg
  simp only [map_add,LinearMap.add_apply,horth,hrev,hg,add_zero,zero_add]

/-- A genuine homomorphism, not a supplied extension certificate. -/
def complementExtensionHom : polarIsometryGroup (B.restrict C) →* polarIsometryGroup B where
  toFun g := ⟨complementExtension P C hPC g.val,complementExtension_preserves B hB P C hPC horth g⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨⟨p,c⟩,rfl⟩ := (P.prodEquivOfIsCompl C hPC).surjective x
    exact complementExtension_sum P C hPC 1 p c
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨⟨p,c⟩,rfl⟩ := (P.prodEquivOfIsCompl C hPC).surjective x
    change complementExtension P C hPC (g*h).val ((p:W)+c) =
      complementExtension P C hPC g.val (complementExtension P C hPC h.val ((p:W)+c))
    rw [complementExtension_sum,complementExtension_sum,complementExtension_sum]
    rfl

/-- Every complement generator extends to the generator. -/
theorem complementExtensionHom_transvection (v : C) (c : K) :
    complementExtensionHom B hB P C hPC horth
      (polarTransvection (B.restrict C) (fun x => hB.self_eq_zero x.val) v c) =
      polarTransvection B hB v.val c := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  obtain ⟨⟨p,u⟩,rfl⟩ := (P.prodEquivOfIsCompl C hPC).surjective x
  change complementExtension P C hPC
    (polarTransvection (B.restrict C) (fun x => hB.self_eq_zero x.val) v c).val ((p:W)+u) =
    (polarTransvection B hB v.val c).val ((p:W)+u)
  rw [complementExtension_sum,polarTransvection_apply]
  have hu := polarTransvection_apply (B.restrict C) (fun x => hB.self_eq_zero x.val) v u c
  calc
    _ = (p:W)+((u:W)+(c*B u v)•(v:W)) :=
      congrArg (fun t : C => (p:W)+(t:W)) hu
    _ = _ := by simp only [map_add,LinearMap.add_apply,horth,zero_add,add_assoc]

/-- The entire generated complement subgroup extends into the one. -/
theorem complementExtensionHom_closure :
    transvectionSubgroup (B.restrict C) (fun x => hB.self_eq_zero x.val) ≤
      (transvectionSubgroup B hB).comap (complementExtensionHom B hB P C hPC horth) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨v,c⟩,rfl⟩
  change complementExtensionHom B hB P C hPC horth
    (polarTransvection (B.restrict C) (fun x => hB.self_eq_zero x.val) v c) ∈ transvectionSubgroup B hB
  rw [complementExtensionHom_transvection]
  exact polarTransvection_mem B hB v.val c

omit [CharP K 2] in
/-- Fixing the whole first summand preserves its orthogonal complement. -/
theorem orthogonal_mem_of_fix (g : polarIsometryGroup B)
    (hg : ∀ p : P, g.val p = (p:W)) (x : B.orthogonal P) :
    g.val x ∈ B.orthogonal P := by
  intro p hp
  have h := g.property p x
  rw [hg ⟨p,hp⟩] at h
  exact h.trans (x.property p hp)

/-- Restriction retains the old map and old inverse on every vector. -/
def orthogonalRestriction (g : polarIsometryGroup B)
    (hg : ∀ p : P, g.val p = (p:W)) : polarIsometryGroup (B.restrict (B.orthogonal P)) := by
  have hinv : ∀ p : P, g.val.symm p = (p:W) := by
    intro p
    exact g.val.symm_apply_eq.mpr (hg p).symm
  let f : B.orthogonal P →ₗ[K] B.orthogonal P :=
    { toFun x := ⟨g.val x,orthogonal_mem_of_fix B P g hg x⟩
      map_add' x y := Subtype.ext (map_add g.val (x:W) (y:W))
      map_smul' a x := Subtype.ext (map_smul g.val a (x:W)) }
  let e : B.orthogonal P ≃ₗ[K] B.orthogonal P :=
    { toLinearMap := f
      invFun x := ⟨g.val.symm x,orthogonal_mem_of_fix B P g⁻¹ hinv x⟩
      left_inv x := Subtype.ext (g.val.symm_apply_apply x)
      right_inv x := Subtype.ext (g.val.apply_symm_apply x) }
  exact ⟨e,fun x y => g.property x y⟩

/-- On complementary summands, the entire old isometry is recovered. -/
theorem extension_orthogonalRestriction (hcompl : IsCompl P (B.orthogonal P))
    (g : polarIsometryGroup B) (hg : ∀ p : P, g.val p = (p:W)) :
    complementExtensionHom B hB P (B.orthogonal P) hcompl
      (fun p c => c.property p p.property) (orthogonalRestriction B P g hg) = g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  obtain ⟨⟨p,c⟩,rfl⟩ := (P.prodEquivOfIsCompl (B.orthogonal P) hcompl).surjective x
  change complementExtension P (B.orthogonal P) hcompl
    (orthogonalRestriction B P g hg).val ((p:W)+c) = g.val ((p:W)+c)
  rw [complementExtension_sum,map_add,hg]
  rfl

end LocalDensityMass.Quadratic
