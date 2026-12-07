import LocalDensityMass.Foundations.HopfAlgebras.AffineGroupCoalgebra
import LocalDensityMass.Foundations.FlatDescent.TensorSubalgebraIntersection
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic

/-! Whole Hopf laws reflected through a subalgebra inclusion.
Extracted verbatim from RightInvariantAffineHopf. All old statements retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineHopfSubalgebra
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
  [GrpObj (AffineEtaleReduction.affine (A := k) A)]
variable (B : Subalgebra k A) (δ : B →ₐ[k] B ⊗[k] B) (ε : B →ₐ[k] k) (S : B →ₐ[k] B)
  (hδ : (Algebra.TensorProduct.map B.val B.val).comp δ =
    (AffineEtaleReduction.comultiplication (A := k) A).comp B.val)
  (hε : ε = (AffineEtaleReduction.counit (A := k) A).comp B.val)
  (hS : B.val.comp S = (AffineEtaleReduction.coinverse (A := k) A).comp B.val)

include hδ in
/-- Reflect an entire product operation through the literal coordinate inclusion. -/
theorem operation_square (f g : B →ₐ[k] B) (fA gA : A →ₐ[k] A)
    (hf : B.val.comp f = fA.comp B.val) (hg : B.val.comp g = gA.comp B.val) :
    B.val.comp ((Algebra.TensorProduct.productMap f g).comp δ) =
      ((Algebra.TensorProduct.productMap fA gA).comp
        (AffineEtaleReduction.comultiplication (A := k) A)).comp B.val := by
  rw [← AlgHom.comp_assoc, ComponentAlgebra.productMap_postcompose, hf, hg,
    ComponentAffine.productMap_map, AlgHom.comp_assoc, hδ, ← AlgHom.comp_assoc]

include hε in
theorem unit_square : B.val.comp (ComponentAlgebra.pointOne (T := B) ε) =
    (ComponentAlgebra.pointOne (T := A) (AffineEtaleReduction.counit (A := k) A)).comp B.val := by
  ext b
  simp only [ComponentAlgebra.pointOne, AlgHom.comp_apply, hε]
  exact B.val.commutes _

include hδ hε in
/-- Entire left counit, including every nilpotent coordinate. -/
theorem counit_left :
    (Algebra.TensorProduct.productMap (ComponentAlgebra.pointOne (T := B) ε)
      (AlgHom.id k B)).comp δ = AlgHom.id k B := by
  have ha : (Algebra.TensorProduct.productMap
      (ComponentAlgebra.pointOne (T := A) (AffineEtaleReduction.counit (A := k) A))
      (AlgHom.id k A)).comp (AffineEtaleReduction.comultiplication (A := k) A) = AlgHom.id k A := by
    have h := AffineEtaleReduction.coordinates_mul A
      (1 : AffineEtaleReduction.affine (A := k) A ⟶ AffineEtaleReduction.affine (A := k) A) (𝟙 _)
    rw [one_mul, AffineGroupCoalgebra.coordinates_id, AffineEtaleReduction.coordinates_one] at h
    exact h.symm
  have he := operation_square B δ hδ _ _ _ _ (unit_square B ε hε)
    (by rw [AlgHom.comp_id, AlgHom.id_comp])
  rw [ha, AlgHom.id_comp] at he
  apply AlgHom.ext
  intro b
  exact Subtype.val_injective (congrArg (fun f => f b) he)

include hδ hε in
/-- Entire right counit for the same coproduct. -/
theorem counit_right :
    (Algebra.TensorProduct.productMap (AlgHom.id k B)
      (ComponentAlgebra.pointOne (T := B) ε)).comp δ = AlgHom.id k B := by
  have he := operation_square B δ hδ _ _ _ _
    (show B.val.comp (AlgHom.id k B) = (AlgHom.id k A).comp B.val by rw [AlgHom.comp_id, AlgHom.id_comp])
    (unit_square B ε hε)
  change B.val.comp _ = ((Algebra.TensorProduct.productMap (AlgHom.id k A)
    ((Algebra.ofId k A).comp (AffineEtaleReduction.counit (A := k) A))).comp
      (AffineEtaleReduction.comultiplication (A := k) A)).comp B.val at he
  rw [AffineGroupCoalgebra.right_counit, AlgHom.id_comp] at he
  apply AlgHom.ext
  intro b
  exact Subtype.val_injective (congrArg (fun f => f b) he)

include hδ hε hS in
/-- Entire left antipode cancellation. -/
theorem antipode_left :
    (Algebra.TensorProduct.productMap S (AlgHom.id k B)).comp δ =
      ComponentAlgebra.pointOne (T := B) ε := by
  have ha : (Algebra.TensorProduct.productMap (AffineEtaleReduction.coinverse (A := k) A)
      (AlgHom.id k A)).comp (AffineEtaleReduction.comultiplication (A := k) A) =
      ComponentAlgebra.pointOne (T := A) (AffineEtaleReduction.counit (A := k) A) := by
    have h := AffineEtaleReduction.coordinates_mul A (𝟙 _)⁻¹
      (𝟙 (AffineEtaleReduction.affine (A := k) A))
    rw [inv_mul_cancel, AffineEtaleReduction.coordinates_one, AffineGroupCoalgebra.coordinates_id] at h
    exact h.symm
  have he := operation_square B δ hδ _ _ _ _ hS
    (by rw [AlgHom.comp_id, AlgHom.id_comp])
  rw [ha, ← unit_square B ε hε] at he
  apply AlgHom.ext
  intro b
  exact Subtype.val_injective (congrArg (fun f => f b) he)

include hδ hε hS in
/-- Entire right antipode cancellation. -/
theorem antipode_right :
    (Algebra.TensorProduct.productMap (AlgHom.id k B) S).comp δ =
      ComponentAlgebra.pointOne (T := B) ε := by
  have ha : (Algebra.TensorProduct.productMap (AlgHom.id k A)
      (AffineEtaleReduction.coinverse (A := k) A)).comp
      (AffineEtaleReduction.comultiplication (A := k) A) =
      ComponentAlgebra.pointOne (T := A) (AffineEtaleReduction.counit (A := k) A) := by
    have h := AffineEtaleReduction.coordinates_mul A
      (𝟙 (AffineEtaleReduction.affine (A := k) A)) (𝟙 _)⁻¹
    rw [mul_inv_cancel, AffineEtaleReduction.coordinates_one, AffineGroupCoalgebra.coordinates_id] at h
    exact h.symm
  have he := operation_square B δ hδ _ _ _ _
    (show B.val.comp (AlgHom.id k B) = (AlgHom.id k A).comp B.val by rw [AlgHom.comp_id, AlgHom.id_comp]) hS
  rw [ha, ← unit_square B ε hε] at he
  apply AlgHom.ext
  intro b
  exact Subtype.val_injective (congrArg (fun f => f b) he)

omit [GrpObj (AffineEtaleReduction.affine (A := k) A)] in
/-- Triple inclusion is injective, using only linear retractions. -/
theorem triple_injective : Function.Injective
    (Algebra.TensorProduct.map (Algebra.TensorProduct.map B.val B.val) B.val) := by
  let r : (A ⊗[k] A) ⊗[k] A →ₗ[k] (B ⊗[k] B) ⊗[k] B :=
    TensorProduct.map (TensorProduct.map (TensorSubalgebraIntersection.retraction B)
      (TensorSubalgebraIntersection.retraction B)) (TensorSubalgebraIntersection.retraction B)
  let i : (B ⊗[k] B) ⊗[k] B →ₗ[k] (A ⊗[k] A) ⊗[k] A :=
    (Algebra.TensorProduct.map (Algebra.TensorProduct.map B.val B.val) B.val).toLinearMap
  have hr : Function.LeftInverse r i := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact (congrArg r i.map_zero).trans r.map_zero
    | add x y hx hy =>
      change r (i (x+y)) = x+y
      exact (congrArg r (i.map_add' x y)).trans
        ((r.map_add' (i x) (i y)).trans (congrArg₂ (· + ·) hx hy))
    | tmul z b =>
      have hz : TensorProduct.map (TensorSubalgebraIntersection.retraction B)
          (TensorSubalgebraIntersection.retraction B)
          (Algebra.TensorProduct.map B.val B.val z) = z := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul c d =>
          change TensorSubalgebraIntersection.retraction B c.val ⊗ₜ[k]
            TensorSubalgebraIntersection.retraction B d.val = c ⊗ₜ[k] d
          rw [TensorSubalgebraIntersection.retraction_apply, TensorSubalgebraIntersection.retraction_apply]
      change TensorProduct.map (TensorSubalgebraIntersection.retraction B)
        (TensorSubalgebraIntersection.retraction B) (Algebra.TensorProduct.map B.val B.val z) ⊗ₜ[k]
        TensorSubalgebraIntersection.retraction B b.val = z ⊗ₜ[k] b
      rw [hz, TensorSubalgebraIntersection.retraction_apply]
  exact hr.injective

include hδ in
theorem iterate_left_square (w : B ⊗[k] B) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.map B.val B.val) B.val
      (Algebra.TensorProduct.map δ (AlgHom.id k B) w) =
    Algebra.TensorProduct.map (AffineEtaleReduction.comultiplication (A := k) A) (AlgHom.id k A)
      (Algebra.TensorProduct.map B.val B.val w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c =>
    change Algebra.TensorProduct.map B.val B.val (δ b) ⊗ₜ[k] c.val =
      AffineEtaleReduction.comultiplication (A := k) A b.val ⊗ₜ[k] c.val
    exact congrArg (fun z => z ⊗ₜ[k] c.val) (congrArg (fun f => f b) hδ)

include hδ in
theorem iterate_right_square (w : B ⊗[k] B) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.map B.val B.val) B.val
      ((Algebra.TensorProduct.assoc k k k B B B).symm
        (Algebra.TensorProduct.map (AlgHom.id k B) δ w)) =
    (Algebra.TensorProduct.assoc k k k A A A).symm
      (Algebra.TensorProduct.map (AlgHom.id k A) (AffineEtaleReduction.comultiplication (A := k) A)
        (Algebra.TensorProduct.map B.val B.val w)) := by
  have hn (b : B) (z : B ⊗[k] B) :
      Algebra.TensorProduct.map (Algebra.TensorProduct.map B.val B.val) B.val
        ((Algebra.TensorProduct.assoc k k k B B B).symm (b ⊗ₜ[k] z)) =
      (Algebra.TensorProduct.assoc k k k A A A).symm
        (b.val ⊗ₜ[k] Algebra.TensorProduct.map B.val B.val z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul c d => rfl
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c =>
    change Algebra.TensorProduct.map (Algebra.TensorProduct.map B.val B.val) B.val
      ((Algebra.TensorProduct.assoc k k k B B B).symm (b ⊗ₜ[k] δ c)) = _
    rw [hn, show Algebra.TensorProduct.map B.val B.val (δ c) =
      AffineEtaleReduction.comultiplication (A := k) A c.val from congrArg (fun f => f c) hδ]
    rfl

include hδ in
/-- Full coassociativity, including the literal tensor associator. -/
theorem coassociativity :
    (Algebra.TensorProduct.map δ (AlgHom.id k B)).comp δ =
      (Algebra.TensorProduct.assoc k k k B B B).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k B) δ).comp δ) := by
  apply AlgHom.ext
  intro b
  apply triple_injective B
  change Algebra.TensorProduct.map (Algebra.TensorProduct.map B.val B.val) B.val
      (Algebra.TensorProduct.map δ (AlgHom.id k B) (δ b)) =
    Algebra.TensorProduct.map (Algebra.TensorProduct.map B.val B.val) B.val
      ((Algebra.TensorProduct.assoc k k k B B B).symm
        (Algebra.TensorProduct.map (AlgHom.id k B) δ (δ b)))
  rw [iterate_left_square B δ hδ, iterate_right_square B δ hδ]
  rw [show Algebra.TensorProduct.map B.val B.val (δ b) =
    AffineEtaleReduction.comultiplication (A := k) A b.val from congrArg (fun f => f b) hδ]
  exact congrArg (fun f => f b.val) (AffineGroupCoalgebra.coassociativity (k := k) A)

end LocalDensityMass.AffineHopfSubalgebra
