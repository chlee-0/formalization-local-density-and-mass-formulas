import LocalDensityMass.Geometry.Components.OddComponents.TwistCoactionCoassoc

/-! The action G ×_A P → P on the descended twist in `lem:auxiliary-plane-twist`,
where P = Spec (latticeTwistDescendedRing D L t m τ).

Let O be the coordinate ring of an affine A-group G, B = TwistRing τ, S the descended
ring and φ : S → O ⊗[A] S the descended coaction (O flat).
* `affineTensorIso` identifies Spec (R ⊗[A] S) with the cartesian product in the Over
 category, with both projections (`affineTensorIso_fst`, `affineTensorIso_snd`); a pair of
 T-points is the T-point given by the tensor lift (`lift_comp_affineTensorIso_inv`).
* `twistAction : G ⊗ P ⟶ P` is the morphism of the coaction φ.
* Action laws on every affine test object T: `lift 1 p ≫ a = p` (`one_twistAction`) and
 `lift (g * h) p ≫ a = lift g (lift h p ≫ a) ≫ a` (`mul_twistAction`), from the counit and
 coassociativity laws of φ.
* `twistLeftAction : G ⊗ G_B ⟶ G_B` is the morphism of the base-changed coaction c. It fixes the
 B-coordinate (`twistLeftAction_includeLeft`) and multiplies the O-coordinate on the left
 (`twistLeftAction_includeRight`).
* The same inclusion S ⊂ B ⊗[A] O gives G_B → P, and this map is G-equivariant
 (`twistAction_equivariant`).
Source instance: at a terminal stage hm, for the same integral-model stage and the same integral
lift R (`twistAction_laws`). The laws hold on affine test objects T. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory

section Tensor
variable {A : Type u} [CommRing A]

/-- Spec of a tensor product is the cartesian product in the Over category. -/
def affineTensorIso (R S : Type u) [CommRing R] [Algebra A R] [CommRing S] [Algebra A S] :
    affine (A := A) (R ⊗[A] S) ≅ affine (A := A) R ⊗ affine (A := A) S :=
  (Over.isoMk (pullbackSpecIso A R S) (by
    change (pullbackSpecIso A R S).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (R ⊗[A] S))) =
      CategoryTheory.Limits.pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A R))
    apply (cancel_epi (pullbackSpecIso A R S).inv).mp
    rw [Iso.inv_hom_id_assoc, ← Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    rfl)).symm

theorem affineTensorIso_fst (R S : Type u) [CommRing R] [Algebra A R] [CommRing S] [Algebra A S] :
    (affineTensorIso (A := A) R S).hom ≫ fst _ _ =
      affineMap (Algebra.TensorProduct.includeLeft : R →ₐ[A] R ⊗[A] S) := by
  apply Over.OverMorphism.ext
  exact pullbackSpecIso_inv_fst A R S

theorem affineTensorIso_snd (R S : Type u) [CommRing R] [Algebra A R] [CommRing S] [Algebra A S] :
    (affineTensorIso (A := A) R S).hom ≫ snd _ _ =
      affineMap (Algebra.TensorProduct.includeRight : S →ₐ[A] R ⊗[A] S) := by
  apply Over.OverMorphism.ext
  exact pullbackSpecIso_inv_snd A R S

/-- Composing a T-point with Spec of an algebra map. -/
theorem coordinates_comp_affineMap {T U R : Type u} [CommRing T] [Algebra A T] [CommRing U]
    [Algebra A U] [CommRing R] [Algebra A R] (x : affine (A := A) T ⟶ affine (A := A) U)
    (f : R →ₐ[A] U) : coordinates R (x ≫ affineMap f) = (coordinates U x).comp f := by
  conv_lhs => rw [← affineMap_coordinates U x]
  rw [← affineMap_comp, coordinates_affineMap]

/-- A pair of T-points is the T-point given by the tensor lift of their coordinates. -/
theorem lift_comp_affineTensorIso_inv {T R S : Type u} [CommRing T] [Algebra A T]
    [CommRing R] [Algebra A R] [CommRing S] [Algebra A S]
    (x : affine (A := A) T ⟶ affine (A := A) R) (y : affine (A := A) T ⟶ affine (A := A) S) :
    lift x y ≫ (affineTensorIso R S).inv =
      affineMap (Algebra.TensorProduct.lift (coordinates R x) (coordinates S y)
        (fun _ _ => Commute.all _ _)) := by
  rw [Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, affineTensorIso_fst, ← affineMap_comp,
      Algebra.TensorProduct.lift_comp_includeLeft, affineMap_coordinates]
  · rw [lift_snd, Category.assoc, affineTensorIso_snd, ← affineMap_comp,
      Algebra.TensorProduct.lift_comp_includeRight', affineMap_coordinates]

variable {X Y Z W T : Type u} [CommRing X] [Algebra A X] [CommRing Y] [Algebra A Y]
  [CommRing Z] [Algebra A Z] [CommRing W] [Algebra A W] [CommRing T] [Algebra A T]

theorem tensorLift_comp_left (f : X →ₐ[A] T) (g : Y →ₐ[A] X) (h : Z →ₐ[A] T) (z : Y ⊗[A] Z) :
    Algebra.TensorProduct.lift (f.comp g) h (fun _ _ => Commute.all _ _) z =
      Algebra.TensorProduct.lift f h (fun _ _ => Commute.all _ _)
        (Algebra.TensorProduct.map g (AlgHom.id A Z) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tensorLift_comp_right (f : X →ₐ[A] T) (h : Z →ₐ[A] T) (g : Y →ₐ[A] Z) (z : X ⊗[A] Y) :
    Algebra.TensorProduct.lift f (h.comp g) (fun _ _ => Commute.all _ _) z =
      Algebra.TensorProduct.lift f h (fun _ _ => Commute.all _ _)
        (Algebra.TensorProduct.map (AlgHom.id A X) g z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tensorLift_lift_left (f : X →ₐ[A] T) (g : Y →ₐ[A] T) (h : Z →ₐ[A] T)
    (w : (X ⊗[A] Y) ⊗[A] Z) :
    Algebra.TensorProduct.lift (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)) h
        (fun _ _ => Commute.all _ _) w =
      Algebra.TensorProduct.lift f (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _))
        (fun _ _ => Commute.all _ _) (Algebra.TensorProduct.assoc A A A X Y Z w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x c =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | tmul a b =>
      simp only [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.assoc_tmul, mul_assoc]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

section LeftAction
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)] (r : affine (A := A) A ⟶ affine (A := A) O) (τ : A)

/-- The counit factorization of a tensor lift with the identity coordinates. -/
theorem tensorLift_counit {T : Type u} [CommRing T] [Algebra A T]
    (c : twistDescendedRing O r τ →ₐ[A] T) :
    Algebra.TensorProduct.lift ((Algebra.ofId A T).comp (counit (A := A) O)) c
        (fun _ _ => Commute.all _ _) = c.comp (descendedCounitMap O r τ) := by
  apply Algebra.TensorProduct.ext'
  intro a s
  simp only [AlgHom.comp_apply, descendedCounitMap, Algebra.TensorProduct.lift_tmul,
    AlgHom.coe_comp, Function.comp_apply, Algebra.ofId_apply, AlgHom.id_apply, map_mul,
    AlgHom.commutes]

/-- The left action G ⊗ G_B ⟶ G_B of the base-changed coaction. -/
def twistLeftAction : affine (A := A) O ⊗ affine (A := A) (TwistRing τ ⊗[A] O) ⟶
    affine (A := A) (TwistRing τ ⊗[A] O) :=
  (affineTensorIso O (TwistRing τ ⊗[A] O)).inv ≫ affineMap (twistLeftCoaction O τ)

theorem coordinates_lift_twistLeftAction {T : Type u} [CommRing T] [Algebra A T]
    (g : affine (A := A) T ⟶ affine (A := A) O)
    (q : affine (A := A) T ⟶ affine (A := A) (TwistRing τ ⊗[A] O)) :
    coordinates (TwistRing τ ⊗[A] O) (lift g q ≫ twistLeftAction O τ) =
      (Algebra.TensorProduct.lift (coordinates O g) (coordinates (TwistRing τ ⊗[A] O) q)
        (fun _ _ => Commute.all _ _)).comp (twistLeftCoaction O τ) := by
  rw [twistLeftAction, ← Category.assoc, lift_comp_affineTensorIso_inv, ← affineMap_comp,
    coordinates_affineMap]

/-- The left action fixes the B-coordinate. -/
theorem twistLeftAction_includeLeft {T : Type u} [CommRing T] [Algebra A T]
    (g : affine (A := A) T ⟶ affine (A := A) O)
    (q : affine (A := A) T ⟶ affine (A := A) (TwistRing τ ⊗[A] O)) :
    (lift g q ≫ twistLeftAction O τ) ≫
        affineMap (Algebra.TensorProduct.includeLeft : TwistRing τ →ₐ[A] TwistRing τ ⊗[A] O) =
      q ≫ affineMap (Algebra.TensorProduct.includeLeft : TwistRing τ →ₐ[A] TwistRing τ ⊗[A] O) := by
  apply (coordinatesEquiv (A := A) (TwistRing τ) (T := T)).injective
  change coordinates _ _ = coordinates _ _
  rw [coordinates_comp_affineMap, coordinates_comp_affineMap, coordinates_lift_twistLeftAction]
  apply AlgHom.ext
  intro b
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, twistLeftCoaction_tmul,
    map_one, mul_one, Algebra.TensorProduct.lift_tmul, one_mul]

/-- The left action multiplies the O-coordinate on the left. -/
theorem twistLeftAction_includeRight {T : Type u} [CommRing T] [Algebra A T]
    (g : affine (A := A) T ⟶ affine (A := A) O)
    (q : affine (A := A) T ⟶ affine (A := A) (TwistRing τ ⊗[A] O)) :
    (lift g q ≫ twistLeftAction O τ) ≫
        affineMap (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O) =
      g * (q ≫ affineMap (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O)) := by
  apply (coordinatesEquiv (A := A) O (T := T)).injective
  change coordinates _ _ = coordinates _ _
  rw [coordinates_comp_affineMap, coordinates_lift_twistLeftAction, coordinates_mul,
    coordinates_comp_affineMap]
  apply AlgHom.ext
  intro f
  have hc : twistLeftCoaction O τ (Algebra.TensorProduct.includeRight f) =
      Algebra.TensorProduct.map (AlgHom.id A O)
        (Algebra.TensorProduct.includeRight : O →ₐ[A] TwistRing τ ⊗[A] O)
        (comultiplication (A := A) O f) := by
    rw [Algebra.TensorProduct.includeRight_apply, twistLeftCoaction_tmul,
      ← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def, one_mul]
    all_goals rfl
  simp only [AlgHom.comp_apply]
  rw [hc, ← tensorLift_comp_right]

end LeftAction

section Action
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)] (r : affine (A := A) A ⟶ affine (A := A) O) (τ : A)
  [Module.Flat A O]


/-- The action morphism G ⊗ P ⟶ P of the descended coaction. -/
def twistAction : affine (A := A) O ⊗ affine (A := A) (twistDescendedRing O r τ) ⟶
    affine (A := A) (twistDescendedRing O r τ) :=
  (affineTensorIso O (twistDescendedRing O r τ)).inv ≫ affineMap (twistDescendedCoaction O r τ)

/-- Coordinates of g • p on T-points. -/
theorem coordinates_lift_twistAction {T : Type u} [CommRing T] [Algebra A T]
    (g : affine (A := A) T ⟶ affine (A := A) O)
    (p : affine (A := A) T ⟶ affine (A := A) (twistDescendedRing O r τ)) :
    coordinates (twistDescendedRing O r τ) (lift g p ≫ twistAction O r τ) =
      (Algebra.TensorProduct.lift (coordinates O g) (coordinates (twistDescendedRing O r τ) p)
        (fun _ _ => Commute.all _ _)).comp (twistDescendedCoaction O r τ) := by
  rw [twistAction, ← Category.assoc, lift_comp_affineTensorIso_inv, ← affineMap_comp,
    coordinates_affineMap]

/-- **Unit law** on every affine test object. -/
theorem one_twistAction {T : Type u} [CommRing T] [Algebra A T]
    (p : affine (A := A) T ⟶ affine (A := A) (twistDescendedRing O r τ)) :
    lift (1 : affine (A := A) T ⟶ affine (A := A) O) p ≫ twistAction O r τ = p := by
  apply (coordinatesEquiv (A := A) (twistDescendedRing O r τ) (T := T)).injective
  change coordinates _ _ = coordinates _ _
  rw [coordinates_lift_twistAction, coordinates_one, tensorLift_counit, AlgHom.comp_assoc,
    descendedCounitMap_comp_coaction, AlgHom.comp_id]

/-- **Multiplication law** on every affine test object. -/
theorem mul_twistAction {T : Type u} [CommRing T] [Algebra A T]
    (g h : affine (A := A) T ⟶ affine (A := A) O)
    (p : affine (A := A) T ⟶ affine (A := A) (twistDescendedRing O r τ)) :
    lift (g * h) p ≫ twistAction O r τ =
      lift g (lift h p ≫ twistAction O r τ) ≫ twistAction O r τ := by
  apply (coordinatesEquiv (A := A) (twistDescendedRing O r τ) (T := T)).injective
  change coordinates _ _ = coordinates _ _
  simp only [coordinates_lift_twistAction, coordinates_mul]
  apply AlgHom.ext
  intro s
  have hco := congrArg (fun ψ : twistDescendedRing O r τ →ₐ[A]
      O ⊗[A] (O ⊗[A] twistDescendedRing O r τ) => ψ s) (twistDescendedCoaction_coassoc O r τ)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hco ⊢
  rw [tensorLift_comp_left, tensorLift_lift_left, tensorLift_comp_right, hco]

/-- **Equivariance.** The same inclusion S ⊂ B ⊗[A] O gives G_B → P, and it is G-equivariant. -/
theorem twistAction_equivariant {T : Type u} [CommRing T] [Algebra A T]
    (g : affine (A := A) T ⟶ affine (A := A) O)
    (q : affine (A := A) T ⟶ affine (A := A) (TwistRing τ ⊗[A] O)) :
    lift g (q ≫ affineMap (twistDescendedRing O r τ).val) ≫ twistAction O r τ =
      (lift g q ≫ twistLeftAction O τ) ≫ affineMap (twistDescendedRing O r τ).val := by
  apply (coordinatesEquiv (A := A) (twistDescendedRing O r τ) (T := T)).injective
  change coordinates _ _ = coordinates _ _
  rw [coordinates_lift_twistAction, coordinates_comp_affineMap, coordinates_comp_affineMap,
    coordinates_lift_twistLeftAction]
  apply AlgHom.ext
  intro s
  simp only [AlgHom.comp_apply]
  rw [tensorLift_comp_right]
  change _ = Algebra.TensorProduct.lift (coordinates O g) (coordinates (TwistRing τ ⊗[A] O) q)
    (fun _ _ => Commute.all _ _) (twistLeftCoaction O τ (s : TwistRing τ ⊗[A] O))
  rw [← twistDescendedInclusion_coaction]
  all_goals rfl

end Action

section Source
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

/-- At a terminal stage hm, the action morphism on the same descended twist P satisfies the unit
and multiplication laws on every affine test object. -/
theorem twistAction_laws
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI := (multiHyperbolicSum D L t).geometricDilatationStage_smooth_of_initial_le D m hm
    (∀ (T : Type u) [CommRing T] [Algebra A T]
        (p : affine (A := A) T ⟶ affine (A := A) (latticeTwistDescendedRing D L t m τ)),
        lift (1 : affine (A := A) T ⟶
            affine (A := A) ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier) p ≫
          twistAction _ (twistInvolutionIntegralLift D L t m) τ = p) ∧
      (∀ (T : Type u) [CommRing T] [Algebra A T]
        (g h : affine (A := A) T ⟶
          affine (A := A) ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier)
        (p : affine (A := A) T ⟶ affine (A := A) (latticeTwistDescendedRing D L t m τ)),
        lift (g * h) p ≫ twistAction _ (twistInvolutionIntegralLift D L t m) τ =
          lift g (lift h p ≫ twistAction _ (twistInvolutionIntegralLift D L t m) τ) ≫
            twistAction _ (twistInvolutionIntegralLift D L t m) τ) := by
  letI := (multiHyperbolicSum D L t).geometricDilatationStage_smooth_of_initial_le D m hm
  exact ⟨fun T _ _ p => one_twistAction _ _ τ p, fun T _ _ g h p => mul_twistAction _ _ τ g h p⟩

end Source

end LocalDensityMass.BasedLattice
