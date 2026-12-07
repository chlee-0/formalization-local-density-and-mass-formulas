import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.RetainedSubgroupOrbitDescent
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelQuotientGeometry
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveConeCoherence
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-! The action laws on the retained orbit of a whole subgroup. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  MonoidalCategory CartesianMonoidalCategory TauCeti TauCeti.Comodule
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedSubgroupOrbitAction

open AffineEtaleReduction RetainedSubgroupOrbitDescent DualWeightChartPullback
open RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory

universe u

section Abstract

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {E S O : C} [MonObj E] [MonObj S]
  (q : E ⟶ O) (j : S ⟶ E) [IsMonHom j] (action : S ⊗ O ⟶ O)
  (htriangle : ∀ {T : C} (s : T ⟶ S) (e : T ⟶ E),
    lift s (e ≫ q) ≫ action = ((s ≫ j) * e) ≫ q)
  (hcover : ∀ {T : C} (x : T ⟶ O), Epi (pullback.snd q x))

include htriangle hcover in
private theorem action_one {T : C} (x : T ⟶ O) : lift (1 : T ⟶ S) x ≫ action = x := by
  let := hcover x
  apply (cancel_epi (pullback.snd q x)).mp
  rw [← Category.assoc, comp_lift, MonObj.comp_one, ← pullback.condition,
    htriangle, MonObj.one_comp, one_mul]

include htriangle hcover in
private theorem action_mul {T : C} (s t : T ⟶ S) (x : T ⟶ O) :
    lift (s * t) x ≫ action = lift s (lift t x ≫ action) ≫ action := by
  let := hcover x
  apply (cancel_epi (pullback.snd q x)).mp
  simp only [← Category.assoc, comp_lift, MonObj.comp_mul]
  rw [← pullback.condition, htriangle, htriangle, htriangle,
    MonObj.mul_comp (pullback.snd q x ≫ s) (pullback.snd q x ≫ t) j,
    Category.assoc, Category.assoc, mul_assoc]

end Abstract

section Tensor

variable {k Q H : Type u} [CommRing k] [CommRing Q] [CommRing H]
  [Algebra k Q] [HopfAlgebra k H]

local notation "S" => affine (A := k) Q
local notation "E" => affine (A := k) H
local notation "X" => affine (A := k) (Q ⊗[k] H)
private def leftMap : X ⟶ S :=
  affineMap (Algebra.TensorProduct.includeLeft : Q →ₐ[k] Q ⊗[k] H)
private def rightMap : X ⟶ E :=
  affineMap (Algebra.TensorProduct.includeRight : H →ₐ[k] Q ⊗[k] H)
local notation "l" => leftMap (k := k) (Q := Q) (H := H)
local notation "r" => rightMap (k := k) (Q := Q) (H := H)

local instance : MonObj (E) :=
  inferInstanceAs (MonObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

private theorem mixed_multiplication (j : H →ₐ[k] Q) :
    ((l ≫ affineMap j) * r) =
      affineMap ((Algebra.TensorProduct.map j (AlgHom.id k H)).comp
        (Bialgebra.comulAlgHom k H)) := by
  apply Over.OverMorphism.ext
  let e := pullbackSpecIso k H H
  let F := Algebra.TensorProduct.map j (AlgHom.id k H)
  have he : (lift (l ≫ affineMap j) r).left ≫ e.hom =
      Spec.map (CommRingCat.ofHom F.toRingHom) := by
    apply (cancel_mono e.inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply pullback.hom_ext
    · have hfst := pullbackSpecIso_inv_fst k H H
      change e.inv ≫ pullback.fst (E).hom (E).hom = _ at hfst
      rw [Category.assoc, hfst, ← Spec.map_comp]
      change (lift (l ≫ affineMap j) r ≫ fst _ _).left = _
      rw [lift_fst, leftMap, ← affineMap_comp]
      rfl
    · have hsnd := pullbackSpecIso_inv_snd k H H
      change e.inv ≫ pullback.snd (E).hom (E).hom = _ at hsnd
      rw [Category.assoc, hsnd, ← Spec.map_comp]
      change (lift (l ≫ affineMap j) r ≫ snd _ _).left = _
      rw [lift_snd]
      change Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : H →ₐ[k] Q ⊗[k] H).toRingHom) = _
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change (1 : Q) ⊗ₜ[k] x = F ((1 : H) ⊗ₜ[k] x)
      simp [F]
  change (lift (l ≫ affineMap j) r).left ≫ μ[(E)].left = _
  have hm : μ[(E)].left = e.hom ≫ Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom k H)) :=
    mul_spec_asOver_spec_left
  rw [hm, ← Category.assoc, he, ← Spec.map_comp]
  rfl

private def toTensor : (S) ⊗ (E) ⟶ X :=
  Over.homMk (pullbackSpecIso k Q H).hom (by
    change (pullbackSpecIso k Q H).hom ≫ (X).hom = ((S) ⊗ (E)).hom
    rw [← (l).w, ← Category.assoc]
    have hl := pullbackSpecIso_hom_fst k Q H
    change (pullbackSpecIso k Q H).hom ≫ (l).left = _ at hl
    rw [hl]
    rfl)

private theorem toTensor_fst : toTensor ≫ l = fst (S) (E) := by
  apply Over.OverMorphism.ext
  exact pullbackSpecIso_hom_fst k Q H

private theorem toTensor_snd : toTensor ≫ r = snd (S) (E) := by
  apply Over.OverMorphism.ext
  exact pullbackSpecIso_hom_snd k Q H

private abbrev reversedTarget {B : Scheme.{u}} (O P : Over B) : Over B :=
  Over.mk (pullback.snd O.hom P.hom ≫ P.hom)

private def swapToTarget {B : Scheme.{u}} (P O : Over B) :
    P ⊗ O ⟶ reversedTarget O P :=
  (β_ P O).hom ≫ Over.homMk (𝟙 _) (by
    change (𝟙 _) ≫ (pullback.snd O.hom P.hom ≫ P.hom) =
      pullback.fst O.hom P.hom ≫ O.hom
    rw [Category.id_comp, pullback.condition])

private theorem swap_fst {B : Scheme.{u}} (P O : Over B) :
    (swapToTarget P O).left ≫ pullback.fst O.hom P.hom = (snd P O).left := by
  change ((β_ P O).hom.left ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id]
  exact congrArg (fun f ↦ f.left) (braiding_hom_fst P O)

private theorem swap_snd {B : Scheme.{u}} (P O : Over B) :
    (swapToTarget P O).left ≫ pullback.snd O.hom P.hom = (fst P O).left := by
  change ((β_ P O).hom.left ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id]
  exact congrArg (fun f ↦ f.left) (braiding_hom_snd P O)

private theorem factor_on_lifts {O : Over (NaiveOrthogonal.Base (A := k))}
    (q : affine (A := k) H ⟶ O) (j : H →ₐ[k] Q)
    (p : X ⟶ reversedTarget O (S)) (d : reversedTarget O (S) ⟶ O)
    (hfst : p.left ≫ pullback.fst O.hom (S).hom = (r).left ≫ q.left)
    (hsnd : p.left ≫ pullback.snd O.hom (S).hom = (l).left)
    (hd : p ≫ d = affineMap ((Algebra.TensorProduct.map j (AlgHom.id k H)).comp
        (Bialgebra.comulAlgHom k H)) ≫ q)
    {T : Over (NaiveOrthogonal.Base (A := k))}
    (s : T ⟶ affine (A := k) Q) (e : T ⟶ affine (A := k) H) :
    lift s (e ≫ q) ≫ (swapToTarget (S) O ≫ d) = ((s ≫ affineMap j) * e) ≫ q := by
  let z : T ⟶ X := lift s e ≫ toTensor
  have zl : z ≫ l = s := by
    dsimp only [z]
    rw [Category.assoc, toTensor_fst, lift_fst]
  have zr : z ≫ r = e := by
    dsimp only [z]
    rw [Category.assoc, toTensor_snd, lift_snd]
  have hp : lift s (e ≫ q) ≫ swapToTarget (S) O = z ≫ p := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.comp_left, Category.assoc, swap_fst, hfst]
      have hr : z.left ≫ (r).left = e.left := congrArg (fun f ↦ f.left) zr
      rw [← Category.assoc, hr]
      exact congrArg (fun f ↦ f.left) (lift_snd s (e ≫ q))
    · simp only [Over.comp_left, Category.assoc, swap_snd, hsnd]
      simp only [← Over.comp_left, lift_fst, zl]
  rw [← Category.assoc, hp, Category.assoc, hd, ← mixed_multiplication,
    ← Category.assoc, MonObj.comp_mul, ← Category.assoc, zl, zr]

end Tensor

section CoordinateAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k]

attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

variable (G : FiniteTypeCommHopfAlgCat.{u, u} k) (J : HopfIdeal k G)
  {M : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k G M]
  (m : M) (hm : Module.IsUnimodular k m)

local notation "Q" => G ⧸ J.toIdeal
local notation "S" => affine (A := k) Q
local notation "E" => affine (A := k) G
local notation "O" => Over.mk (projectiveOrbitToSpec (H := G) m hm)

private def projection : (E) ⟶ O :=
  Over.homMk (toProjectiveOrbit (H := G) m hm)
    (toProjectiveOrbit_projectiveOrbitToSpec (H := G) m hm)

private def inclusion : (S) ⟶ (E) :=
  BorelQuotientGeometry.inclusion G J

local instance inclusion_isMonHom : IsMonHom (inclusion G J) :=
  BorelQuotientGeometry.inclusion_isMonHom G J

private theorem inclusion_eq : inclusion G J = affineMap (Ideal.Quotient.mkₐ k J.toIdeal) := by
  change affineMap (BorelQuotientGeometry.quotientMap G J) = _
  congr 1

variable [_root_.IsReduced G]

private theorem lifted_projection_epi
    {T : Over (NaiveOrthogonal.Base (A := k))} (x : T ⟶ O) :
    Epi (pullback.snd (projection G m hm) x) := by
  let r := pullback.snd (projection G m hm) x
  have h := (IsPullback.of_hasPullback (projection G m hm) x).map (Over.forget _)
  have ha : IsAffineHom (projection G m hm).left :=
    instIsAffineHomToProjectiveOrbit (H := G) m hm
  have hf : Flat (projection G m hm).left := instFlatToProjectiveOrbit (H := G) m hm
  have hs : Surjective (projection G m hm).left :=
    instSurjectiveToProjectiveOrbit (H := G) m hm
  let : IsAffineHom r.left := MorphismProperty.of_isPullback (P := @IsAffineHom) h ha
  let : Flat r.left := MorphismProperty.of_isPullback (P := @Flat) h hf
  let : Surjective r.left := MorphismProperty.of_isPullback (P := @Surjective) h hs
  exact AffineCoverMorphismDescent.epi r

/-- Swap the product factors of the unique descended morphism to obtain the left action. -/
def subgroupOrbitAction : (S) ⊗ (O) ⟶ O :=
  swapToTarget (S) (O) ≫ (existsUnique_subgroupOrbitFactor G m hm J).choose

/-- A subgroup point acts on a lifted orbit point by literal ambient multiplication. -/
theorem subgroupOrbitAction_on_lifts {T : Over (NaiveOrthogonal.Base (A := k))}
    (s : T ⟶ (S)) (e : T ⟶ (E)) :
    lift s (e ≫ projection G m hm) ≫ subgroupOrbitAction G J m hm =
      ((s ≫ inclusion G J) * e) ≫ projection G m hm := by
  rw [inclusion_eq]
  apply factor_on_lifts (projection G m hm) (Ideal.Quotient.mkₐ k J.toIdeal)
    (subgroupOrbitCover G m hm J) (existsUnique_subgroupOrbitFactor G m hm J).choose
  · exact (subgroupOrbitCover_isPullback G m hm J).w
  · exact pullback.lift_snd _ _ _
  · exact (existsUnique_subgroupOrbitFactor G m hm J).choose_spec.1

/-- The action unit diagram follows after pulling the orbit projection back to the receiver. -/
theorem subgroupOrbitAction_unitor :
    (η[(S)] ▷ (O)) ≫ subgroupOrbitAction G J m hm = (λ_ (O)).hom :=
  cartesianAction_unit_diagram _ _ _
    (action_one (projection G m hm) (inclusion G J) (subgroupOrbitAction G J m hm)
      (fun s e ↦ subgroupOrbitAction_on_lifts G J m hm s e)
      (fun x ↦ lifted_projection_epi G m hm x) (𝟙 _))

/-- The action multiplication diagram uses multiplication in the whole subgroup. -/
theorem subgroupOrbitAction_associator :
    (μ[(S)] ▷ (O)) ≫ subgroupOrbitAction G J m hm =
      (α_ (S) (S) (O)).hom ≫ ((S) ◁ subgroupOrbitAction G J m hm) ≫
        subgroupOrbitAction G J m hm :=
  cartesianAction_associator_diagram _ _ _ (fun _ s t x ↦
    action_mul (projection G m hm) (inclusion G J) (subgroupOrbitAction G J m hm)
      (fun a e ↦ subgroupOrbitAction_on_lifts G J m hm a e)
      (fun y ↦ lifted_projection_epi G m hm y) s t x)

end CoordinateAlgebra

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedSubgroupOrbitAction
