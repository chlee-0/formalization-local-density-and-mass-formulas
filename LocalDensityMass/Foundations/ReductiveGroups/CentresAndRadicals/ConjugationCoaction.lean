import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ComoduleGrading
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-! # The conjugation action of a diagonalizable subgroup

Let `H` be a commutative Hopf algebra over `R` (the coordinate ring of `G`) and
`π : H →ₐc[R] R[X]` a bialgebra map, `X` a commutative group (a homomorphism `D(X) → G`;
neither injectivity nor surjectivity of `π` is used). The conjugation action of `D(X)` on `G`
is the algebra map

`conjugationCoaction π = U * e * U⁻¹ : H →ₐ[R] H[X]`

in the convolution group of `H`-points of `H[X]`, where `e` is the constant point and
`U = (R[X] → H[X]) ∘ π` the universal point of `D(X)`. On points it is `g ↦ t g t⁻¹`.

* `isGroupAlgebraCoaction`: its counit and coassociativity laws.
* `mapAlgHom_comp_eq_iff_commute`: for every `R`-algebra `A` and `g : H →ₐ[R] A`, `g` is a
 fixed point (`map g ∘ ρ = const ∘ g`) iff `g` commutes with the universal point of `D(X)`.
 The proof needs no group structure on points with values in `A`.
-/

open MonoidAlgebra WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups

section Generic

variable {R H X : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommGroup X] [DecidableEq X]

variable (R H X) in
/-- The augmentation `H[X] → H`, `single χ c ↦ c`. -/
noncomputable def augmentation : MonoidAlgebra H X →ₐ[R] H :=
  liftNCAlgHom (AlgHom.id R H) (1 : X →* H) fun _ _ => Commute.all _ _

omit [DecidableEq X] in
theorem augmentation_single (m : X) (a : H) : augmentation R H X (single m a) = a := by
  simp [augmentation, liftNC_single]

omit [DecidableEq X] in
theorem augmentation_apply (x : MonoidAlgebra H X) :
    augmentation R H X x = x.coeff.sum (fun _ c => c) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, hx, hy, coeff_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  | single m a =>
    rw [augmentation_single, coeff_single, Finsupp.sum_single_index rfl]

variable (H X) in
/-- The diagonal character `χ ↦ single χ (single χ 1)` of `H[X][X]`. -/
noncomputable def diagonalChar : X →* MonoidAlgebra (MonoidAlgebra H X) X where
  toFun χ := single χ (single χ 1)
  map_one' := rfl
  map_mul' a b := by rw [single_mul_single, single_mul_single, mul_one]

variable (R H X) in
/-- The comultiplication of the `X`-grading: `single χ c ↦ single χ (single χ c)`. -/
noncomputable def diagonal : MonoidAlgebra H X →ₐ[R] MonoidAlgebra (MonoidAlgebra H X) X :=
  liftNCAlgHom ((IsScalarTower.toAlgHom R (MonoidAlgebra H X)
      (MonoidAlgebra (MonoidAlgebra H X) X)).comp (IsScalarTower.toAlgHom R H (MonoidAlgebra H X)))
    (diagonalChar H X) fun _ _ => Commute.all _ _

omit [DecidableEq X] in
theorem diagonal_single (m : X) (a : H) :
    diagonal R H X (single m a) = single m (single m a) := by
  simp [diagonal, liftNC_single, diagonalChar, MonoidAlgebra.coe_algebraMap, single_mul_single]

theorem coeff_diagonal (x : MonoidAlgebra H X) (χ : X) :
    (diagonal R H X x).coeff χ = single χ (x.coeff χ) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, coeff_add, Finsupp.add_apply, hx, hy, coeff_add,
      Finsupp.add_apply, single_add]
  | single m a =>
    rw [diagonal_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [single_zero]

/-- The two coaction laws in algebra-map form imply the coefficient form. -/
theorem IsGroupAlgebraCoaction.of_comp {ρ : H →ₐ[R] MonoidAlgebra H X}
    (h₁ : (augmentation R H X).comp ρ = AlgHom.id R H)
    (h₂ : (mapAlgHom X ρ).comp ρ = (diagonal R H X).comp ρ) :
    IsGroupAlgebraCoaction ρ where
  counit h := by rw [← augmentation_apply (R := R)]; exact congr($h₁ h)
  coassoc h χ := by
    have := congr(($h₂ h).coeff χ)
    rwa [AlgHom.comp_apply, coeff_mapAlgHom, AlgHom.comp_apply, coeff_diagonal] at this

end Generic

section Points

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- Post-composition on points, a monoid homomorphism of convolution monoids. -/
noncomputable def postComp {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) : WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] B) where
  toFun f := toConv (φ.comp f.ofConv)
  map_one' := by
    rw [AlgHom.convOne_def, AlgHom.convOne_def, ofConv_toConv, ← AlgHom.comp_assoc,
      Algebra.comp_ofId]
  map_mul' f g := by
    rw [AlgHom.comp_convMul_distrib, toConv_ofConv]

@[simp] theorem postComp_apply {A B : Type*} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (f : WithConv (H →ₐ[R] A)) :
    postComp φ f = toConv (φ.comp f.ofConv) := rfl

end Points

section Conjugation

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [DecidableEq X]
variable (π : H →ₐc[R] MonoidAlgebra R X)

variable (R X) in
/-- The universal point of `D(X)` with values in `A[X]`. -/
noncomputable def charPoint (A : Type*) [CommRing A] [Algebra R A] :
    MonoidAlgebra R X →ₐ[R] MonoidAlgebra A X :=
  mapAlgHom X (Algebra.ofId R A)

variable (R X) in
/-- The constant inclusion `A → A[X]`. -/
noncomputable def constPoint (A : Type*) [CommRing A] [Algebra R A] : A →ₐ[R] MonoidAlgebra A X :=
  IsScalarTower.toAlgHom R A (MonoidAlgebra A X)

theorem charPoint_single (A : Type*) [CommRing A] [Algebra R A] (m : X) (r : R) :
    charPoint R X A (single m r) = single m (algebraMap R A r) := by
  apply coeff_injective
  ext ψ
  simp [charPoint, coeff_single, Finsupp.single_apply]

omit [DecidableEq X] in
theorem constPoint_apply (A : Type*) [CommRing A] [Algebra R A] (a : A) :
    constPoint R X A a = single 1 a := by
  simp [constPoint, MonoidAlgebra.coe_algebraMap]

/-- The universal point of `D(X)` pulled back to `G`. -/
noncomputable abbrev univPoint : WithConv (H →ₐ[R] MonoidAlgebra H X) :=
  toConv ((charPoint R X H).comp (π : H →ₐ[R] MonoidAlgebra R X))

/-- **The conjugation action of `D(X)` on `G`**, `g ↦ t g t⁻¹`. -/
noncomputable def conjugationCoaction : H →ₐ[R] MonoidAlgebra H X :=
  (univPoint π * toConv (constPoint R X H) * (univPoint π)⁻¹).ofConv

omit [DecidableEq X] in
theorem conjugationCoaction_mul_univPoint :
    toConv (conjugationCoaction π) * univPoint π = univPoint π * toConv (constPoint R X H) := by
  rw [conjugationCoaction, toConv_ofConv, inv_mul_cancel_right]

omit [DecidableEq X] in
/-- The defining relation transported along any algebra map of value algebras. -/
theorem postComp_relation {B : Type*} [CommRing B] [Algebra R B]
    (φ : MonoidAlgebra H X →ₐ[R] B) :
    toConv (φ.comp (conjugationCoaction π)) * toConv (φ.comp ((charPoint R X H).comp π)) =
      toConv (φ.comp ((charPoint R X H).comp π)) * toConv (φ.comp (constPoint R X H)) := by
  have := congrArg (postComp φ) (conjugationCoaction_mul_univPoint π)
  simpa only [map_mul, postComp_apply, ofConv_toConv] using this

omit [DecidableEq X] in
theorem isUnit_postComp_univPoint {B : Type*} [CommRing B] [Algebra R B]
    (φ : MonoidAlgebra H X →ₐ[R] B) :
    IsUnit (toConv (φ.comp ((charPoint R X H).comp (π : H →ₐ[R] MonoidAlgebra R X)))) := by
  have := (Group.isUnit (univPoint π)).map (postComp (H := H) φ)
  simpa only [postComp_apply, ofConv_toConv] using this

omit [DecidableEq X] in
/-- **Fixed points are the points commuting with `D(X)`**, over an arbitrary `R`-algebra. -/
theorem comp_eq_iff_commute {B : Type*} [CommRing B] [Algebra R B]
    (φ : MonoidAlgebra H X →ₐ[R] B) :
    φ.comp (conjugationCoaction π) = φ.comp (constPoint R X H) ↔
      Commute (toConv (φ.comp ((charPoint R X H).comp (π : H →ₐ[R] MonoidAlgebra R X))))
        (toConv (φ.comp (constPoint R X H))) := by
  have hrel := postComp_relation π φ
  have hu := isUnit_postComp_univPoint π φ
  constructor
  · intro h
    rw [h] at hrel
    exact hrel.symm
  · intro hc
    rw [hc.eq] at hrel
    exact congrArg ofConv (hu.mul_left_inj.mp hrel)

theorem mapAlgHom_comp_charPoint {A : Type*} [CommRing A] [Algebra R A] (g : H →ₐ[R] A) :
    (mapAlgHom X g).comp (charPoint R X H) = charPoint R X A := by
  apply MonoidAlgebra.algHom_ext
  · intro m
    simp [charPoint_single]
  · exact Subsingleton.elim _ _

theorem mapAlgHom_comp_constPoint {A : Type*} [CommRing A] [Algebra R A] (g : H →ₐ[R] A) :
    (mapAlgHom X g).comp (constPoint R X H) = (constPoint R X A).comp g := by
  ext h
  simp [constPoint_apply, coeff_single, Finsupp.single_apply]

/-- **Fixed points of the conjugation action**, over an arbitrary `R`-algebra `A`. -/
theorem mapAlgHom_comp_eq_iff_commute {A : Type*} [CommRing A] [Algebra R A] (g : H →ₐ[R] A) :
    (∀ h, mapAlgHom X g (conjugationCoaction π h) = single 1 (g h)) ↔
      Commute (toConv ((charPoint R X A).comp (π : H →ₐ[R] MonoidAlgebra R X)))
        (toConv ((constPoint R X A).comp g)) := by
  have key := comp_eq_iff_commute π (mapAlgHom X g)
  rw [← AlgHom.comp_assoc, mapAlgHom_comp_charPoint, mapAlgHom_comp_constPoint] at key
  rw [← key]
  constructor
  · intro h
    exact AlgHom.ext fun x => by simpa [constPoint_apply] using h x
  · intro h x
    simpa [constPoint_apply] using congr($h x)

/-! ## The two coaction laws -/

theorem augmentation_comp_charPoint :
    (augmentation R H X).comp (charPoint R X H) =
      (Algebra.ofId R H).comp (Bialgebra.counitAlgHom R (MonoidAlgebra R X)) := by
  apply MonoidAlgebra.algHom_ext
  · intro m
    simp [charPoint_single, augmentation_single]
  · exact Subsingleton.elim _ _

theorem augmentation_comp_conjugationCoaction :
    (augmentation R H X).comp (conjugationCoaction π) = AlgHom.id R H := by
  have hrel := postComp_relation π (augmentation R H X)
  have hU : toConv ((augmentation R H X).comp ((charPoint R X H).comp
      (π : H →ₐ[R] MonoidAlgebra R X))) = 1 := by
    rw [← AlgHom.comp_assoc, augmentation_comp_charPoint, AlgHom.comp_assoc,
      BialgHom.counitAlgHom_comp, AlgHom.convOne_def]
  have hE : (augmentation R H X).comp (constPoint R X H) = AlgHom.id R H := by
    ext h
    simp [constPoint_apply, augmentation_single]
  rw [hU, hE, mul_one, one_mul] at hrel
  exact congrArg ofConv hrel

theorem mapAlgHom_comp_charPoint_self :
    (mapAlgHom X (conjugationCoaction π)).comp (charPoint R X H) =
      charPoint R X (MonoidAlgebra H X) :=
  mapAlgHom_comp_charPoint (conjugationCoaction π)

theorem diagonal_comp_charPoint :
    (diagonal R H X).comp (charPoint R X H) =
      (toConv (charPoint R X (MonoidAlgebra H X)) *
        toConv ((constPoint R X (MonoidAlgebra H X)).comp (charPoint R X H))).ofConv := by
  apply MonoidAlgebra.algHom_ext
  · intro m
    simp [AlgHom.convMul_apply, charPoint_single, constPoint_apply, diagonal_single,
      single_mul_single]
  · exact Subsingleton.elim _ _

omit [DecidableEq X] in
theorem diagonal_comp_constPoint :
    (diagonal R H X).comp (constPoint R X H) =
      (constPoint R X (MonoidAlgebra H X)).comp (constPoint R X H) := by
  ext h
  simp [constPoint_apply, diagonal_single]

/-- Coassociativity of the conjugation action. -/
theorem mapAlgHom_comp_conjugationCoaction :
    (mapAlgHom X (conjugationCoaction π)).comp (conjugationCoaction π) =
      (diagonal R H X).comp (conjugationCoaction π) := by
  set ρ := conjugationCoaction π
  set M := mapAlgHom X ρ
  set D := diagonal R H X
  set c₂ := constPoint R X (MonoidAlgebra H X)
  let πa : H →ₐ[R] MonoidAlgebra R X := π
  -- the relations for `M`, `c₂` and `D`
  have hM := postComp_relation π M
  have hc := postComp_relation π c₂
  have hD := postComp_relation π D
  have hMU : M.comp ((charPoint R X H).comp πa) = (charPoint R X (MonoidAlgebra H X)).comp πa := by
    rw [← AlgHom.comp_assoc, mapAlgHom_comp_charPoint_self]
  have hME : M.comp (constPoint R X H) = c₂.comp ρ := mapAlgHom_comp_constPoint ρ
  have hDU : toConv (D.comp ((charPoint R X H).comp πa)) =
      toConv ((charPoint R X (MonoidAlgebra H X)).comp πa) *
        toConv (c₂.comp ((charPoint R X H).comp πa)) := by
    rw [← AlgHom.comp_assoc, diagonal_comp_charPoint, AlgHom.convMul_comp_bialgHom_distrib,
      toConv_ofConv, ofConv_toConv, ofConv_toConv, AlgHom.comp_assoc]
  have hDE : D.comp (constPoint R X H) = c₂.comp (constPoint R X H) := diagonal_comp_constPoint
  rw [hMU, hME] at hM
  rw [hDU, hDE] at hD
  -- `V₂ := charPoint (H[X]) ∘ π`, `V₁ := c₂ ∘ charPoint H ∘ π`, `E := c₂ ∘ constPoint H`
  set V₂ := toConv ((charPoint R X (MonoidAlgebra H X)).comp πa)
  set V₁ := toConv (c₂.comp ((charPoint R X H).comp πa))
  set E := toConv (c₂.comp (constPoint R X H))
  have hu : IsUnit (V₂ * V₁) := by
    refine IsUnit.mul ?_ (isUnit_postComp_univPoint π c₂)
    have := isUnit_postComp_univPoint π M
    rwa [hMU] at this
  have hM' : toConv (M.comp ρ) * V₂ = V₂ * toConv (c₂.comp ρ) := hM
  have hc' : toConv (c₂.comp ρ) * V₁ = V₁ * E := hc
  have hD' : toConv (D.comp ρ) * (V₂ * V₁) = (V₂ * V₁) * E := hD
  have key : toConv (M.comp ρ) * (V₂ * V₁) = toConv (D.comp ρ) * (V₂ * V₁) := by
    calc toConv (M.comp ρ) * (V₂ * V₁) = (toConv (M.comp ρ) * V₂) * V₁ :=
          (mul_assoc (toConv (M.comp ρ)) V₂ V₁).symm
      _ = (V₂ * toConv (c₂.comp ρ)) * V₁ := congrArg (· * V₁) hM'
      _ = V₂ * (toConv (c₂.comp ρ) * V₁) := mul_assoc V₂ (toConv (c₂.comp ρ)) V₁
      _ = V₂ * (V₁ * E) := congrArg (V₂ * ·) hc'
      _ = (V₂ * V₁) * E := (mul_assoc V₂ V₁ E).symm
      _ = toConv (D.comp ρ) * (V₂ * V₁) := hD'.symm
  exact WithConv.toConv_injective (hu.mul_left_inj.mp key)

/-- The conjugation coaction satisfies the counit and coassociativity laws. -/
theorem isGroupAlgebraCoaction_conjugationCoaction :
    IsGroupAlgebraCoaction (conjugationCoaction π) :=
  .of_comp (augmentation_comp_conjugationCoaction π) (mapAlgHom_comp_conjugationCoaction π)

/-- **Points of the coefficient ideal of the conjugation action**: over an arbitrary
`R`-algebra `A`, `g` kills the ideal iff it commutes with the universal point of `D(X)`. -/
theorem coefficientIdeal_conjugationCoaction_le_ker_iff {A : Type*} [CommRing A] [Algebra R A]
    (g : H →ₐ[R] A) :
    coefficientIdeal (conjugationCoaction π) ≤ RingHom.ker g ↔
      Commute (toConv ((charPoint R X A).comp (π : H →ₐ[R] MonoidAlgebra R X)))
        (toConv ((constPoint R X A).comp g)) :=
  ((isGroupAlgebraCoaction_conjugationCoaction π).coefficientIdeal_le_ker_iff g).trans
    (mapAlgHom_comp_eq_iff_commute π g)

/-- **Fixed-locus smoothness for the conjugation action.** -/
theorem formallySmooth_quotient_coefficientIdeal_conjugationCoaction
    [Algebra.FormallySmooth R H] :
    Algebra.FormallySmooth R (H ⧸ coefficientIdeal (conjugationCoaction π)) :=
  (isGroupAlgebraCoaction_conjugationCoaction π).formallySmooth_quotient

/-! ## The identification `A ⊗[R] R[X] ≃ A[X]` used to compare with tensor-form points -/

variable (R X) in
/-- `A ⊗[R] R[X] → A[X]`, an `R`-algebra isomorphism (`MonoidAlgebra.scalarTensorEquiv`). -/
noncomputable def tensorToMonoidAlgebra (A : Type*) [CommRing A] [Algebra R A] :
    A ⊗[R] MonoidAlgebra R X →ₐ[R] MonoidAlgebra A X :=
  (MonoidAlgebra.scalarTensorEquiv (M := X) R A).toAlgHom.restrictScalars R

omit [DecidableEq X] in
theorem tensorToMonoidAlgebra_injective (A : Type*) [CommRing A] [Algebra R A] :
    Function.Injective (tensorToMonoidAlgebra R X A) :=
  (MonoidAlgebra.scalarTensorEquiv (M := X) R A).injective

omit [DecidableEq X] in
theorem tensorToMonoidAlgebra_comp_includeLeft (A : Type*) [CommRing A] [Algebra R A] :
    (tensorToMonoidAlgebra R X A).comp Algebra.TensorProduct.includeLeft = constPoint R X A := by
  ext a χ
  simp only [tensorToMonoidAlgebra, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
    AlgEquiv.coe_toAlgHom, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    scalarTensorEquiv_tmul, map_one, constPoint_apply]
  simp [MonoidAlgebra.one_def, coeff_single]

omit [DecidableEq X] in
theorem tensorToMonoidAlgebra_comp_includeRight (A : Type*) [CommRing A] [Algebra R A] :
    (tensorToMonoidAlgebra R X A).comp Algebra.TensorProduct.includeRight = charPoint R X A := by
  apply MonoidAlgebra.algHom_ext
  · intro m
    simp [tensorToMonoidAlgebra, charPoint]
  · exact Subsingleton.elim _ _

end Conjugation

end LocalDensityMass.Foundations.ReductiveGroups
