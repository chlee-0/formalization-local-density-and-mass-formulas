import LocalDensityMass.Geometry.Components.OddComponents.TwistCoordinateAction
import LocalDensityMass.Geometry.Smoothening.GroupSmoothness
import Mathlib.RingTheory.Etale.Descent

/-! The descended ring in `lem:auxiliary-plane-twist`. The map a ↦ σ(a)R
on (G_M)_{A^(2)} gives the smooth affine A-scheme P.

Let O be the coordinate ring of an affine A-group, r an A-point with r · r = 1,
B = TwistRing τ and ι = σ ⊗ ρ_r on B ⊗[A] O (`SourceTwistCoordinateAction`).
Put S = (B ⊗[A] O)^ι (`twistDescendedRing`), so P = Spec S.
* Base change. The B-algebra map B ⊗[A] S → B ⊗[A] O, b ⊗ s ↦ b · s, equals the A-algebra
 isomorphism S ⊗[A] B ≅ B ⊗[A] O after the explicit swap b ⊗ s ↦ s ⊗ b; hence it is a B-algebra
 isomorphism (`twistDescendedBaseChangeEquiv`). B is on the left on both sides.
* Smoothness. If O is smooth over A, then S is smooth (hence of finite presentation) over A: the base
 change B ⊗[A] S ≅ B ⊗[A] O is smooth over B, and smoothness descends along the faithfully flat
 B/A (Mathlib `Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat`).
* Points. A-points of P (A-algebra maps S → A) correspond bijectively to B-points a of the group
 with σ(a) · r_B = a (`twistFixedPointEquiv`): a fixed point restricts to S with values in A, and an
 A-point of P gives the B-point id_B ⊗ φ through the base-change isomorphism.
Source instance: O is the coordinate ring of the same integral-model stage of M and r is the same
integral lift of R; at a terminal stage hm the descended ring is smooth over A. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory

/-- The bottom-subalgebra equivalence returns the A-preimage. -/
theorem algebraMap_botEquivOfInjective {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (h : Function.Injective (algebraMap R B)) (x : (⊥ : Subalgebra R B)) :
    algebraMap R B (Algebra.botEquivOfInjective h x) = x := by
  obtain ⟨y, hy⟩ := Algebra.mem_bot.mp x.2
  have hx : x = algebraMap R (⊥ : Subalgebra R B) y := Subtype.ext hy.symm
  rw [hx, AlgEquiv.commutes, Algebra.algebraMap_self_apply]
  try rfl

section Generic
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)] (r : affine (A := A) A ⟶ affine (A := A) O) (τ : A)
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- The descended coordinate ring S = (B ⊗[A] O)^ι, so that P = Spec S. -/
abbrev twistDescendedRing : Subalgebra A (TwistRing τ ⊗[A] O) :=
  twistFixed (twistCoordinateAction O r τ)

/-- The B-algebra map B ⊗[A] S → B ⊗[A] O, b ⊗ s ↦ b · s. -/
def twistDescendedBaseChangeMap :
    TwistRing τ ⊗[A] twistDescendedRing O r τ →ₐ[TwistRing τ] TwistRing τ ⊗[A] O :=
  Algebra.TensorProduct.lift (Algebra.ofId (TwistRing τ) (TwistRing τ ⊗[A] O))
    (twistDescendedRing O r τ).val (fun _ _ => Commute.all _ _)

theorem twistDescendedBaseChangeMap_tmul (b : TwistRing τ) (s : twistDescendedRing O r τ) :
    twistDescendedBaseChangeMap O r τ (b ⊗ₜ[A] s) =
      algebraMap (TwistRing τ) (TwistRing τ ⊗[A] O) b * (s : TwistRing τ ⊗[A] O) :=
  Algebra.TensorProduct.lift_tmul _ _ _ b s

/-- The explicit swap: the B-algebra map is the descent isomorphism after
b ⊗ s ↦ s ⊗ b. -/
theorem twistDescendedBaseChangeMap_eq_swap (hr : r * r = 1)
    (x : TwistRing τ ⊗[A] twistDescendedRing O r τ) :
    twistDescendedBaseChangeMap O r τ x =
      twistCoordinateDescentEquiv O r τ D hr
        (Algebra.TensorProduct.comm A (TwistRing τ) (twistDescendedRing O r τ) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b s =>
    rw [twistDescendedBaseChangeMap_tmul, Algebra.TensorProduct.comm_tmul,
      twistCoordinateDescentEquiv_tmul]
    exact mul_comm _ _
  | add x y hx hy => simp only [map_add, hx, hy]

include D in
theorem twistDescendedBaseChangeMap_bijective (hr : r * r = 1) :
    Function.Bijective (twistDescendedBaseChangeMap O r τ) := by
  have h : ⇑(twistDescendedBaseChangeMap O r τ) =
      ⇑(twistCoordinateDescentEquiv O r τ D hr) ∘
        ⇑(Algebra.TensorProduct.comm A (TwistRing τ) (twistDescendedRing O r τ)) :=
    funext (twistDescendedBaseChangeMap_eq_swap O r τ D hr)
  rw [h]
  exact (twistCoordinateDescentEquiv O r τ D hr).bijective.comp
    (Algebra.TensorProduct.comm A (TwistRing τ) (twistDescendedRing O r τ)).bijective

/-- The B-algebra base-change isomorphism B ⊗[A] S ≅ B ⊗[A] O of the descended ring. -/
def twistDescendedBaseChangeEquiv (hr : r * r = 1) :
    TwistRing τ ⊗[A] twistDescendedRing O r τ ≃ₐ[TwistRing τ] TwistRing τ ⊗[A] O :=
  AlgEquiv.ofBijective (twistDescendedBaseChangeMap O r τ)
    (twistDescendedBaseChangeMap_bijective O r τ D hr)

theorem twistDescendedBaseChangeEquiv_apply (hr : r * r = 1)
    (x : TwistRing τ ⊗[A] twistDescendedRing O r τ) :
    twistDescendedBaseChangeEquiv O r τ D hr x = twistDescendedBaseChangeMap O r τ x := rfl

include D in
/-- Smoothness descends: if O is smooth over A, so is the descended ring S. -/
theorem twistDescendedRing_smooth [Algebra.Smooth A O] (hr : r * r = 1) :
    Algebra.Smooth A (twistDescendedRing O r τ) := by
  haveI := twistRing_faithfullyFlat τ
  haveI : Algebra.Smooth (TwistRing τ) (TwistRing τ ⊗[A] twistDescendedRing O r τ) :=
    Algebra.Smooth.of_equiv (twistDescendedBaseChangeEquiv O r τ D hr).symm
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat (TwistRing τ)

include D in
theorem twistDescendedRing_finitePresentation [Algebra.Smooth A O] (hr : r * r = 1) :
    Algebra.FinitePresentation A (twistDescendedRing O r τ) :=
  (twistDescendedRing_smooth O r τ D hr).finitePresentation

/-- The base-changed coordinate map of every B-point is B-linear on the left factor. -/
theorem twistPointCoordinates_algebraMap
    (a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O) (b : TwistRing τ) :
    twistPointCoordinates O τ a (algebraMap (TwistRing τ) (TwistRing τ ⊗[A] O) b) = b := by
  rw [Algebra.TensorProduct.algebraMap_apply, twistPointCoordinates_tmul, map_one, mul_one,
    Algebra.algebraMap_self_apply]

include D in
/-- Two B-points agreeing on the descended ring S are equal. -/
theorem twistPoint_eq_of_descended (hr : r * r = 1)
    {a a' : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O}
    (h : ∀ s : twistDescendedRing O r τ,
      twistPointCoordinates O τ a s = twistPointCoordinates O τ a' s) : a = a' := by
  apply twistPointCoordinates_injective O τ
  apply AlgHom.ext
  intro c
  obtain ⟨x, rfl⟩ := (twistDescendedBaseChangeMap_bijective O r τ D hr).2 c
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b s =>
    rw [twistDescendedBaseChangeMap_tmul, map_mul, map_mul, twistPointCoordinates_algebraMap,
      twistPointCoordinates_algebraMap, h s]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A fixed B-point restricted to S takes values in the image of A. -/
def twistFixedPointBot (a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O)
    (ha : twistPointAction O r τ a = a) :
    twistDescendedRing O r τ →ₐ[A] (⊥ : Subalgebra A (TwistRing τ)) :=
  ((twistPointCoordinates O τ a).comp (twistDescendedRing O r τ).val).codRestrict ⊥
    (fun s => Algebra.mem_bot.mpr (twistPointAction_fixed_mem_range O r τ a ha s s.2))

/-- A fixed B-point a (σ(a) · r_B = a) gives an A-point of P = Spec S. -/
def twistFixedPointDescent (a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O)
    (ha : twistPointAction O r τ a = a) : twistDescendedRing O r τ →ₐ[A] A :=
  (Algebra.botEquivOfInjective (twistRing_algebraMap_injective τ)).toAlgHom.comp
    (twistFixedPointBot O r τ a ha)

/-- The evaluation triangle: the A-point of P is the restriction of the B-point to S. -/
theorem twistFixedPointDescent_spec (a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O)
    (ha : twistPointAction O r τ a = a) (s : twistDescendedRing O r τ) :
    algebraMap A (TwistRing τ) (twistFixedPointDescent O r τ a ha s) =
      twistPointCoordinates O τ a s := by
  show algebraMap A (TwistRing τ)
      (Algebra.botEquivOfInjective (twistRing_algebraMap_injective τ)
        (twistFixedPointBot O r τ a ha s)) = _
  exact algebraMap_botEquivOfInjective (twistRing_algebraMap_injective τ) _

/-- The B-algebra coordinate map id_B ⊗ φ of an A-point φ of P, read on B ⊗[A] O. -/
def twistDescendedPointCoordinatesB (hr : r * r = 1) (φ : twistDescendedRing O r τ →ₐ[A] A) :
    TwistRing τ ⊗[A] O →ₐ[TwistRing τ] TwistRing τ :=
  (Algebra.TensorProduct.lift (AlgHom.id (TwistRing τ) (TwistRing τ))
      ((Algebra.ofId A (TwistRing τ)).comp φ) (fun _ _ => Commute.all _ _)).comp
    (twistDescendedBaseChangeEquiv O r τ D hr).symm.toAlgHom

theorem twistDescendedPointCoordinatesB_baseChange (hr : r * r = 1)
    (φ : twistDescendedRing O r τ →ₐ[A] A) (b : TwistRing τ) (s : twistDescendedRing O r τ) :
    twistDescendedPointCoordinatesB O r τ D hr φ
        (twistDescendedBaseChangeMap O r τ (b ⊗ₜ[A] s)) =
      b * algebraMap A (TwistRing τ) (φ s) := by
  have hsymm : (twistDescendedBaseChangeEquiv O r τ D hr).symm
      (twistDescendedBaseChangeMap O r τ (b ⊗ₜ[A] s)) = b ⊗ₜ[A] s :=
    (twistDescendedBaseChangeEquiv O r τ D hr).symm_apply_apply (b ⊗ₜ[A] s)
  show (Algebra.TensorProduct.lift (AlgHom.id (TwistRing τ) (TwistRing τ))
      ((Algebra.ofId A (TwistRing τ)).comp φ) (fun _ _ => Commute.all _ _))
      ((twistDescendedBaseChangeEquiv O r τ D hr).symm
        (twistDescendedBaseChangeMap O r τ (b ⊗ₜ[A] s))) = b * algebraMap A (TwistRing τ) (φ s)
  rw [hsymm, Algebra.TensorProduct.lift_tmul]
  all_goals rfl

theorem twistDescendedPointCoordinatesB_coe (hr : r * r = 1)
    (φ : twistDescendedRing O r τ →ₐ[A] A) (s : twistDescendedRing O r τ) :
    twistDescendedPointCoordinatesB O r τ D hr φ (s : TwistRing τ ⊗[A] O) =
      algebraMap A (TwistRing τ) (φ s) := by
  have h1 : twistDescendedBaseChangeMap O r τ ((1 : TwistRing τ) ⊗ₜ[A] s) =
      (s : TwistRing τ ⊗[A] O) := by
    rw [twistDescendedBaseChangeMap_tmul, map_one, one_mul]
  rw [← h1, twistDescendedPointCoordinatesB_baseChange, one_mul]

/-- The B-point of the group attached to an A-point φ of P. -/
def twistDescendedPoint (hr : r * r = 1) (φ : twistDescendedRing O r τ →ₐ[A] A) :
    affine (A := A) (TwistRing τ) ⟶ affine (A := A) O :=
  affineMap (((twistDescendedPointCoordinatesB O r τ D hr φ).restrictScalars A).comp
    Algebra.TensorProduct.includeRight)

theorem twistDescendedPoint_coordinates (hr : r * r = 1)
    (φ : twistDescendedRing O r τ →ₐ[A] A) :
    twistPointCoordinates O τ (twistDescendedPoint O r τ D hr φ) =
      (twistDescendedPointCoordinatesB O r τ D hr φ).restrictScalars A := by
  refine Algebra.TensorProduct.ext' fun b f => ?_
  have hbf : (b ⊗ₜ[A] f : TwistRing τ ⊗[A] O) =
      algebraMap (TwistRing τ) (TwistRing τ ⊗[A] O) b * ((1 : TwistRing τ) ⊗ₜ[A] f) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, Algebra.algebraMap_self_apply]
  rw [twistPointCoordinates_tmul, twistDescendedPoint, coordinates_affineMap, AlgHom.comp_apply,
    Algebra.TensorProduct.includeRight_apply, AlgHom.restrictScalars_apply,
    AlgHom.restrictScalars_apply, hbf, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply]

/-- The B-point attached to an A-point of P is fixed: σ(a) · r_B = a. -/
theorem twistDescendedPoint_fixed (hr : r * r = 1) (φ : twistDescendedRing O r τ →ₐ[A] A) :
    twistPointAction O r τ (twistDescendedPoint O r τ D hr φ) =
      twistDescendedPoint O r τ D hr φ := by
  rw [twistPointAction_eq_self_iff, twistDescendedPoint_coordinates]
  apply AlgHom.ext
  intro c
  obtain ⟨x, rfl⟩ := (twistDescendedBaseChangeMap_bijective O r τ D hr).2 c
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b s =>
    have hs : twistCoordinateAction O r τ (s : TwistRing τ ⊗[A] O) = s := (mem_twistFixed _ _).mp s.2
    have hι : twistCoordinateAction O r τ (twistDescendedBaseChangeMap O r τ (b ⊗ₜ[A] s)) =
        twistDescendedBaseChangeMap O r τ (twistSigma τ b ⊗ₜ[A] s) := by
      rw [twistDescendedBaseChangeMap_tmul, twistDescendedBaseChangeMap_tmul, map_mul,
        twistCoordinateAction_algebraMap, hs]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hι, AlgHom.restrictScalars_apply,
      AlgHom.restrictScalars_apply, twistDescendedPointCoordinatesB_baseChange,
      twistDescendedPointCoordinatesB_baseChange, map_mul, twistSigma_twistSigma, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem twistDescendedPoint_descent (hr : r * r = 1)
    (a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O) (ha : twistPointAction O r τ a = a) :
    twistDescendedPoint O r τ D hr (twistFixedPointDescent O r τ a ha) = a :=
  twistPoint_eq_of_descended O r τ D hr (fun s => by
    rw [twistDescendedPoint_coordinates, AlgHom.restrictScalars_apply,
      twistDescendedPointCoordinatesB_coe, twistFixedPointDescent_spec])

theorem twistFixedPointDescent_point (hr : r * r = 1) (φ : twistDescendedRing O r τ →ₐ[A] A) :
    twistFixedPointDescent O r τ (twistDescendedPoint O r τ D hr φ)
      (twistDescendedPoint_fixed O r τ D hr φ) = φ :=
  AlgHom.ext fun s => twistRing_algebraMap_injective τ (by
    rw [twistFixedPointDescent_spec, twistDescendedPoint_coordinates, AlgHom.restrictScalars_apply,
      twistDescendedPointCoordinatesB_coe])

/-- A-points of P = Spec S correspond to B-points a with σ(a) · r_B = a. -/
def twistFixedPointEquiv (hr : r * r = 1) :
    {a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O // twistPointAction O r τ a = a} ≃
      (twistDescendedRing O r τ →ₐ[A] A) where
  toFun a := twistFixedPointDescent O r τ a.1 a.2
  invFun φ := ⟨twistDescendedPoint O r τ D hr φ, twistDescendedPoint_fixed O r τ D hr φ⟩
  left_inv a := Subtype.ext (twistDescendedPoint_descent O r τ D hr a.1 a.2)
  right_inv φ := twistFixedPointDescent_point O r τ D hr φ

end Generic

section Source
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

/-- The descended ring S for the same integral-model stage of M and the same integral lift R. -/
abbrev latticeTwistDescendedRing :
    Subalgebra A (TwistRing τ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier) :=
  twistDescendedRing _ (twistInvolutionIntegralLift D L t m) τ

/-- Its B-algebra base-change isomorphism B ⊗[A] S ≅ B ⊗[A] O. -/
def latticeTwistDescendedBaseChangeEquiv :
    TwistRing τ ⊗[A] latticeTwistDescendedRing D L t m τ ≃ₐ[TwistRing τ]
      TwistRing τ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier :=
  twistDescendedBaseChangeEquiv _ _ τ D (twistInvolutionIntegralLift_mul_self D L t m)

/-- At a terminal stage hm the descended ring is smooth (so of finite presentation) over A. -/
theorem twistDescendedRing_dilatation_smooth
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m) :
    Algebra.Smooth A (latticeTwistDescendedRing D L t m τ) := by
  haveI := (multiHyperbolicSum D L t).geometricDilatationStage_smooth_of_initial_le D m hm
  exact twistDescendedRing_smooth _ _ τ D (twistInvolutionIntegralLift_mul_self D L t m)

/-- A-points of P correspond to B-points a of the same integral model with σ(a)R = a. -/
def latticeTwistFixedPointEquiv :
    {a : affine (A := A) (TwistRing τ) ⟶
        affine (A := A) ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier //
      twistPointAction _ (twistInvolutionIntegralLift D L t m) τ a = a} ≃
      (latticeTwistDescendedRing D L t m τ →ₐ[A] A) :=
  twistFixedPointEquiv _ _ τ D (twistInvolutionIntegralLift_mul_self D L t m)

end Source

end LocalDensityMass.BasedLattice
