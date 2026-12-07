import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedScheme
import LocalDensityMass.Geometry.Components.OddComponents.TwistRingDescent

/-! Points of the descended twist P in `lem:auxiliary-plane-twist`. Descend
(G_M)_{A^(2)} by a ↦ σ(a)R. The equivalence `twistFixedPointEquiv` on A-points
extends to every A-algebra T, in particular T = κ.

* Coordinates. Every z ∈ B = A[θ] is uniquely c + dθ. The coordinates are A-linear
 (`twistCoordsLinear`). For every A-algebra T, every z ∈ B ⊗[A] T is 1 ⊗ C(z) + θ ⊗ D(z)
 (`twistCoordsT_decomp`).
* Fixed elements. With σ_T = σ ⊗ id_T, the σ_T-fixed elements of B ⊗[A] T are exactly 1 ⊗ t
 (`twistSigmaT_fixed`), and t ↦ 1 ⊗ t is injective (`includeRightT_injective`). No flatness of T
 and no division by 2 is used.
* T-points. A-algebra maps S → T correspond bijectively to points a of the group over B ⊗[A] T
 with σ_T(a) · r = a (`twistFixedPointEquivT`).
Source instance: the same integral-model stage and the same integral lift R
(`latticeTwistFixedPointEquivT`). -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory

section Coords
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A] (τ : A)

theorem twistCoords_exists (z : TwistRing τ) :
    ∃ p : A × A, algebraMap A (TwistRing τ) p.1 + algebraMap A (TwistRing τ) p.2 * theta τ = z := by
  obtain ⟨c, d, h⟩ := twistRing_exists_coords τ z
  exact ⟨(c, d), h⟩

/-- The coordinates (c, d) of z = c + dθ. -/
def twistCoords (z : TwistRing τ) : A × A := (twistCoords_exists τ z).choose

theorem twistCoords_spec (z : TwistRing τ) :
    algebraMap A (TwistRing τ) (twistCoords τ z).1 +
      algebraMap A (TwistRing τ) (twistCoords τ z).2 * theta τ = z :=
  (twistCoords_exists τ z).choose_spec

theorem twistCoords_eq {z : TwistRing τ} {p : A × A}
    (h : algebraMap A (TwistRing τ) p.1 + algebraMap A (TwistRing τ) p.2 * theta τ = z) :
    twistCoords τ z = p := by
  have hu := twistRing_coords_unique τ ((twistCoords_spec τ z).trans h.symm)
  exact Prod.ext hu.1 hu.2

/-- The coordinates are A-linear. -/
def twistCoordsLinear : TwistRing τ →ₗ[A] A × A where
  toFun := twistCoords τ
  map_add' x y := by
    apply twistCoords_eq
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add, add_mul]
    conv_rhs => rw [← twistCoords_spec τ x, ← twistCoords_spec τ y]
    ring
  map_smul' a x := by
    apply twistCoords_eq
    rw [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      Algebra.smul_def]
    conv_rhs => rw [← twistCoords_spec τ x]
    ring

theorem twistCoords_one : twistCoords τ 1 = (1, 0) :=
  twistCoords_eq τ (by simp only [map_one, map_zero, zero_mul, add_zero])

theorem twistCoords_sigma (z : TwistRing τ) :
    twistCoords τ (twistSigma τ z) = ((twistCoords τ z).1 - (twistCoords τ z).2,
      -(twistCoords τ z).2) := by
  apply twistCoords_eq
  dsimp only
  conv_rhs => rw [← twistCoords_spec τ z]
  rw [twistSigma_coords]

variable (T : Type u) [CommRing T] [Algebra A T]

/-- The constant coordinate on B ⊗[A] T. -/
def twistCoordCT : TwistRing τ ⊗[A] T →ₗ[A] T :=
  (TensorProduct.lid A T).toLinearMap ∘ₗ
    ((LinearMap.fst A A A).comp (twistCoordsLinear τ)).rTensor T

/-- The θ coordinate on B ⊗[A] T. -/
def twistCoordDT : TwistRing τ ⊗[A] T →ₗ[A] T :=
  (TensorProduct.lid A T).toLinearMap ∘ₗ
    ((LinearMap.snd A A A).comp (twistCoordsLinear τ)).rTensor T

theorem twistCoordCT_tmul (b : TwistRing τ) (t : T) :
    twistCoordCT τ T (b ⊗ₜ[A] t) = (twistCoords τ b).1 • t := rfl

theorem twistCoordDT_tmul (b : TwistRing τ) (t : T) :
    twistCoordDT τ T (b ⊗ₜ[A] t) = (twistCoords τ b).2 • t := rfl

/-- Every z ∈ B ⊗[A] T is 1 ⊗ C(z) + θ ⊗ D(z). -/
theorem twistCoordsT_decomp (z : TwistRing τ ⊗[A] T) :
    (1 : TwistRing τ) ⊗ₜ[A] twistCoordCT τ T z + theta τ ⊗ₜ[A] twistCoordDT τ T z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero, add_zero]
  | tmul b t =>
    rw [twistCoordCT_tmul, twistCoordDT_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul,
      Algebra.smul_def, Algebra.smul_def, mul_one, twistCoords_spec]
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, add_add_add_comm, hx, hy]

/-- σ_T = σ ⊗ id_T on B ⊗[A] T. -/
def twistSigmaT : TwistRing τ ⊗[A] T →ₐ[A] TwistRing τ ⊗[A] T :=
  Algebra.TensorProduct.map (twistSigma τ) (AlgHom.id A T)

theorem twistCoordCT_sigmaT (z : TwistRing τ ⊗[A] T) :
    twistCoordCT τ T (twistSigmaT τ T z) = twistCoordCT τ T z - twistCoordDT τ T z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, sub_zero]
  | tmul b t =>
    rw [twistSigmaT, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, twistCoordCT_tmul,
      twistCoords_sigma, twistCoordCT_tmul, twistCoordDT_tmul, sub_smul]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel

theorem twistCoordDT_sigmaT (z : TwistRing τ ⊗[A] T) :
    twistCoordDT τ T (twistSigmaT τ T z) = -twistCoordDT τ T z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, neg_zero]
  | tmul b t =>
    rw [twistSigmaT, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, twistCoordDT_tmul,
      twistCoords_sigma, twistCoordDT_tmul, neg_smul]
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]

/-- **Fixed elements.** A σ_T-fixed element of B ⊗[A] T is 1 ⊗ t. -/
theorem twistSigmaT_fixed (z : TwistRing τ ⊗[A] T) (hz : twistSigmaT τ T z = z) :
    z = (1 : TwistRing τ) ⊗ₜ[A] twistCoordCT τ T z := by
  have hC := twistCoordCT_sigmaT τ T z
  rw [hz] at hC
  have hD : twistCoordDT τ T z = 0 := by linear_combination hC
  conv_lhs => rw [← twistCoordsT_decomp τ T z]
  rw [hD, TensorProduct.tmul_zero, add_zero]

/-- t ↦ 1 ⊗ t is injective. -/
theorem includeRightT_injective :
    Function.Injective (Algebra.TensorProduct.includeRight : T →ₐ[A] TwistRing τ ⊗[A] T) := by
  intro x y h
  have h' := congrArg (twistCoordCT τ T) h
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
    twistCoordCT_tmul, twistCoordCT_tmul, twistCoords_one, one_smul, one_smul] at h'
  exact h'

end Coords

section Points
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)] (r : affine (A := A) A ⟶ affine (A := A) O) (τ : A)
  (T : Type u) [CommRing T] [Algebra A T]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- The twisted action a ↦ σ_T(a) · r on points over B ⊗[A] T. -/
def twistPointActionT (a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O) :
    affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O :=
  (affineMap (twistSigmaT τ T) ≫ a) * (affineMap (Algebra.ofId A (TwistRing τ ⊗[A] T)) ≫ r)

/-- The base-changed coordinate map of a point over B ⊗[A] T: b ⊗ f ↦ (b ⊗ 1) · a(f). -/
def twistPointCoordinatesT (a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O) :
    TwistRing τ ⊗[A] O →ₐ[A] TwistRing τ ⊗[A] T :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.includeLeft : TwistRing τ →ₐ[A] TwistRing τ ⊗[A] T)
    (coordinates O a) (fun _ _ => Commute.all _ _)

theorem twistPointCoordinatesT_tmul
    (a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O) (b : TwistRing τ) (f : O) :
    twistPointCoordinatesT O τ T a (b ⊗ₜ[A] f) =
      (Algebra.TensorProduct.includeLeft : TwistRing τ →ₐ[A] TwistRing τ ⊗[A] T) b * coordinates O a f :=
  Algebra.TensorProduct.lift_tmul _ _ _ b f

theorem twistPointCoordinatesT_injective :
    Function.Injective (twistPointCoordinatesT O τ T) := by
  intro a a' h
  apply (coordinatesEquiv (A := A) O).injective
  change coordinates O a = coordinates O a'
  ext f
  have h1 := DFunLike.congr_fun h ((1 : TwistRing τ) ⊗ₜ[A] f)
  rw [twistPointCoordinatesT_tmul, twistPointCoordinatesT_tmul, map_one, one_mul, one_mul] at h1
  exact h1

theorem twistSigmaT_includeLeft_sigma (b : TwistRing τ) :
    twistSigmaT τ T ((Algebra.TensorProduct.includeLeft : TwistRing τ →ₐ[A] TwistRing τ ⊗[A] T) (twistSigma τ b)) =
      (Algebra.TensorProduct.includeLeft : TwistRing τ →ₐ[A] TwistRing τ ⊗[A] T) b := by
  simp only [Algebra.TensorProduct.includeLeft_apply, twistSigmaT, Algebra.TensorProduct.map_tmul,
    twistSigma_twistSigma, AlgHom.id_apply]

/-- On points over B ⊗[A] T, ι is the pullback of a ↦ σ_T(a) · r. -/
theorem twistPointCoordinatesT_action
    (a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O) :
    (twistSigmaT τ T).comp ((twistPointCoordinatesT O τ T a).comp (twistCoordinateAction O r τ)) =
      twistPointCoordinatesT O τ T (twistPointActionT O r τ T a) := by
  have hc : coordinates O (twistPointActionT O r τ T a) =
      ((twistSigmaT τ T).comp (coordinates O a)).comp (rightMulCoordinates O r) := by
    rw [twistPointActionT, coordinates_mul_point, coordinates_comp]
  refine Algebra.TensorProduct.ext' fun b f => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, twistCoordinateAction_tmul,
    twistPointCoordinatesT_tmul, twistPointCoordinatesT_tmul, hc, map_mul,
    twistSigmaT_includeLeft_sigma]
  all_goals rfl

theorem twistPointActionT_eq_self_iff
    (a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O) :
    twistPointActionT O r τ T a = a ↔
      (twistSigmaT τ T).comp ((twistPointCoordinatesT O τ T a).comp (twistCoordinateAction O r τ)) =
        twistPointCoordinatesT O τ T a := by
  rw [twistPointCoordinatesT_action]
  exact (twistPointCoordinatesT_injective O τ T).eq_iff.symm

/-- A fixed point sends every ι-fixed coordinate to an element 1 ⊗ t. -/
theorem twistPointActionT_fixed_eq
    (a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O)
    (ha : twistPointActionT O r τ T a = a) (c : TwistRing τ ⊗[A] O)
    (hc : c ∈ twistFixed (twistCoordinateAction O r τ)) :
    twistPointCoordinatesT O τ T a c =
      (1 : TwistRing τ) ⊗ₜ[A] twistCoordCT τ T (twistPointCoordinatesT O τ T a c) := by
  apply twistSigmaT_fixed
  have h := DFunLike.congr_fun ((twistPointActionT_eq_self_iff O r τ T a).mp ha) c
  rw [AlgHom.comp_apply, AlgHom.comp_apply, (mem_twistFixed _ c).mp hc] at h
  exact h

theorem twistPointCoordinatesT_mem_range
    (a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O)
    (ha : twistPointActionT O r τ T a = a) (s : twistDescendedRing O r τ) :
    twistPointCoordinatesT O τ T a s ∈
      (Algebra.TensorProduct.includeRight : T →ₐ[A] TwistRing τ ⊗[A] T).range :=
  (AlgHom.mem_range _).mpr ⟨_, (Algebra.TensorProduct.includeRight_apply _).trans
    (twistPointActionT_fixed_eq O r τ T a ha s s.2).symm⟩

/-- A fixed point over B ⊗[A] T gives a T-point of P = Spec S. -/
def twistFixedPointDescentT (a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O)
    (ha : twistPointActionT O r τ T a = a) : twistDescendedRing O r τ →ₐ[A] T :=
  (AlgEquiv.ofInjective (Algebra.TensorProduct.includeRight : T →ₐ[A] TwistRing τ ⊗[A] T)
      (includeRightT_injective τ T)).symm.toAlgHom.comp
    (((twistPointCoordinatesT O τ T a).comp (twistDescendedRing O r τ).val).codRestrict _
      (fun s => twistPointCoordinatesT_mem_range O r τ T a ha s))

/-- The evaluation triangle: 1 ⊗ (T-point of P) is the restriction of the point to S. -/
theorem twistFixedPointDescentT_spec
    (a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O)
    (ha : twistPointActionT O r τ T a = a) (s : twistDescendedRing O r τ) :
    Algebra.TensorProduct.includeRight (twistFixedPointDescentT O r τ T a ha s) =
      twistPointCoordinatesT O τ T a s := by
  have hf := includeRightT_injective τ T
  change Algebra.TensorProduct.includeRight ((AlgEquiv.ofInjective _ hf).symm
      ⟨twistPointCoordinatesT O τ T a s, twistPointCoordinatesT_mem_range O r τ T a ha s⟩) = _
  rw [← AlgEquiv.ofInjective_apply _ hf, AlgEquiv.apply_symm_apply]

/-- The B-algebra coordinate map id_B ⊗ φ of a T-point φ of P, read on B ⊗[A] O. -/
def twistDescendedPointCoordinatesT (hr : r * r = 1) (φ : twistDescendedRing O r τ →ₐ[A] T) :
    TwistRing τ ⊗[A] O →ₐ[TwistRing τ] TwistRing τ ⊗[A] T :=
  (Algebra.TensorProduct.map (AlgHom.id (TwistRing τ) (TwistRing τ)) φ).comp
    (twistDescendedBaseChangeEquiv O r τ D hr).symm.toAlgHom

theorem twistDescendedPointCoordinatesT_baseChange (hr : r * r = 1)
    (φ : twistDescendedRing O r τ →ₐ[A] T) (b : TwistRing τ) (s : twistDescendedRing O r τ) :
    twistDescendedPointCoordinatesT O r τ T D hr φ
        (twistDescendedBaseChangeMap O r τ (b ⊗ₜ[A] s)) = b ⊗ₜ[A] φ s := by
  have hsymm : (twistDescendedBaseChangeEquiv O r τ D hr).symm
      (twistDescendedBaseChangeMap O r τ (b ⊗ₜ[A] s)) = b ⊗ₜ[A] s :=
    (twistDescendedBaseChangeEquiv O r τ D hr).symm_apply_apply (b ⊗ₜ[A] s)
  show (Algebra.TensorProduct.map (AlgHom.id (TwistRing τ) (TwistRing τ)) φ)
      ((twistDescendedBaseChangeEquiv O r τ D hr).symm
        (twistDescendedBaseChangeMap O r τ (b ⊗ₜ[A] s))) = b ⊗ₜ[A] φ s
  rw [hsymm, Algebra.TensorProduct.map_tmul]
  all_goals rfl

theorem twistDescendedPointCoordinatesT_coe (hr : r * r = 1)
    (φ : twistDescendedRing O r τ →ₐ[A] T) (s : twistDescendedRing O r τ) :
    twistDescendedPointCoordinatesT O r τ T D hr φ (s : TwistRing τ ⊗[A] O) =
      (1 : TwistRing τ) ⊗ₜ[A] φ s := by
  have h1 : twistDescendedBaseChangeMap O r τ ((1 : TwistRing τ) ⊗ₜ[A] s) =
      (s : TwistRing τ ⊗[A] O) := by
    rw [twistDescendedBaseChangeMap_tmul, map_one, one_mul]
  rw [← h1, twistDescendedPointCoordinatesT_baseChange]

/-- The point of the group over B ⊗[A] T attached to a T-point φ of P. -/
def twistDescendedPointT (hr : r * r = 1) (φ : twistDescendedRing O r τ →ₐ[A] T) :
    affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O :=
  affineMap (((twistDescendedPointCoordinatesT O r τ T D hr φ).restrictScalars A).comp
    Algebra.TensorProduct.includeRight)

theorem twistDescendedPointT_coordinates (hr : r * r = 1)
    (φ : twistDescendedRing O r τ →ₐ[A] T) :
    twistPointCoordinatesT O τ T (twistDescendedPointT O r τ T D hr φ) =
      (twistDescendedPointCoordinatesT O r τ T D hr φ).restrictScalars A := by
  refine Algebra.TensorProduct.ext' fun b f => ?_
  have hbf : (b ⊗ₜ[A] f : TwistRing τ ⊗[A] O) =
      algebraMap (TwistRing τ) (TwistRing τ ⊗[A] O) b * ((1 : TwistRing τ) ⊗ₜ[A] f) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, Algebra.algebraMap_self_apply]
  rw [twistPointCoordinatesT_tmul, twistDescendedPointT, coordinates_affineMap, AlgHom.comp_apply,
    Algebra.TensorProduct.includeRight_apply, AlgHom.restrictScalars_apply,
    AlgHom.restrictScalars_apply, hbf, map_mul, AlgHom.commutes,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    Algebra.TensorProduct.includeLeft_apply]

/-- The point attached to a T-point of P is fixed: σ_T(a) · r = a. -/
theorem twistDescendedPointT_fixed (hr : r * r = 1) (φ : twistDescendedRing O r τ →ₐ[A] T) :
    twistPointActionT O r τ T (twistDescendedPointT O r τ T D hr φ) =
      twistDescendedPointT O r τ T D hr φ := by
  rw [twistPointActionT_eq_self_iff, twistDescendedPointT_coordinates]
  apply AlgHom.ext
  intro c
  obtain ⟨x, rfl⟩ := (twistDescendedBaseChangeMap_bijective O r τ D hr).2 c
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b s =>
    have hs : twistCoordinateAction O r τ (s : TwistRing τ ⊗[A] O) = s :=
      (mem_twistFixed _ _).mp s.2
    have hι : twistCoordinateAction O r τ (twistDescendedBaseChangeMap O r τ (b ⊗ₜ[A] s)) =
        twistDescendedBaseChangeMap O r τ (twistSigma τ b ⊗ₜ[A] s) := by
      rw [twistDescendedBaseChangeMap_tmul, twistDescendedBaseChangeMap_tmul, map_mul,
        twistCoordinateAction_algebraMap, hs]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hι, AlgHom.restrictScalars_apply,
      AlgHom.restrictScalars_apply, twistDescendedPointCoordinatesT_baseChange,
      twistDescendedPointCoordinatesT_baseChange, twistSigmaT, Algebra.TensorProduct.map_tmul,
      twistSigma_twistSigma, AlgHom.id_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The base-changed coordinate map sends the image of B to its image. -/
theorem twistPointCoordinatesT_algebraMap
    (a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O) (b : TwistRing τ) :
    twistPointCoordinatesT O τ T a (algebraMap (TwistRing τ) (TwistRing τ ⊗[A] O) b) =
      (Algebra.TensorProduct.includeLeft : TwistRing τ →ₐ[A] TwistRing τ ⊗[A] T) b := by
  rw [Algebra.TensorProduct.algebraMap_apply, twistPointCoordinatesT_tmul, map_one, mul_one,
    Algebra.algebraMap_self_apply]

include D in
/-- Two points over B ⊗[A] T agreeing on S are equal. -/
theorem twistPointT_eq_of_descended (hr : r * r = 1)
    {a a' : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O}
    (h : ∀ s : twistDescendedRing O r τ,
      twistPointCoordinatesT O τ T a s = twistPointCoordinatesT O τ T a' s) : a = a' := by
  apply twistPointCoordinatesT_injective O τ T
  apply AlgHom.ext
  intro c
  obtain ⟨x, rfl⟩ := (twistDescendedBaseChangeMap_bijective O r τ D hr).2 c
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b s =>
    rw [twistDescendedBaseChangeMap_tmul, map_mul, map_mul, twistPointCoordinatesT_algebraMap,
      twistPointCoordinatesT_algebraMap, h s]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem twistDescendedPointT_descent (hr : r * r = 1)
    (a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O)
    (ha : twistPointActionT O r τ T a = a) :
    twistDescendedPointT O r τ T D hr (twistFixedPointDescentT O r τ T a ha) = a :=
  twistPointT_eq_of_descended O r τ T D hr (fun s => by
    rw [twistDescendedPointT_coordinates, AlgHom.restrictScalars_apply,
      twistDescendedPointCoordinatesT_coe, ← Algebra.TensorProduct.includeRight_apply,
      twistFixedPointDescentT_spec])

theorem twistFixedPointDescentT_point (hr : r * r = 1) (φ : twistDescendedRing O r τ →ₐ[A] T) :
    twistFixedPointDescentT O r τ T (twistDescendedPointT O r τ T D hr φ)
      (twistDescendedPointT_fixed O r τ T D hr φ) = φ :=
  AlgHom.ext fun s => includeRightT_injective τ T (by
    rw [twistFixedPointDescentT_spec, twistDescendedPointT_coordinates,
      AlgHom.restrictScalars_apply, twistDescendedPointCoordinatesT_coe,
      Algebra.TensorProduct.includeRight_apply])

/-- **T-points of P.** A-algebra maps S → T correspond to points a of the group over B ⊗[A] T
with σ_T(a) · r = a. -/
def twistFixedPointEquivT (hr : r * r = 1) :
    {a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶ affine (A := A) O //
        twistPointActionT O r τ T a = a} ≃ (twistDescendedRing O r τ →ₐ[A] T) where
  toFun a := twistFixedPointDescentT O r τ T a.1 a.2
  invFun φ := ⟨twistDescendedPointT O r τ T D hr φ, twistDescendedPointT_fixed O r τ T D hr φ⟩
  left_inv a := Subtype.ext (twistDescendedPointT_descent O r τ T D hr a.1 a.2)
  right_inv φ := twistFixedPointDescentT_point O r τ T D hr φ

end Points

section Source
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)
  (T : Type u) [CommRing T] [Algebra A T]

/-- T-points of the same descended twist P correspond to points a of the same integral model over
B ⊗[A] T with σ_T(a) R = a. -/
def latticeTwistFixedPointEquivT :
    {a : affine (A := A) (TwistRing τ ⊗[A] T) ⟶
        affine (A := A) ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier //
      twistPointActionT _ (twistInvolutionIntegralLift D L t m) τ T a = a} ≃
      (latticeTwistDescendedRing D L t m τ →ₐ[A] T) :=
  twistFixedPointEquivT _ _ τ T D (twistInvolutionIntegralLift_mul_self D L t m)

end Source

end LocalDensityMass.BasedLattice
