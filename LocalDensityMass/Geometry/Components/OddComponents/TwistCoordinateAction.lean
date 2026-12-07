import LocalDensityMass.Geometry.Components.OddComponents.TwistGaloisDescent
import LocalDensityMass.Geometry.Components.OddComponents.TwistIdentityPoint

/-! Coordinate descent in `lem:auxiliary-plane-twist` along the map
a ↦ σ(a)R on (G_M)_{A^(2)}.

Generic part. Let O be the coordinate ring of an affine A-group scheme and r an A-point.
* Right multiplication by r is the group-scheme morphism g ↦ g · r (`rightMulHom`); its
 coordinate endomorphism is `rightMulCoordinates`. For every A-algebra T and T-point x,
 the point x · r_T has coordinates (coordinates x) ∘ rightMulCoordinates (r_T is r pulled back
 along the unique A-algebra map A → T). If r · r = 1, the coordinate map squares to the identity.
* Let B = TwistRing τ and σ = twistSigma τ. The coordinate ring of the base change is
 B ⊗[A] O (B on the left). The action ι = σ ⊗ rightMulCoordinates is an A-algebra map,
 σ-semilinear on B, and ι ∘ ι = id when r · r = 1.
* On B-points a of the group, ι is the pullback of a ↦ σ(a) · r_B: with â = id_B ⊗ a the
 base-changed coordinate map, σ ∘ â ∘ ι is the coordinate map of σ(a) · r_B. The point a is
 fixed (σ(a) · r_B = a) iff σ ∘ â ∘ ι = â; then â sends every ι-fixed coordinate into the
 image of A.
* With δ = 2θ + 1 a unit (dyadic base), the descent `twistDescentEquiv` gives
 (B ⊗[A] O)^ι ⊗[A] B ≅ B ⊗[A] O, with its evaluation triangle s ⊗ b ↦ s · b.

Source instance. O is the coordinate ring of the same integral model stage
`(multiHyperbolicSum D L t).geometricDilatationStage D m` (smooth at a terminal stage, see
`geometricDilatationStage_smooth_of_initial_le`) and r is the same integral lift
`twistInvolutionIntegralLift` of the involution R, with R · R = 1. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory

section RightMul
variable {A : Type u} [CommRing A] (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)] (r : affine (A := A) A ⟶ affine (A := A) O)

/-- Every point composed with the structure map is the structure map of its test ring. -/
theorem comp_affineMap_ofId {T : Type u} [CommRing T] [Algebra A T]
    (x : affine (A := A) T ⟶ affine (A := A) O) :
    x ≫ affineMap (Algebra.ofId A O) = affineMap (Algebra.ofId A T) := by
  conv_lhs => rw [← affineMap_coordinates O x]
  rw [← affineMap_comp,
    Subsingleton.elim ((coordinates O x).comp (Algebra.ofId A O)) (Algebra.ofId A T)]

/-- Right multiplication by the A-point r, as a morphism of the group scheme. -/
def rightMulHom : affine (A := A) O ⟶ affine (A := A) O :=
  𝟙 _ * (affineMap (Algebra.ofId A O) ≫ r)

/-- On T-points, right multiplication is x ↦ x · r_T. -/
theorem comp_rightMulHom {T : Type u} [CommRing T] [Algebra A T]
    (x : affine (A := A) T ⟶ affine (A := A) O) :
    x ≫ rightMulHom O r = x * (affineMap (Algebra.ofId A T) ≫ r) := by
  rw [rightMulHom, MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_affineMap_ofId]

/-- The literal coordinate endomorphism of right multiplication by r. -/
def rightMulCoordinates : O →ₐ[A] O := coordinates O (rightMulHom O r)

/-- The coordinates of x · r_T are the coordinates of x composed with the right action. -/
theorem coordinates_mul_point {T : Type u} [CommRing T] [Algebra A T]
    (x : affine (A := A) T ⟶ affine (A := A) O) :
    coordinates O (x * (affineMap (Algebra.ofId A T) ≫ r)) =
      (coordinates O x).comp (rightMulCoordinates O r) := by
  rw [← comp_rightMulHom]
  conv_lhs => rw [← affineMap_coordinates O x]
  exact coordinates_comp O (coordinates O x) (rightMulHom O r)

/-- If r · r = 1, the coordinate right action squares to the identity. -/
theorem rightMulCoordinates_comp_self (hr : r * r = 1) :
    (rightMulCoordinates O r).comp (rightMulCoordinates O r) = AlgHom.id A O := by
  have h1 : affineMap (AlgHom.id A O) * (affineMap (Algebra.ofId A O) ≫ r) *
      (affineMap (Algebra.ofId A O) ≫ r) = affineMap (AlgHom.id A O) := by
    rw [mul_assoc, ← MonObj.comp_mul, hr, MonObj.comp_one, mul_one]
  have h2 := congrArg (coordinates O) h1
  rw [coordinates_mul_point, coordinates_mul_point, coordinates_affineMap] at h2
  rwa [AlgHom.id_comp] at h2

end RightMul

section Twist
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  (O : Type u) [CommRing O] [Algebra A O]
  [GrpObj (affine (A := A) O)] (r : affine (A := A) A ⟶ affine (A := A) O) (τ : A)

/-- The A-point r is σ-fixed after base change to B: σ(r_B) = r_B. -/
theorem twistSigma_basePoint :
    affineMap (twistSigma τ) ≫ (affineMap (Algebra.ofId A (TwistRing τ)) ≫ r) =
      affineMap (Algebra.ofId A (TwistRing τ)) ≫ r := by
  rw [← Category.assoc, ← affineMap_comp,
    Subsingleton.elim ((twistSigma τ).comp (Algebra.ofId A (TwistRing τ)))
      (Algebra.ofId A (TwistRing τ))]

/-- The twisted point action a ↦ σ(a) · r_B on B-points. -/
def twistPointAction (a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O) :
    affine (A := A) (TwistRing τ) ⟶ affine (A := A) O :=
  (affineMap (twistSigma τ) ≫ a) * (affineMap (Algebra.ofId A (TwistRing τ)) ≫ r)

/-- The coordinate action ι = σ ⊗ (right multiplication by r) on B ⊗[A] O. -/
def twistCoordinateAction : TwistRing τ ⊗[A] O →ₐ[A] TwistRing τ ⊗[A] O :=
  Algebra.TensorProduct.map (twistSigma τ) (rightMulCoordinates O r)

theorem twistCoordinateAction_tmul (b : TwistRing τ) (f : O) :
    twistCoordinateAction O r τ (b ⊗ₜ[A] f) = twistSigma τ b ⊗ₜ[A] rightMulCoordinates O r f :=
  Algebra.TensorProduct.map_tmul _ _ b f

/-- ι is σ-semilinear on the image of B. -/
theorem twistCoordinateAction_algebraMap (b : TwistRing τ) :
    twistCoordinateAction O r τ (algebraMap (TwistRing τ) (TwistRing τ ⊗[A] O) b) =
      algebraMap (TwistRing τ) (TwistRing τ ⊗[A] O) (twistSigma τ b) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    twistCoordinateAction_tmul, map_one]
  all_goals rfl

/-- ι is an involution when r · r = 1. -/
theorem twistCoordinateAction_involutive (hr : r * r = 1) (c : TwistRing τ ⊗[A] O) :
    twistCoordinateAction O r τ (twistCoordinateAction O r τ c) = c := by
  induction c using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b f =>
    rw [twistCoordinateAction_tmul, twistCoordinateAction_tmul, twistSigma_twistSigma,
      ← AlgHom.comp_apply (rightMulCoordinates O r) (rightMulCoordinates O r) f,
      rightMulCoordinates_comp_self O r hr, AlgHom.id_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The base-changed coordinate map of a B-point a: b ⊗ f ↦ b · a(f). -/
def twistPointCoordinates (a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O) :
    TwistRing τ ⊗[A] O →ₐ[A] TwistRing τ :=
  Algebra.TensorProduct.lift (AlgHom.id A (TwistRing τ)) (coordinates O a)
    (fun _ _ => Commute.all _ _)

theorem twistPointCoordinates_tmul (a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O)
    (b : TwistRing τ) (f : O) :
    twistPointCoordinates O τ a (b ⊗ₜ[A] f) = b * coordinates O a f :=
  Algebra.TensorProduct.lift_tmul _ _ _ b f

/-- The base-changed coordinate map determines the point. -/
theorem twistPointCoordinates_injective : Function.Injective (twistPointCoordinates O τ) := by
  intro a a' h
  apply (coordinatesEquiv (A := A) O).injective
  change coordinates O a = coordinates O a'
  ext f
  have h1 := DFunLike.congr_fun h ((1 : TwistRing τ) ⊗ₜ[A] f)
  rw [twistPointCoordinates_tmul, twistPointCoordinates_tmul, one_mul, one_mul] at h1
  exact h1

/-- On B-points, ι is the pullback of a ↦ σ(a) · r_B (right multiplication, B on the left). -/
theorem twistPointCoordinates_action (a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O) :
    (twistSigma τ).comp ((twistPointCoordinates O τ a).comp (twistCoordinateAction O r τ)) =
      twistPointCoordinates O τ (twistPointAction O r τ a) := by
  have hc : coordinates O (twistPointAction O r τ a) =
      ((twistSigma τ).comp (coordinates O a)).comp (rightMulCoordinates O r) := by
    rw [twistPointAction, coordinates_mul_point, coordinates_comp]
  refine Algebra.TensorProduct.ext' fun b f => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, twistCoordinateAction_tmul, twistPointCoordinates_tmul,
    twistPointCoordinates_tmul, hc, map_mul, twistSigma_twistSigma]
  all_goals rfl

/-- A B-point is fixed by the twisted action iff its coordinate map is ι-equivariant. -/
theorem twistPointAction_eq_self_iff (a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O) :
    twistPointAction O r τ a = a ↔
      (twistSigma τ).comp ((twistPointCoordinates O τ a).comp (twistCoordinateAction O r τ)) =
        twistPointCoordinates O τ a := by
  rw [twistPointCoordinates_action]
  exact (twistPointCoordinates_injective O τ).eq_iff.symm

/-- A fixed B-point sends every ι-fixed coordinate into the image of A. -/
theorem twistPointAction_fixed_mem_range (a : affine (A := A) (TwistRing τ) ⟶ affine (A := A) O)
    (ha : twistPointAction O r τ a = a) (c : TwistRing τ ⊗[A] O)
    (hc : c ∈ twistFixed (twistCoordinateAction O r τ)) :
    ∃ x : A, algebraMap A (TwistRing τ) x = twistPointCoordinates O τ a c := by
  rw [← twistSigma_eq_self_iff]
  have h := DFunLike.congr_fun ((twistPointAction_eq_self_iff O r τ a).mp ha) c
  rw [AlgHom.comp_apply, AlgHom.comp_apply, (mem_twistFixed _ c).mp hc] at h
  exact h

variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- The accepted same-root-ring descent applied to ι: (B ⊗[A] O)^ι ⊗[A] B ≅ B ⊗[A] O. -/
def twistCoordinateDescentEquiv (hr : r * r = 1) :
    twistFixed (twistCoordinateAction O r τ) ⊗[A] TwistRing τ ≃ₐ[A] TwistRing τ ⊗[A] O :=
  twistDescentEquiv τ (isUnit_twistDelta τ D) (twistCoordinateAction O r τ)
    (twistCoordinateAction_algebraMap O r τ) (twistCoordinateAction_involutive O r τ hr)

/-- The evaluation triangle s ⊗ b ↦ s · b of the descent isomorphism. -/
theorem twistCoordinateDescentEquiv_tmul (hr : r * r = 1)
    (s : twistFixed (twistCoordinateAction O r τ)) (b : TwistRing τ) :
    twistCoordinateDescentEquiv O r τ D hr (s ⊗ₜ[A] b) =
      (s : TwistRing τ ⊗[A] O) * algebraMap (TwistRing τ) (TwistRing τ ⊗[A] O) b :=
  twistDescentEquiv_tmul τ (isUnit_twistDelta τ D) (twistCoordinateAction O r τ)
    (twistCoordinateAction_algebraMap O r τ) (twistCoordinateAction_involutive O r τ hr) s b

end Twist

section Source
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

/-- The descent datum on the coordinate ring of the same integral model stage of M, base-changed
to B: b ⊗ f ↦ σ(b) ⊗ ρ_R(f), with R the same integral lift of the involution. -/
def latticeTwistCoordinateAction :
    TwistRing τ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier →ₐ[A]
      TwistRing τ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier :=
  twistCoordinateAction _ (twistInvolutionIntegralLift D L t m) τ

theorem twistCoordinateAction_dilatation_involutive
    (c : TwistRing τ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier) :
    latticeTwistCoordinateAction D L t m τ (latticeTwistCoordinateAction D L t m τ c) = c :=
  twistCoordinateAction_involutive _ _ τ (twistInvolutionIntegralLift_mul_self D L t m) c

/-- On B-points a of the integral model, the datum is the pullback of a ↦ σ(a)R. -/
theorem twistPointCoordinates_dilatation_action
    (a : affine (A := A) (TwistRing τ) ⟶
      affine (A := A) ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier) :
    (twistSigma τ).comp ((twistPointCoordinates _ τ a).comp
        (latticeTwistCoordinateAction D L t m τ)) =
      twistPointCoordinates _ τ (twistPointAction _ (twistInvolutionIntegralLift D L t m) τ a) :=
  twistPointCoordinates_action _ _ τ a

/-- A B-point a satisfies σ(a)R = a iff its coordinate map is equivariant for the datum. -/
theorem twistPointAction_dilatation_eq_self_iff
    (a : affine (A := A) (TwistRing τ) ⟶
      affine (A := A) ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier) :
    twistPointAction _ (twistInvolutionIntegralLift D L t m) τ a = a ↔
      (twistSigma τ).comp ((twistPointCoordinates _ τ a).comp
        (latticeTwistCoordinateAction D L t m τ)) = twistPointCoordinates _ τ a :=
  twistPointAction_eq_self_iff _ _ τ a

/-- The descended coordinate isomorphism for the same integral model and the same R. -/
def latticeTwistCoordinateDescentEquiv :
    twistFixed (latticeTwistCoordinateAction D L t m τ) ⊗[A] TwistRing τ ≃ₐ[A]
      TwistRing τ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier :=
  twistCoordinateDescentEquiv _ (twistInvolutionIntegralLift D L t m) τ D
    (twistInvolutionIntegralLift_mul_self D L t m)

theorem twistCoordinateDescentEquiv_dilatation_tmul
    (s : twistFixed (latticeTwistCoordinateAction D L t m τ)) (b : TwistRing τ) :
    latticeTwistCoordinateDescentEquiv D L t m τ (s ⊗ₜ[A] b) =
      (s : TwistRing τ ⊗[A] ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier) *
        algebraMap (TwistRing τ) _ b :=
  twistCoordinateDescentEquiv_tmul _ _ τ D (twistInvolutionIntegralLift_mul_self D L t m) s b

end Source

end LocalDensityMass.BasedLattice
