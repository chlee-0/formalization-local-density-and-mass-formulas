import LocalDensityMass.Foundations.Representations.RepresentationFieldAction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Universal forward/inverse coefficient ideal for a subspace.
All annihilator functionals and every scalar receiver retain whole equations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction FiniteCoordinateSubcomodule
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b) (W : Submodule k V)

/-- Both point arrays, with the same inverse point. -/
def directionPoint {T : Type u} [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ G) (d : Bool) : affine (A := k) T ⟶ G :=
  if d then p⁻¹ else p

/-- Universal matrix coefficient against an annihilator. -/
def subspaceCoefficient (d : Bool) (v : W) (φ : W.dualAnnihilator) : coordinateRing G :=
  slice φ.val (operators G b r (coordinateRing G) (directionPoint G (universalPoint G) d) (1 ⊗ₜ[k] v.val))

/-- Whole ideal. No finite equations,ideal or stabilizer certificate supplied. -/
def subspaceIdeal : Ideal (coordinateRing G) :=
  Ideal.span (Set.range (fun z : Bool × W × W.dualAnnihilator => subspaceCoefficient G b r W z.1 z.2.1 z.2.2))

/-- Every coefficient is in the entire defining ideal. -/
theorem subspaceCoefficient_mem (d : Bool) (v : W) (φ : W.dualAnnihilator) :
    subspaceCoefficient G b r W d v φ ∈ subspaceIdeal G b r W :=
  Ideal.subset_span ⟨(d,v,φ),rfl⟩

/-- Whole contraction commutes with every scalar map. -/
theorem slice_scalarMap {R T : Type u} [CommRing R] [Algebra k R]
    [CommRing T] [Algebra k T] (f : R →ₐ[k] T) (φ : V →ₗ[k] k) (z : R ⊗[k] V) :
    slice φ (ScalarExtension.map f z) = f (slice φ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v => simp only [ScalarExtension.map_tmul,slice_tmul,map_smul]

/-- Every receiver sees the same forward/inverse coefficient equation. -/
theorem subspaceCoefficient_evaluate (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ G) (d : Bool) (v : W) (φ : W.dualAnnihilator) :
    coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)
      (subspaceCoefficient G b r W d v φ) =
      slice φ.val (operators G b r T (directionPoint G p d) (1 ⊗ₜ[k] v.val)) := by
  let f := coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)
  have hf : affineMap f ≫ universalPoint G = p := point_universal G T p
  have he : affineMap f ≫ directionPoint G (universalPoint G) d = directionPoint G p d := by
    cases d <;> simp only [directionPoint,Bool.false_eq_true,if_false,if_true,
      GrpObj.comp_inv,hf]
  have h := operators_natural_tmul G b r f (directionPoint G (universalPoint G) d) v.val
  rw [he] at h
  have hs := congrArg (slice φ.val) h
  rw [slice_scalarMap] at hs
  exact hs

/-- Killing the whole ideal is exactly killing every coefficient. -/
theorem subspaceIdeal_le_ker_iff (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ G) :
    subspaceIdeal G b r W ≤ RingHom.ker
      (coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom ↔
    ∀ (d : Bool) (v : W) (φ : W.dualAnnihilator),
      slice φ.val (operators G b r T (directionPoint G p d) (1 ⊗ₜ[k] v.val)) = 0 := by
  rw [subspaceIdeal,Ideal.span_le]
  constructor
  · intro h d v φ
    have he := h (Set.mem_range_self (d,v,φ))
    change coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)
      (subspaceCoefficient G b r W d v φ) = 0 at he
    rwa [subspaceCoefficient_evaluate] at he
  · intro h x hx
    obtain ⟨⟨d,v,φ⟩,rfl⟩ := hx
    change coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)
      (subspaceCoefficient G b r W d v φ) = 0
    rw [subspaceCoefficient_evaluate]
    exact h d v φ

/-- Field tensor-unit comparison retains every coefficient. -/
theorem subspaceCoefficient_field (p : affine (A := k) k ⟶ G)
    (d : Bool) (v : W) (φ : W.dualAnnihilator) :
    coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)
      (subspaceCoefficient G b r W d v φ) = φ.val (fieldOperators G b r (directionPoint G p d) v.val) := by
  rw [subspaceCoefficient_evaluate,fieldOperators_tmul,slice_tmul]
  exact mul_one _

/-- The intrinsic annihilator equations detect whole subspace membership. -/
theorem subspaceIdeal_field_iff (p : affine (A := k) k ⟶ G) :
    subspaceIdeal G b r W ≤ RingHom.ker
      (coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom ↔
    (∀ v ∈ W, fieldOperators G b r p v ∈ W) ∧
      (∀ v ∈ W, fieldOperators G b r p⁻¹ v ∈ W) := by
  rw [subspaceIdeal_le_ker_iff]
  have he (d : Bool) (v : W) (φ : W.dualAnnihilator) :
      slice φ.val (operators G b r k (directionPoint G p d) (1 ⊗ₜ[k] v.val)) =
        φ.val (fieldOperators G b r (directionPoint G p d) v.val) := by
    rw [fieldOperators_tmul,slice_tmul]
    exact mul_one _
  simp only [he]
  constructor
  · intro h
    constructor
    · intro v hv
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
      intro φ hφ
      exact h false ⟨v,hv⟩ ⟨φ,hφ⟩
    · intro v hv
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
      intro φ hφ
      exact h true ⟨v,hv⟩ ⟨φ,hφ⟩
  · rintro ⟨hf,hi⟩ d v φ
    cases d
    · exact (Submodule.mem_dualAnnihilator φ.val).mp φ.property _ (hf v.val v.property)
    · exact (Submodule.mem_dualAnnihilator φ.val).mp φ.property _ (hi v.val v.property)
end LocalDensityMass.SchemeLinear
