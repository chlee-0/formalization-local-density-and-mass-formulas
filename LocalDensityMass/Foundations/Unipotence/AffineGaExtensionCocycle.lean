import LocalDensityMass.Foundations.Unipotence.GaExtensionSectionCocycle
import LocalDensityMass.Foundations.Unipotence.TensorAdditiveCocycle
import LocalDensityMass.Foundations.Unipotence.GaExtensionSection

/-! Universal tensor coordinates of the section defect. No tensor
cocycle,polynomial cocycle, or degree certificate is received. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineGaExtensionCocycle
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
  {E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
local instance tensorCocycleGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (f : E ⟶ affine (A := k) R) [IsMonHom f]
  (i : AdditiveGroupScheme.object k ⟶ E) [IsMonHom i]
  (hk : IsPullback i (toUnit _) f η[affine (A := k) R])
  (s : affine (A := k) R ⟶ E) (hs : s ≫ f = 𝟙 _)

def tensorCocycle : R ⊗[k] R := GaExtensionSectionCocycle.scalar f i hk s hs
  (affineMap Algebra.TensorProduct.includeLeft) (affineMap Algebra.TensorProduct.includeRight)

theorem tensorCocycle_evaluate {T : Type u} [CommRing T] [Algebra k T] (a b : R →ₐ[k] T) :
    Algebra.TensorProduct.productMap a b (tensorCocycle R f i hk s hs) =
      GaExtensionSectionCocycle.scalar f i hk s hs (affineMap a) (affineMap b) := by
  have hn := GaExtensionSectionCocycle.scalar_comp f i hk s hs (Algebra.TensorProduct.productMap a b)
    (affineMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R))
    (affineMap (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R))
  have hl : (Algebra.TensorProduct.productMap a b).comp Algebra.TensorProduct.includeLeft = a := by ext x; simp
  have hr : (Algebra.TensorProduct.productMap a b).comp Algebra.TensorProduct.includeRight = b := by ext x; simp
  simpa only [tensorCocycle,← affineMap_comp,hl,hr] using hn

omit [GrpObj E] [IsMonHom f] [IsMonHom i] in
def mulCoordinates {T : Type u} [CommRing T] [Algebra k T] (a b : R →ₐ[k] T) : R →ₐ[k] T :=
  (Algebra.TensorProduct.productMap a b).comp (comultiplication (A := k) R)

theorem point_mul {T : Type u} [CommRing T] [Algebra k T] (a b : R →ₐ[k] T) :
    affineMap (mulCoordinates R a b) = affineMap a * affineMap b := by
  have h := coordinates_mul R (affineMap a) (affineMap b)
  have hp : Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _) =
      Algebra.TensorProduct.productMap a b := by
    apply AlgHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw]
    | tmul x y => simp [Algebra.TensorProduct.productMap_apply_tmul]
  rw [coordinates_affineMap,coordinates_affineMap,hp] at h
  rw [mulCoordinates,← h,affineMap_coordinates]

theorem point_one : affineMap ((Algebra.ofId k R).comp (counit (A := k) R)) =
    (1 : affine (A := k) R ⟶ affine (A := k) R) := by
  rw [← coordinates_one R,affineMap_coordinates]

/-- All FOUR whole tensor maps are the three universal pair evaluations. -/
theorem four_faces (z : R ⊗[k] R) :
    let a : R →ₐ[k] (R ⊗[k] R) ⊗[k] R := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
    let b : R →ₐ[k] (R ⊗[k] R) ⊗[k] R := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
    let c : R →ₐ[k] (R ⊗[k] R) ⊗[k] R := Algebra.TensorProduct.includeRight
    TensorAdditiveCocycle.yz z = Algebra.TensorProduct.productMap b c z ∧
    TensorAdditiveCocycle.addZ (comultiplication (A := k) R) z =
      Algebra.TensorProduct.productMap (mulCoordinates R a b) c z ∧
    TensorAdditiveCocycle.xAdd (comultiplication (A := k) R) z =
      Algebra.TensorProduct.productMap a (mulCoordinates R b c) z ∧
    TensorAdditiveCocycle.xy z = Algebra.TensorProduct.productMap a b z := by
  dsimp only
  let a : R →ₐ[k] (R ⊗[k] R) ⊗[k] R := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let b : R →ₐ[k] (R ⊗[k] R) ⊗[k] R := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let c : R →ₐ[k] (R ⊗[k] R) ⊗[k] R := Algebra.TensorProduct.includeRight
  have hab : Algebra.TensorProduct.productMap a b =
      (Algebra.TensorProduct.includeLeft : R ⊗[k] R →ₐ[k] (R ⊗[k] R) ⊗[k] R) := by
    apply AlgHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw]
    | tmul x y => simp [a,b,Algebra.TensorProduct.productMap_apply_tmul,Algebra.TensorProduct.tmul_mul_tmul]
  have hr (x : R) (t : R ⊗[k] R) :
      (Algebra.TensorProduct.assoc k k k R R R).symm.toAlgHom (x ⊗ₜ[k] t) =
        a x * Algebra.TensorProduct.productMap b c t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t v ht hv => simp only [TensorProduct.tmul_add,map_add,ht,hv,mul_add]
    | tmul y w => simp [a,b,c,Algebra.TensorProduct.productMap_apply_tmul,Algebra.TensorProduct.tmul_mul_tmul]
  refine ⟨rfl,?_,?_,?_⟩
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw]
    | tmul x y =>
      change (comultiplication (A := k) R x) ⊗ₜ[k] y =
        Algebra.TensorProduct.productMap a b (comultiplication (A := k) R x) * c y
      rw [hab]
      simp [c,Algebra.TensorProduct.tmul_mul_tmul]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw]
    | tmul x y => simpa only [TensorAdditiveCocycle.xAdd,AlgHom.comp_apply,
        Algebra.TensorProduct.map_tmul,AlgHom.id_apply,Algebra.TensorProduct.productMap_apply_tmul,
        mulCoordinates,a,b,c,AlgHom.comp_apply] using hr x (comultiplication (A := k) R y)
  · change Algebra.TensorProduct.includeLeft z = Algebra.TensorProduct.productMap a b z
    rw [hab]

theorem tensorCocycle_defect [IsCommMonObj E] :
    TensorAdditiveCocycle.defect (comultiplication (A := k) R) (tensorCocycle R f i hk s hs) = 0 := by
  let a : R →ₐ[k] (R ⊗[k] R) ⊗[k] R := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let b : R →ₐ[k] (R ⊗[k] R) ⊗[k] R := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let c : R →ₐ[k] (R ⊗[k] R) ⊗[k] R := Algebra.TensorProduct.includeRight
  obtain ⟨h1,h2,h3,h4⟩ := four_faces (k := k) R (tensorCocycle R f i hk s hs)
  rw [TensorAdditiveCocycle.defect,h1,h2,h3,h4,
    tensorCocycle_evaluate,tensorCocycle_evaluate,tensorCocycle_evaluate,tensorCocycle_evaluate,
    point_mul,point_mul]
  have h := GaExtensionSectionCocycle.scalar_cocycle f i hk s hs (affineMap a) (affineMap b) (affineMap c)
  linear_combination h

theorem tensorCocycle_flip [IsCommMonObj E] :
    TensorAdditiveCocycle.flip (tensorCocycle R f i hk s hs) = tensorCocycle R f i hk s hs := by
  have he : TensorAdditiveCocycle.flip (k := k) (R := R) =
      Algebra.TensorProduct.productMap Algebra.TensorProduct.includeRight Algebra.TensorProduct.includeLeft := by
    apply AlgHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw]
    | tmul x y => simp [TensorAdditiveCocycle.flip,Algebra.TensorProduct.productMap_apply_tmul,Algebra.TensorProduct.tmul_mul_tmul]
  rw [he,tensorCocycle_evaluate,GaExtensionSectionCocycle.scalar_symm]
  rfl

variable (hu : η[affine (A := k) R] ≫ s = η[E])
include hu in
theorem tensorCocycle_leftUnit : TensorAdditiveCocycle.leftUnit (counit (A := k) R)
    (tensorCocycle R f i hk s hs) = 0 := by
  rw [TensorAdditiveCocycle.leftUnit,tensorCocycle_evaluate,point_one]
  exact GaExtensionSectionCocycle.scalar_one_left f i hk s hs hu _

include hu in
theorem tensorCocycle_rightUnit : TensorAdditiveCocycle.rightUnit (counit (A := k) R)
    (tensorCocycle R f i hk s hs) = 0 := by
  rw [TensorAdditiveCocycle.rightUnit,tensorCocycle_evaluate,point_one]
  exact GaExtensionSectionCocycle.scalar_one_right f i hk s hs hu _

include hu in
/-- Tensor is normalized symmetric. No cocycle equation is an input. -/
theorem normalized [IsCommMonObj E] :
    TensorAdditiveCocycle.Normalized (comultiplication (A := k) R) (counit (A := k) R)
      (tensorCocycle R f i hk s hs) :=
  ⟨tensorCocycle_defect R f i hk s hs,tensorCocycle_flip R f i hk s hs,
    tensorCocycle_leftUnit R f i hk s hs hu,tensorCocycle_rightUnit R f i hk s hs hu⟩
end LocalDensityMass.AffineGaExtensionCocycle

namespace LocalDensityMass.AffineGaExtensionOwnCocycle
open AffineEtaleReduction AffineGaExtensionDescent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance ownCocycleGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
  [IsCommMonObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) R S)]
  (i : AdditiveGroupScheme.object k ⟶ affine (A := k) S) [IsMonHom i]
  (hk : IsPullback i (toUnit _) (projection (k := k) R S) η[affine (A := k) R])
  [Module.FaithfullyFlat R S]

def tensorCocycle : R ⊗[k] R := AffineGaExtensionCocycle.tensorCocycle R (projection (k := k) R S) i hk
  (AffineGaExtensionSection.schemeSection R S i hk) (AffineGaExtensionSection.section_projection R S i hk)

theorem normalized : TensorAdditiveCocycle.Normalized (comultiplication (A := k) R) (counit (A := k) R)
    (tensorCocycle R S i hk) :=
  AffineGaExtensionCocycle.normalized R (projection (k := k) R S) i hk
    (AffineGaExtensionSection.schemeSection R S i hk) (AffineGaExtensionSection.section_projection R S i hk)
    (AffineGaExtensionSection.section_unit R S i hk)
end LocalDensityMass.AffineGaExtensionOwnCocycle
