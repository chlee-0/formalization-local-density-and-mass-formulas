import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Valued.LocallyCompact

/-! Whole left action descent and laws via the universal quotient covers. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
universe u v
namespace LocalDensityMass.QuotientLeftAction
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {E H X : C} [GrpObj E] (p : E ⟶ X) (j : H ⟶ E)

/-- The quotient pulled back to the action target E×X. -/
abbrev source := pullback p (snd E X)

/-- Multiply the retained first E parameter by the E lift. -/
def multiply : source p ⟶ E := (pullback.snd p (snd E X) ≫ fst E X) * pullback.fst p (snd E X)

def sender : source p ⟶ X := multiply p ≫ p

/-- Canonical map (g,e) to the entire quotient pullback. -/
def liftToQuotient {T : C} (g e : T ⟶ E) : T ⟶ source p :=
  pullback.lift e (lift g (e ≫ p)) (by simp only [lift_snd])

theorem liftToQuotient_projections {T : C} (g e : T ⟶ E) :
    liftToQuotient p g e ≫ pullback.fst p (snd E X) = e ∧
    liftToQuotient p g e ≫ pullback.snd p (snd E X) = lift g (e ≫ p) :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

/-- Associativity and the OLD right invariance prove whole invariance of the sender. -/
theorem sender_invariant (a : source p ⊗ H ⟶ source p)
    (ha : a ≫ pullback.fst p (snd E X) =
      (fst _ _ ≫ pullback.fst p (snd E X)) * (snd _ _ ≫ j))
    (hb : a ≫ pullback.snd p (snd E X) = fst _ _ ≫ pullback.snd p (snd E X))
    (hp : ∀ (T : C) (e : T ⟶ E) (h : T ⟶ H), (e * (h ≫ j)) ≫ p = e ≫ p) :
    a ≫ sender p = fst _ _ ≫ sender p := by
  unfold sender multiply
  rw [← Category.assoc,MonObj.comp_mul,← Category.assoc,ha,
    ← Category.assoc,hb,Category.assoc,← mul_assoc,hp]
  rw [MonObj.comp_mul]

/-- A whole descended sender retains the exact multiplication triangle. -/
theorem equivariant_tests (a : E ⊗ X ⟶ X)
    (ha : pullback.snd p (snd E X) ≫ a = sender p)
    {T : C} (g e : T ⟶ E) : lift g (e ≫ p) ≫ a = (g*e) ≫ p := by
  have h := congrArg (fun f => liftToQuotient p g e ≫ f) ha
  simpa only [sender,multiply,Category.assoc,MonObj.comp_mul,
    ← Category.assoc,(liftToQuotient_projections p g e).1,(liftToQuotient_projections p g e).2,lift_fst]
    using h

/-- Naturality is a whole morphism equation on every receiver. -/
theorem natural (a : E ⊗ X ⟶ X) {T S : C} (f : S ⟶ T) (g : T ⟶ E) (x : T ⟶ X) :
    f ≫ (lift g x ≫ a) = lift (f ≫ g) (f ≫ x) ≫ a := by
  rw [← Category.assoc,comp_lift]

variable (a : E ⊗ X ⟶ X)
  (ha : ∀ (T : C) (g e : T ⟶ E), lift g (e ≫ p) ≫ a = (g*e) ≫ p)
  (hep : ∀ (T : C) (x : T ⟶ X), Epi (pullback.snd p x))

include ha hep in
/-- Quotient pullbacks, not assumed global lifts, prove the whole unit law. -/
theorem one (T : C) (x : T ⟶ X) : lift (1 : T ⟶ E) x ≫ a = x := by
  letI := hep T x
  apply (cancel_epi (pullback.snd p x)).mp
  rw [natural,MonObj.comp_one,← pullback.condition,ha,one_mul]

include ha hep in
/-- The same cover proves whole multiplication on every scheme test. -/
theorem mul (T : C) (g h : T ⟶ E) (x : T ⟶ X) :
    lift (g*h) x ≫ a = lift g (lift h x ≫ a) ≫ a := by
  letI := hep T x
  apply (cancel_epi (pullback.snd p x)).mp
  rw [natural,MonObj.comp_mul,← pullback.condition,ha,natural,natural,← pullback.condition,ha,ha]
  rw [mul_assoc]

include ha hep in
/-- Both whole inverse cancellation equations follow on every receiver. -/
theorem inverse (T : C) (g : T ⟶ E) (x : T ⟶ X) :
    lift g⁻¹ (lift g x ≫ a) ≫ a = x ∧ lift g (lift g⁻¹ x ≫ a) ≫ a = x := by
  constructor
  · rw [← mul p a ha hep,inv_mul_cancel,one p a ha hep]
  · rw [← mul p a ha hep,mul_inv_cancel,one p a ha hep]

/-- Canonical whole source equivariance, with the group multiplication. -/
theorem equivariant_diagram (a : E ⊗ X ⟶ X)
    (ha : ∀ (T : C) (g e : T ⟶ E), lift g (e ≫ p) ≫ a = (g*e) ≫ p) :
    (E ◁ p) ≫ a = μ[E] ≫ p := by
  have h := ha (E ⊗ E) (fst E E) (snd E E)
  rw [← lift_whiskerLeft,lift_fst_snd,Category.id_comp] at h
  simpa only [Hom.mul_def,lift_fst_snd,Category.id_comp] using h

/-- A variable group point acts by a regular map on the entire product T×X. -/
def translation {T : C} (g : T ⟶ E) : T ⊗ X ⟶ T ⊗ X :=
  lift (fst T X) (lift (fst T X ≫ g) (snd T X) ≫ a)

theorem translation_projections {T : C} (g : T ⟶ E) :
    translation a g ≫ fst T X = fst T X ∧
    translation a g ≫ snd T X = lift (fst T X ≫ g) (snd T X) ≫ a :=
  ⟨lift_fst _ _,lift_snd _ _⟩

include ha hep in
theorem translation_one (T : C) : translation a (1 : T ⟶ E) = 𝟙 (T ⊗ X) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [(translation_projections a _).1,Category.id_comp]
  · rw [(translation_projections a _).2,MonObj.comp_one,one p a ha hep,Category.id_comp]

include ha hep in
/-- Exact LEFT order h*g, with the entire T projection retained. -/
theorem translation_comp {T : C} (g h : T ⟶ E) :
    translation a g ≫ translation a h = translation a (h*g) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,(translation_projections a _).1,(translation_projections a _).1,
      (translation_projections a _).1]
  · rw [Category.assoc,(translation_projections a _).2,natural,
      ← Category.assoc,(translation_projections a _).1,(translation_projections a _).2,
      ← mul p a ha hep,← MonObj.comp_mul,(translation_projections a _).2]

/-- Both inverse fields are regular maps on the same whole product T×X. -/
def translationIso {T : C} (g : T ⟶ E) : T ⊗ X ≅ T ⊗ X where
  hom := translation a g
  inv := translation a g⁻¹
  hom_inv_id := by rw [translation_comp p a ha hep,inv_mul_cancel,translation_one p a ha hep]
  inv_hom_id := by rw [translation_comp p a ha hep,mul_inv_cancel,translation_one p a ha hep]

end LocalDensityMass.QuotientLeftAction
