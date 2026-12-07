import LocalDensityMass.Foundations.Unipotence.GaExtensionDifference
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap
import LocalDensityMass.Foundations.Unipotence.AdditiveDescentCocycle
import Mathlib.Tactic.LinearCombination

/-! The Ga-extension group diagrams produce their whole tensor
one-cocycle and a descended difference coordinate. Polynomial bijectivity
and a source extension are not supplied or asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.GaExtensionDifference
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance scalarGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  (f : E ⟶ H) [IsMonHom f] (i : AdditiveGroupScheme.object k ⟶ E) [IsMonHom i]
  (hk : IsPullback i (toUnit _) f η[H])
variable {T : Type u} [CommRing T] [Algebra k T]

def scalarValue (p q : affine (A := k) T ⟶ E) (h : p ≫ f = q ≫ f) : T :=
  coordinates (AdditiveGroupScheme.Ring k) (difference f i hk p q h) (AdditiveGroupScheme.coordinate k)

theorem scalar_global (p q : affine (A := k) T ⟶ E) (h : p ≫ f = q ≫ f) :
    value f i hk p q h = (NaiveOrthogonal.affineOverHomEquiv T (affine (A := k) T) (𝟙 _))
      (scalarValue f i hk p q h) := by
  change (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) _
    (difference f i hk p q h)) (AdditiveGroupScheme.coordinate k) = _
  rw [← affineMap_coordinates (AdditiveGroupScheme.Ring k) (difference f i hk p q h),
    AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap]
  rfl

theorem scalar_cocycle (p q r : affine (A := k) T ⟶ E)
    (hpq : p ≫ f = q ≫ f) (hqr : q ≫ f = r ≫ f) :
    scalarValue f i hk p q hpq + scalarValue f i hk q r hqr =
      scalarValue f i hk p r (hpq.trans hqr) := by
  apply AffinePrimitiveAdditiveMap.coeff_injective (k := k) T
  rw [map_add,← scalar_global,← scalar_global,← scalar_global]
  exact value_cocycle f i hk p q r hpq hqr

theorem scalar_comp {U : Type u} [CommRing U] [Algebra k U]
    (φ : T →ₐ[k] U) (p q : affine (A := k) T ⟶ E) (h : p ≫ f = q ≫ f) :
    φ (scalarValue f i hk p q h) = scalarValue f i hk (affineMap φ ≫ p) (affineMap φ ≫ q)
      (by simpa only [Category.assoc] using congrArg (fun t => affineMap φ ≫ t) h) := by
  unfold scalarValue
  rw [← difference_comp,coordinates_comp]
  rfl
end LocalDensityMass.GaExtensionDifference

namespace LocalDensityMass.AffineGaExtensionDescent
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
  (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
local instance scalarGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

def projection : affine (A := k) S ⟶ affine (A := k) R := affineMap (IsScalarTower.toAlgHom k R S)
variable [IsMonHom (projection (k := k) R S)]
  (i : AdditiveGroupScheme.object k ⟶ affine (A := k) S) [IsMonHom i]
  (hk : IsPullback i (toUnit _) (projection (k := k) R S) η[affine (A := k) R])
variable {T U : Type u} [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower k R T]
  [CommRing U] [Algebra R U] [Algebra k U] [IsScalarTower k R U]

def point (a : S →ₐ[R] T) : affine (A := k) T ⟶ affine (A := k) S := affineMap (a.restrictScalars k)

theorem same_fibre (a b : S →ₐ[R] T) :
    point R S a ≫ projection (k := k) R S = point R S b ≫ projection (k := k) R S := by
  unfold point projection
  rw [← affineMap_comp,← affineMap_comp]
  congr 1
  apply AlgHom.ext
  intro r
  exact (a.commutes r).trans (b.commutes r).symm

def scalarDifference (a b : S →ₐ[R] T) : T :=
  GaExtensionDifference.scalarValue (projection (k := k) R S) i hk
    (point R S a) (point R S b) (same_fibre R S a b)

theorem scalarDifference_cocycle (a b c : S →ₐ[R] T) :
    scalarDifference R S i hk a b + scalarDifference R S i hk b c = scalarDifference R S i hk a c :=
  GaExtensionDifference.scalar_cocycle _ _ _ _ _ _ _ _

theorem scalarDifference_natural (φ : T →ₐ[R] U) (a b : S →ₐ[R] T) :
    φ (scalarDifference R S i hk a b) = scalarDifference R S i hk (φ.comp a) (φ.comp b) := by
  have h := GaExtensionDifference.scalar_comp (projection (k := k) R S) i hk
    (φ.restrictScalars k) (point R S a) (point R S b) (same_fibre R S a b)
  have hcomp (a : S →ₐ[R] T) : (φ.comp a).restrictScalars k =
      (φ.restrictScalars k).comp (a.restrictScalars k) := rfl
  simpa only [scalarDifference,point,hcomp,affineMap_comp,AlgHom.restrictScalars_apply] using h

/-- Chosen from the universal fibre pair, not an input tensor cocycle. -/
def tensorDifference : S ⊗[R] S := scalarDifference R S i hk
  (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S) Algebra.TensorProduct.includeRight

theorem tensorDifference_evaluate (a b : S →ₐ[R] T) :
    Algebra.TensorProduct.productMap a b (tensorDifference R S i hk) = scalarDifference R S i hk a b := by
  have h := scalarDifference_natural R S i hk (Algebra.TensorProduct.productMap a b)
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S) Algebra.TensorProduct.includeRight
  have hl : (Algebra.TensorProduct.productMap a b).comp Algebra.TensorProduct.includeLeft = a := by
    ext s
    simp
  have hr : (Algebra.TensorProduct.productMap a b).comp Algebra.TensorProduct.includeRight = b := by
    ext s
    simp
  simpa only [tensorDifference,hl,hr] using h

/-- The entire descent differential is zero,including nilpotents. -/
theorem tensorDifference_cocycle : AdditiveDescentCocycle.differential R S (tensorDifference R S i hk) = 0 := by
  let a : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := Algebra.TensorProduct.includeLeft
  let b : S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
  let c : S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
  have he (z : S ⊗[R] S) : AdditiveDescentCocycle.differential R S z =
      Algebra.TensorProduct.productMap b c z - Algebra.TensorProduct.productMap a c z +
        Algebra.TensorProduct.productMap a b z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw]; abel
    | tmul x y => simp [AdditiveDescentCocycle.differential_tmul,a,b,c,
        Algebra.TensorProduct.productMap_apply_tmul,Algebra.TensorProduct.one_def]
  rw [he,tensorDifference_evaluate,tensorDifference_evaluate,tensorDifference_evaluate]
  have h := scalarDifference_cocycle R S i hk a b c
  linear_combination h

/-- Faithful flatness produces difference coordinate from group diagrams.
No tensor cocycle equation,polynomial/trivialization or source section is supplied. -/
theorem exists_difference_coordinate [Module.FaithfullyFlat R S] :
    ∃ s : S, tensorDifference R S i hk = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1 :=
  AdditiveDescentCocycle.cocycle_is_coboundary R S _ (tensorDifference_cocycle R S i hk)

/-- Every scalar test retains the exact difference of the same descended coordinate. -/
theorem coordinate_evaluate (s : S)
    (hs : tensorDifference R S i hk = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1) (a b : S →ₐ[R] T) :
    scalarDifference R S i hk a b = b s - a s := by
  have h := congrArg (Algebra.TensorProduct.productMap a b) hs
  simpa only [tensorDifference_evaluate,map_sub,Algebra.TensorProduct.productMap_apply_tmul,
    map_one,one_mul,mul_one] using h

end LocalDensityMass.AffineGaExtensionDescent
