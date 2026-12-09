import LocalDensityMass.Geometry.Kernel.SchemeKernel.KernelCharacterDifference
import LocalDensityMass.Foundations.FlatDescent.AffineGaExtensionDescent

/-! The arbitrary-kernel character produces a whole additive descent
cocycle and its regular coordinate over the affine quotient. No Ga kernel,
section,pushout,tensor cocycle,coordinate or polynomial certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineKernelCharacterDescent
open AffineEtaleReduction AffineGaExtensionDescent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
  (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
local instance scalarGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

variable [IsMonHom (projection (k := k) R S)]
  {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
  (n : N ⟶ affine (A := k) S) [IsMonHom n]
  (hk : IsPullback n (toUnit _) (projection (k := k) R S) η[affine (A := k) R])
  (φ : N ⟶ AdditiveGroupScheme.object k) [IsMonHom φ]
variable {T U : Type u} [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower k R T]
  [CommRing U] [Algebra R U] [Algebra k U] [IsScalarTower k R U]

def scalarDifference (a b : S →ₐ[R] T) : T :=
  KernelCharacterDifference.scalarValue (projection (k := k) R S) n hk φ
    (point R S a) (point R S b) (same_fibre R S a b)

theorem scalarDifference_cocycle (a b c : S →ₐ[R] T) :
    scalarDifference R S n hk φ a b + scalarDifference R S n hk φ b c = scalarDifference R S n hk φ a c :=
  KernelCharacterDifference.scalar_cocycle _ _ _ _ _ _ _ _ _

theorem scalarDifference_natural (θ : T →ₐ[R] U) (a b : S →ₐ[R] T) :
    θ (scalarDifference R S n hk φ a b) = scalarDifference R S n hk φ (θ.comp a) (θ.comp b) := by
  have h := KernelCharacterDifference.scalar_comp (projection (k := k) R S) n hk φ
    (θ.restrictScalars k) (point R S a) (point R S b) (same_fibre R S a b)
  have hcomp (a : S →ₐ[R] T) : (θ.comp a).restrictScalars k =
      (θ.restrictScalars k).comp (a.restrictScalars k) := rfl
  simpa only [scalarDifference,point,hcomp,affineMap_comp,AlgHom.restrictScalars_apply] using h

/-- Chosen from the universal fibre pair, not an input tensor cocycle. -/
def tensorDifference : S ⊗[R] S := scalarDifference R S n hk φ
  (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S) Algebra.TensorProduct.includeRight

theorem tensorDifference_evaluate (a b : S →ₐ[R] T) :
    Algebra.TensorProduct.productMap a b (tensorDifference R S n hk φ) = scalarDifference R S n hk φ a b := by
  have h := scalarDifference_natural R S n hk φ (Algebra.TensorProduct.productMap a b)
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S) Algebra.TensorProduct.includeRight
  have hl : (Algebra.TensorProduct.productMap a b).comp Algebra.TensorProduct.includeLeft = a := by
    ext s
    simp
  have hr : (Algebra.TensorProduct.productMap a b).comp Algebra.TensorProduct.includeRight = b := by
    ext s
    simp
  simpa only [tensorDifference,hl,hr] using h

/-- The entire descent differential is zero,including nilpotents. -/
theorem tensorDifference_cocycle : AdditiveDescentCocycle.differential R S (tensorDifference R S n hk φ) = 0 := by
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
  have h := scalarDifference_cocycle R S n hk φ a b c
  linear_combination h

/-- Faithful flatness produces difference coordinate from group diagrams.
No tensor cocycle equation,polynomial/trivialization or source section is supplied. -/
theorem exists_difference_coordinate [Module.FaithfullyFlat R S] :
    ∃ s : S, tensorDifference R S n hk φ = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1 :=
  AdditiveDescentCocycle.cocycle_is_coboundary R S _ (tensorDifference_cocycle R S n hk φ)

/-- Every scalar test retains the exact difference of the same descended coordinate. -/
theorem coordinate_evaluate (s : S)
    (hs : tensorDifference R S n hk φ = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1) (a b : S →ₐ[R] T) :
    scalarDifference R S n hk φ a b = b s - a s := by
  have h := congrArg (Algebra.TensorProduct.productMap a b) hs
  simpa only [tensorDifference_evaluate,map_sub,Algebra.TensorProduct.productMap_apply_tmul,
    map_one,one_mul,mul_one] using h

end LocalDensityMass.AffineKernelCharacterDescent
