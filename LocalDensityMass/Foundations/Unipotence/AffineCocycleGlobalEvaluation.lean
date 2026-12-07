import LocalDensityMass.Foundations.Unipotence.AffineGaExtensionCocycle

/-! The same whole section tensor evaluates its defect on every scheme,
using the Gamma-Spec inverse, not field-point detection. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCocycleGlobalEvaluation
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  {E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (f : E ⟶ affine (A := k) R) [IsMonHom f]
  (i : AdditiveGroupScheme.object k ⟶ E) [IsMonHom i]
  (hk : IsPullback i (toUnit _) f η[affine (A := k) R])
  (s : affine (A := k) R ⟶ E) (hs : s ≫ f = 𝟙 _)

/-- Both quotient points are recovered by the same global unit. -/
theorem global_point (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) R) :
    globalUnitOver X ≫ affineMap (NaiveOrthogonal.affineOverHomEquiv R X p) = p := by
  change globalUnitOver X ≫ globalPointsEquiv R X p = p
  rw [← globalPointsEquiv_symm_apply,Equiv.symm_apply_apply]

/-- Whole Ga value equals its affine global-section scalar,including nilpotents. -/
theorem defect_global (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ affine (A := k) R) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X (GaExtensionSectionCocycle.defect f i hk s hs p q)).toAdd =
      GaExtensionSectionCocycle.scalar f i hk s hs
        (affineMap (NaiveOrthogonal.affineOverHomEquiv R X p))
        (affineMap (NaiveOrthogonal.affineOverHomEquiv R X q)) := by
  let a := affineMap (NaiveOrthogonal.affineOverHomEquiv R X p)
  let b := affineMap (NaiveOrthogonal.affineOverHomEquiv R X q)
  have he : globalPointsEquiv (AdditiveGroupScheme.Ring k) X
      (GaExtensionSectionCocycle.defect f i hk s hs p q) = GaExtensionSectionCocycle.defect f i hk s hs a b := by
    apply (globalPointsEquiv (AdditiveGroupScheme.Ring k) X).symm.injective
    rw [Equiv.symm_apply_apply,globalPointsEquiv_symm_apply,GaExtensionSectionCocycle.defect_comp]
    rw [global_point,global_point]
  have hv := congrArg (fun m => coordinates (AdditiveGroupScheme.Ring k) m (AdditiveGroupScheme.coordinate k)) he
  change coordinates (AdditiveGroupScheme.Ring k)
      (affineMap (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) X
        (GaExtensionSectionCocycle.defect f i hk s hs p q))) (AdditiveGroupScheme.coordinate k) = _ at hv
  rw [coordinates_affineMap] at hv
  exact hv

/-- Both universal tensor factors evaluate to the entire same section defect. -/
theorem tensor_global (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ affine (A := k) R) :
    Algebra.TensorProduct.productMap (NaiveOrthogonal.affineOverHomEquiv R X p)
      (NaiveOrthogonal.affineOverHomEquiv R X q) (AffineGaExtensionCocycle.tensorCocycle R f i hk s hs) =
      (AdditiveGroupScheme.schemePointsMulEquiv k X (GaExtensionSectionCocycle.defect f i hk s hs p q)).toAdd := by
  rw [AffineGaExtensionCocycle.tensorCocycle_evaluate,defect_global]
end LocalDensityMass.AffineCocycleGlobalEvaluation
