import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateCompositionBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineTensorBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAlgebraPointGroup
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! Entire Gamma-Spec coordinate laws for the affine comparison maps. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ComponentAffine
universe u
variable {k : Type u} [CommRing k]
variable (B T : Type u) [CommRing B] [Algebra k B] [CommRing T] [Algebra k T]

attribute [local instance] Over.cartesianMonoidalCategory

/-- Tensor Spec comparison into the categorical product. -/
def tensorComparison : AffineEtaleReduction.affine (A := k) (B ⊗[k] B) ⟶
    (AffineEtaleReduction.affine (A := k) B) ⊗ (AffineEtaleReduction.affine (A := k) B) :=
  Over.homMk (pullbackSpecIso k B B).inv (by
    change (pullbackSpecIso k B B).inv ≫
      CategoryTheory.Limits.pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k B)) =
        Spec.map (CommRingCat.ofHom (algebraMap k (B ⊗[k] B)))
    rw [← Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    rfl)

/-- Both entire product projections retain the inclusions. -/
theorem tensorComparison_fst : tensorComparison B ≫
    CartesianMonoidalCategory.fst (AffineEtaleReduction.affine (A := k) B)
      (AffineEtaleReduction.affine (A := k) B) =
    AffineEtaleReduction.affineMap (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B) := by
  apply Over.OverMorphism.ext
  exact pullbackSpecIso_inv_fst k B B

theorem tensorComparison_snd : tensorComparison B ≫
    CartesianMonoidalCategory.snd (AffineEtaleReduction.affine (A := k) B)
      (AffineEtaleReduction.affine (A := k) B) =
    AffineEtaleReduction.affineMap (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B) := by
  apply Over.OverMorphism.ext
  exact pullbackSpecIso_inv_snd k B B

/-- A coordinate multiplication law identifies the entire categorical
multiplication under the tensor comparison. -/
theorem multiplication_tensor [GrpObj (AffineEtaleReduction.affine (A := k) B)]
    (δ : B →ₐ[k] B ⊗[k] B)
    (hmul : ∀ f g : AffineEtaleReduction.affine (A := k) (B ⊗[k] B) ⟶
        AffineEtaleReduction.affine (A := k) B,
      NaiveOrthogonal.affineOverHomEquiv B _ (f * g) =
        (Algebra.TensorProduct.productMap (NaiveOrthogonal.affineOverHomEquiv B _ f)
          (NaiveOrthogonal.affineOverHomEquiv B _ g)).comp δ) :
    tensorComparison B ≫ μ[AffineEtaleReduction.affine (A := k) B] =
      AffineEtaleReduction.affineMap δ := by
  let X := AffineEtaleReduction.affine (A := k) (B ⊗[k] B)
  let G := AffineEtaleReduction.affine (A := k) B
  let q := tensorComparison (k := k) B
  let fst := CartesianMonoidalCategory.fst G G
  let snd := CartesianMonoidalCategory.snd G G
  have hs : (q ≫ fst) * (q ≫ snd) = q ≫ μ[G] := by
    rw [← MonObj.comp_mul, Hom.mul_def, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
  have hm := hmul (q ≫ fst) (q ≫ snd)
  rw [hs] at hm
  apply (NaiveOrthogonal.affineOverHomEquiv B X).injective
  rw [hm]
  have hL := coordinates_spec_comp B (B ⊗[k] B) X (𝟙 _)
    (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B)
  have hR := coordinates_spec_comp B (B ⊗[k] B) X (𝟙 _)
    (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B)
  have hδ := coordinates_spec_comp B (B ⊗[k] B) X (𝟙 _) δ
  simp only [Category.id_comp] at hL hR hδ
  change (Algebra.TensorProduct.productMap
      (NaiveOrthogonal.affineOverHomEquiv B X (tensorComparison B ≫ CartesianMonoidalCategory.fst G G))
      (NaiveOrthogonal.affineOverHomEquiv B X (tensorComparison B ≫ CartesianMonoidalCategory.snd G G))).comp δ = _
  rw [tensorComparison_fst, tensorComparison_snd, hL, hR,
    ← ComponentAlgebra.productMap_postcompose, productMap_inclusions, AlgHom.comp_id]
  exact hδ.symm

end LocalDensityMass.ComponentAffine
