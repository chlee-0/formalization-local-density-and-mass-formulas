import LocalDensityMass.Foundations.FlatDescent.AffineGroupFlatNeighborhood
import LocalDensityMass.Foundations.FlatDescent.AffineRegularFunctionDescent

/-! Whole injective field-tensor coordinate maps and dense affine
scheme images. Injection is not used as a surjectivity/flatness certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.InjectiveFieldCoordinates
universe u
variable {k B R : Type u} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] (φ : B →ₐ[k] R) (hφ : Function.Injective φ)
include hφ

/-- Field flatness preserves the entire coefficient injection on every tensor. -/
theorem field_injective (K : Type u) [Field K] [Algebra k K] :
    letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    Function.Injective (ComponentAffineField.coordinateMap K φ) := by
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := K) φ.toLinearMap hφ

/-- The Spec map has dense whole prime-space image. -/
theorem dense : DenseRange (AffineEtaleReduction.affineMap φ).left := by
  change DenseRange (PrimeSpectrum.comap φ.toRingHom)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.toRingHom).mpr
  intro b hb
  change φ b = 0 at hb
  have hz : b = 0 := hφ (hb.trans (map_zero φ).symm)
  rw [hz]
  exact Ideal.zero_mem _

/-- True field Spec coordinates retain density without any restriction on K/k. -/
theorem field_dense (K : Type u) [Field K] [Algebra k K] :
    letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    DenseRange (AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap K φ)).left := by
  letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  exact dense (ComponentAffineField.coordinateMap K φ) (field_injective φ hφ K)
end LocalDensityMass.InjectiveFieldCoordinates

namespace LocalDensityMass.InjectiveFieldCoordinates
universe u
variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [IsAffine G.left]
  (f : G ⟶ AffineEtaleReduction.affine (A := k) B)

/-- The GIVEN affine-source morphism has dense image from its whole
coordinate injection, with the Gamma-Spec projection. -/
theorem lattice_dense
    (hf : Function.Injective (NaiveOrthogonal.affineOverHomEquiv B G f)) : DenseRange f.left := by
  rw [AffineRegularFunctionDescent.expression B f]
  exact (dense _ hf).comp (ComponentAffine.globalIso G).hom.left.homeomorph.surjective.denseRange
    (AffineEtaleReduction.affineMap (NaiveOrthogonal.affineOverHomEquiv B G f)).left.continuous

/-- True field-pullback coordinates retain both source and target scalar
projections for every field, without finite/algebraic/closed restrictions. -/
theorem field_square (K : Type u) [Field K] [Algebra k K] :
    letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra K (NaiveOrthogonal.globalRing G ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f ≫
      (GroupFiberNeighborhood.tensorOverIso (A := k) B K).hom =
      (AffineFieldFlat.fieldIso K G).hom ≫ AffineEtaleReduction.affineMap
        (ComponentAffineField.coordinateMap K (NaiveOrthogonal.affineOverHomEquiv B G f)) := by
  letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K (NaiveOrthogonal.globalRing G ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  conv_lhs => rw [AffineRegularFunctionDescent.expression B f]
  rw [Functor.map_comp, Category.assoc, ComponentAffineField.tensorIso_natural]
  rfl

/-- Whole field images are dense for the field pullback of the given map. -/
theorem field_source_dense
    (hf : Function.Injective (NaiveOrthogonal.affineOverHomEquiv B G f))
    (K : Type u) [Field K] [Algebra k K] :
    DenseRange ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f).left := by
  letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K (NaiveOrthogonal.globalRing G ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  have he : (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f =
      (AffineFieldFlat.fieldIso K G).hom ≫ AffineEtaleReduction.affineMap
        (ComponentAffineField.coordinateMap K (NaiveOrthogonal.affineOverHomEquiv B G f)) ≫
          (GroupFiberNeighborhood.tensorOverIso (A := k) B K).inv := by
    rw [← Category.assoc, ← field_square f K, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [he]
  exact (GroupFiberNeighborhood.tensorOverIso (A := k) B K).inv.left.homeomorph.surjective.denseRange.comp
    ((field_dense _ hf K).comp (AffineFieldFlat.fieldIso K G).hom.left.homeomorph.surjective.denseRange
      (AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap K
        (NaiveOrthogonal.affineOverHomEquiv B G f))).left.continuous)
    (GroupFiberNeighborhood.tensorOverIso (A := k) B K).inv.left.continuous
end LocalDensityMass.InjectiveFieldCoordinates

namespace LocalDensityMass.InjectiveFieldCoordinates
universe u
variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [IsAffine G.left]
  (f : G ⟶ AffineEtaleReduction.affine (A := k) B)
/-- Whole affine Flat and scheme surjectivity transfer through the true
Gamma-Spec iso to the entire coefficient hom. -/
theorem faithfullyFlat (hF : Flat f.left) (hS : Surjective f.left) :
    (NaiveOrthogonal.affineOverHomEquiv B G f).toRingHom.FaithfullyFlat := by
  let φ := NaiveOrthogonal.affineOverHomEquiv B G f
  have he : f = (ComponentAffine.globalIso G).hom ≫ AffineEtaleReduction.affineMap φ :=
    AffineRegularFunctionDescent.expression B f
  letI : MorphismProperty.RespectsIso (@Flat) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition
      (fun _ _ a (_ : IsIso a) => inferInstance)
  have hf : Flat (AffineEtaleReduction.affineMap φ).left := by
    have ht : Flat ((ComponentAffine.globalIso G).hom.left ≫ (AffineEtaleReduction.affineMap φ).left) := by
      change Flat ((ComponentAffine.globalIso G).hom ≫ AffineEtaleReduction.affineMap φ).left
      rw [← he]
      exact hF
    exact (MorphismProperty.cancel_left_of_respectsIso @Flat _ _).mp ht
  have hs : Surjective (AffineEtaleReduction.affineMap φ).left := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x,hx⟩ := hS.1 y
    refine ⟨(ComponentAffine.globalIso G).hom.left x, ?_⟩
    change ((ComponentAffine.globalIso G).hom ≫ AffineEtaleReduction.affineMap φ).left x = y
    rw [← he]
    exact hx
  exact (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom φ.toRingHom)).mp ⟨hf,hs⟩
end LocalDensityMass.InjectiveFieldCoordinates
