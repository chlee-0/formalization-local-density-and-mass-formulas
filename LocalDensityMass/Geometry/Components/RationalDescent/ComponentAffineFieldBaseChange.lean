import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupFiberNeighborhood
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! Arbitrary field pullbacks of affine component maps. Right
scalar tensor coordinates equal scheme/group pullbacks, with both
projections and full flat/surjective properties. Quotient identification after
field change is separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ComponentAffineField
universe u
variable {k : Type u} [CommRing k]
variable (K : Type u) [Field K] [Algebra k K]
variable {B S : Type u} [CommRing B] [CommRing S] [Algebra k B] [Algebra k S]
attribute [local instance] Over.cartesianMonoidalCategory
local instance rightB : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance rightS : Algebra K (S ⊗[k] K) := Algebra.TensorProduct.rightAlgebra

/-- Scalar extension retains all coordinates and field scalars. -/
def coordinateMap (φ : B →ₐ[k] S) : B ⊗[k] K →ₐ[K] S ⊗[k] K where
  __ := (Algebra.TensorProduct.map φ (AlgHom.id k K)).toRingHom
  commutes' a := by
    change φ 1 ⊗ₜ[k] a = 1 ⊗ₜ[k] a
    rw [map_one]

theorem coordinateMap_tmul (φ : B →ₐ[k] S) (b : B) (a : K) :
    coordinateMap K φ (b ⊗ₜ[k] a) = φ b ⊗ₜ[k] a := rfl

/-- Finite algebra remains finite over every field extension. -/
theorem tensor_finite [Module.Finite k B] : Module.Finite K (B ⊗[k] K) :=
  Module.Finite.of_injective (Algebra.TensorProduct.commRight k K B).symm.toLinearMap
    (Algebra.TensorProduct.commRight k K B).symm.injective

/-- Genuine target etaleness survives arbitrary extension, with right scalars. -/
theorem tensor_etale [Algebra.Etale k B] : Algebra.Etale K (B ⊗[k] K) :=
  Algebra.Etale.of_equiv (Algebra.TensorProduct.commRight k K B)

/-- Whole tensor Spec comparison is natural for same affine map. -/
theorem tensorIso_natural (φ : B →ₐ[k] S) :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
      (AffineEtaleReduction.affineMap φ) ≫
        (GroupFiberNeighborhood.tensorOverIso (A := k) B K).hom =
      (GroupFiberNeighborhood.tensorOverIso (A := k) S K).hom ≫
        AffineEtaleReduction.affineMap (coordinateMap K φ) := by
  apply (cancel_mono (GroupFiberNeighborhood.tensorOverIso (A := k) B K).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
      (AffineEtaleReduction.affineMap φ)).left ≫ pullback.fst _ _ =
      (pullbackSpecIso k S K).hom ≫ Spec.map (CommRingCat.ofHom (coordinateMap K φ).toRingHom) ≫
        (pullbackSpecIso k B K).inv ≫ pullback.fst _ _
    have hfst : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
        (AffineEtaleReduction.affineMap φ)).left ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ (AffineEtaleReduction.affineMap φ).left := by
      simp only [Over.pullback_map_left]
      exact pullback.lift_fst _ _ _
    rw [hfst, pullbackSpecIso_inv_fst]
    have hc : Spec.map (CommRingCat.ofHom (coordinateMap K φ).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] K)) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[k] K)) ≫
        Spec.map (CommRingCat.ofHom φ.toRingHom) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
    rw [hc, ← Category.assoc, pullbackSpecIso_hom_fst]
    rfl
  · change ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
      (AffineEtaleReduction.affineMap φ)).left ≫ pullback.snd _ _ = _
    have hsnd : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
        (AffineEtaleReduction.affineMap φ)).left ≫ pullback.snd _ _ =
          pullback.snd _ _ := by
      simp only [Over.pullback_map_left]
      exact pullback.lift_snd _ _ _
    rw [hsnd]
    exact (Over.w ((GroupFiberNeighborhood.tensorOverIso (A := k) S K).hom ≫
      AffineEtaleReduction.affineMap (coordinateMap K φ) ≫
        (GroupFiberNeighborhood.tensorOverIso (A := k) B K).inv)).symm

/-- Entire scalar map equals iso/pullback/inverse transport. -/
theorem affineMap_eq (φ : B →ₐ[k] S) :
    AffineEtaleReduction.affineMap (coordinateMap K φ) =
      (GroupFiberNeighborhood.tensorOverIso (A := k) S K).inv ≫
        (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
          (AffineEtaleReduction.affineMap φ) ≫
        (GroupFiberNeighborhood.tensorOverIso (A := k) B K).hom := by
  rw [tensorIso_natural, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Group morphism gives same entire scalar group morphism. -/
theorem coordinateMap_isMonHom [GrpObj (AffineEtaleReduction.affine (A := k) B)]
    [GrpObj (AffineEtaleReduction.affine (A := k) S)] (φ : B →ₐ[k] S)
    [IsMonHom (AffineEtaleReduction.affineMap φ)] :
    letI := GroupFiberNeighborhood.tensorGroup (A := k) B K
    letI := GroupFiberNeighborhood.tensorGroup (A := k) S K
    IsMonHom (AffineEtaleReduction.affineMap (coordinateMap K φ)) := by
  letI := GroupFiberNeighborhood.fiberGroup (A := k) B K
  letI := GroupFiberNeighborhood.fiberGroup (A := k) S K
  letI := GroupFiberNeighborhood.tensorGroup (A := k) B K
  letI := GroupFiberNeighborhood.tensorGroup (A := k) S K
  letI : IsMonHom (GroupFiberNeighborhood.tensorOverIso (A := k) B K).hom :=
    CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (GroupFiberNeighborhood.tensorOverIso (A := k) S K).hom :=
    CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (GroupFiberNeighborhood.tensorOverIso (A := k) S K).inv :=
    CategoryTheory.instIsMonHomInvOfHom _
  letI : IsMonHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
      (AffineEtaleReduction.affineMap φ)) :=
    Functor.map.instIsMonHom (F := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)) _ _ _
  rw [affineMap_eq]
  exact CategoryTheory.instIsMonHomComp _ _

/-- Flat scheme comparison survives every field pullback. -/
theorem coordinateMap_flat (φ : B →ₐ[k] S) [Flat (AffineEtaleReduction.affineMap φ).left] :
    Flat (AffineEtaleReduction.affineMap (coordinateMap K φ)).left := by
  haveI : Flat ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
      (AffineEtaleReduction.affineMap φ)).left :=
    MorphismProperty.overPullbackMap _ _ inferInstance
  rw [affineMap_eq]
  change Flat (_ ≫ _ ≫ _)
  infer_instance

/-- All prime-surjectivity survives the scalar pullback. -/
theorem coordinateMap_surjective (φ : B →ₐ[k] S)
    [Surjective (AffineEtaleReduction.affineMap φ).left] :
    Surjective (AffineEtaleReduction.affineMap (coordinateMap K φ)).left := by
  haveI : Surjective ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map
      (AffineEtaleReduction.affineMap φ)).left :=
    MorphismProperty.overPullbackMap _ _ inferInstance
  rw [affineMap_eq]
  change Surjective (_ ≫ _ ≫ _)
  infer_instance

/-- Flatness/ALL prime surjectivity give genuine faithfully flat scalar coordinates. -/
theorem coordinateMap_faithfullyFlat (φ : B →ₐ[k] S)
    [Flat (AffineEtaleReduction.affineMap φ).left]
    [Surjective (AffineEtaleReduction.affineMap φ).left] :
    letI : Algebra (B ⊗[k] K) (S ⊗[k] K) := (coordinateMap K φ).toAlgebra
    Module.FaithfullyFlat (B ⊗[k] K) (S ⊗[k] K) := by
  letI : Algebra (B ⊗[k] K) (S ⊗[k] K) := (coordinateMap K φ).toAlgebra
  letI : Module.Flat (B ⊗[k] K) (S ⊗[k] K) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mp (coordinateMap_flat K φ)
  letI := coordinateMap_surjective K φ
  exact Module.FaithfullyFlat.of_comap_surjective
    (AffineEtaleReduction.affineMap (coordinateMap K φ)).left.surjective

end LocalDensityMass.ComponentAffineField
