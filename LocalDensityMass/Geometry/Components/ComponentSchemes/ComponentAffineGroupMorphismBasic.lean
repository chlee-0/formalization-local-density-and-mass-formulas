import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineSchemeCoordinates

/-! Whole affine operation reflection and two-factor tensor naturality. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ComponentAffine
universe u
variable {k B S T : Type u} [CommRing k] [CommRing B] [CommRing S] [CommRing T]
  [Algebra k B] [Algebra k S] [Algebra k T]

/-- Entire evaluation after the literal map of both tensor factors. -/
theorem productMap_map (f g : S →ₐ[k] T) (θ : B →ₐ[k] S) :
    Algebra.TensorProduct.productMap (f.comp θ) (g.comp θ) =
      (Algebra.TensorProduct.productMap f g).comp (Algebra.TensorProduct.map θ θ) := by
  apply AlgHom.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [AlgHom.comp_apply, map_add, hx, hy]
  | tmul b c => simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.productMap_apply_tmul]

attribute [local instance] Over.cartesianMonoidalCategory

/-- The extracted comultiplication is EXACTLY the categorical multiplication on
literal tensor Spec, retaining the entire two-factor comparison. -/
theorem extracted_comultiplication [GrpObj (AffineEtaleReduction.affine (A := k) B)] :
    tensorComparison B ≫ μ[AffineEtaleReduction.affine (A := k) B] =
      AffineEtaleReduction.affineMap (AffineEtaleReduction.comultiplication (A := k) B) := by
  let G := AffineEtaleReduction.affine (A := k) B
  have h : (tensorComparison B ≫ fst G G) * (tensorComparison B ≫ snd G G) =
      tensorComparison B ≫ μ[G] := by
    rw [← MonObj.comp_mul, Hom.mul_def, lift_fst_snd, Category.id_comp]
  rw [← h, tensorComparison_fst, tensorComparison_snd]
  exact (AffineEtaleReduction.affineMap_coordinates B _).symm

/-- The κ-unit is the Spec of the extracted counit. -/
theorem extracted_counit [GrpObj (AffineEtaleReduction.affine (A := k) B)] :
    (η[AffineEtaleReduction.affine (A := k) B]).left =
      Spec.map (CommRingCat.ofHom (AffineEtaleReduction.counit (A := k) B).toRingHom) := by
  have h := congrArg (fun f => f.left) (AffineEtaleReduction.affineMap_coordinates B
    (1 : AffineEtaleReduction.affine (A := k) k ⟶ AffineEtaleReduction.affine (A := k) B))
  change Spec.map (CommRingCat.ofHom (AffineEtaleReduction.counit (A := k) B).toRingHom) =
    (1 : AffineEtaleReduction.affine (A := k) k ⟶ AffineEtaleReduction.affine (A := k) B).left at h
  rw [Hom.one_def] at h
  change _ = Spec.map (𝟙 (CommRingCat.of k)) ≫ _ at h
  rw [Spec.map_id, Category.id_comp] at h
  exact h.symm

/-- The entire inverse is the Spec of the extracted coinverse. -/
theorem extracted_coinverse [GrpObj (AffineEtaleReduction.affine (A := k) B)] :
    (ι[AffineEtaleReduction.affine (A := k) B]).left =
      Spec.map (CommRingCat.ofHom (AffineEtaleReduction.coinverse (A := k) B).toRingHom) := by
  have h := congrArg (fun f => f.left) (AffineEtaleReduction.affineMap_coordinates B
    ((𝟙 (AffineEtaleReduction.affine (A := k) B))⁻¹))
  change Spec.map (CommRingCat.ofHom (AffineEtaleReduction.coinverse (A := k) B).toRingHom) =
    ((𝟙 (AffineEtaleReduction.affine (A := k) B))⁻¹).left at h
  rw [Hom.inv_def, Category.id_comp] at h
  exact h.symm

end LocalDensityMass.ComponentAffine

namespace LocalDensityMass.ComponentAffine
universe u
variable {k B S : Type u} [CommRing k] [CommRing B] [CommRing S]
  [Algebra k B] [Algebra k S]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Entire tensor-Spec comparison is natural in the same two coordinate maps. -/
theorem tensorComparison_natural (θ : B →ₐ[k] S) :
    tensorComparison S ≫ (AffineEtaleReduction.affineMap θ ⊗ₘ AffineEtaleReduction.affineMap θ) =
      AffineEtaleReduction.affineMap (Algebra.TensorProduct.map θ θ) ≫ tensorComparison B := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorHom_fst, ← Category.assoc, tensorComparison_fst,
      Category.assoc, tensorComparison_fst, ← AffineEtaleReduction.affineMap_comp,
      ← AffineEtaleReduction.affineMap_comp]
    apply congrArg AffineEtaleReduction.affineMap
    apply AlgHom.ext
    intro b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.map_tmul, map_one]
  · rw [Category.assoc, tensorHom_snd, ← Category.assoc, tensorComparison_snd,
      Category.assoc, tensorComparison_snd, ← AffineEtaleReduction.affineMap_comp,
      ← AffineEtaleReduction.affineMap_comp]
    apply congrArg AffineEtaleReduction.affineMap
    apply AlgHom.ext
    intro b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul, map_one]

/-- Whole counit/comultiplication equations give the scheme map a
categorical monoid-hom structure. The operations are retained maps. -/
theorem isMonHom_from_coordinates [GrpObj (AffineEtaleReduction.affine (A := k) S)]
    [GrpObj (AffineEtaleReduction.affine (A := k) B)]
    (θ : B →ₐ[k] S) (ε : B →ₐ[k] k) (δ : B →ₐ[k] B ⊗[k] B)
    (hη : (η[AffineEtaleReduction.affine (A := k) B]).left =
      Spec.map (CommRingCat.ofHom ε.toRingHom))
    (hμ : tensorComparison B ≫ μ[AffineEtaleReduction.affine (A := k) B] =
      AffineEtaleReduction.affineMap δ)
    (hε : (AffineEtaleReduction.counit (A := k) S).comp θ = ε)
    (hδ : (AffineEtaleReduction.comultiplication (A := k) S).comp θ =
      (Algebra.TensorProduct.map θ θ).comp δ) :
    IsMonHom (AffineEtaleReduction.affineMap θ) where
  one_hom := by
    apply Over.OverMorphism.ext
    change (η[AffineEtaleReduction.affine (A := k) S]).left ≫
      Spec.map (CommRingCat.ofHom θ.toRingHom) = (η[AffineEtaleReduction.affine (A := k) B]).left
    rw [extracted_counit (B := S), hη]
    change Spec.map (CommRingCat.ofHom (AffineEtaleReduction.counit (A := k) S).toRingHom) ≫
      Spec.map (CommRingCat.ofHom θ.toRingHom) = _
    rw [← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f.toRingHom)) hε
  mul_hom := by
    have h : tensorComparison S ≫ μ[AffineEtaleReduction.affine (A := k) S] ≫
        AffineEtaleReduction.affineMap θ =
      tensorComparison S ≫ (AffineEtaleReduction.affineMap θ ⊗ₘ AffineEtaleReduction.affineMap θ) ≫
        μ[AffineEtaleReduction.affine (A := k) B] := by
      rw [← Category.assoc, extracted_comultiplication, ← AffineEtaleReduction.affineMap_comp, hδ,
        AffineEtaleReduction.affineMap_comp, ← hμ, ← Category.assoc, ← tensorComparison_natural]
      rfl
    apply Over.OverMorphism.ext
    apply (cancel_epi (pullbackSpecIso k S S).inv).mp
    exact congrArg (fun f => f.left) h

end LocalDensityMass.ComponentAffine
