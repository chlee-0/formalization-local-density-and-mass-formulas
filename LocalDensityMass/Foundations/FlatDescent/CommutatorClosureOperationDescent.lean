import LocalDensityMass.Foundations.AffineGeometry.Coordinates.CommutatorClosureCoordinates
import LocalDensityMass.Foundations.GroupSchemes.CommutatorWordOperations

/-! The same quotient ideal is stable under product,inverse,
and universal conjugation. Injective finite words reflect whole coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
local notation "R" => NaiveOrthogonal.globalRing G
local notation "B" => closureAlgebra G

def nativeMultiply : affine (A := k) (B ⊗[k] B) ⟶ G :=
  (affineMap (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B) ≫ closureInclusion G) *
  (affineMap (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B) ≫ closureInclusion G)

/-- Full tensor maps retain the first word factor. -/
theorem wordFactor_tensor_left (n : ℕ) :
    affineMap (Algebra.TensorProduct.map (wordFactorCoordinates G n) (wordFactorCoordinates G n)) ≫
      (affineMap (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B) ≫ closureInclusion G) =
      affineMap (Algebra.TensorProduct.includeLeft : algebra G n →ₐ[k] algebra G n ⊗[k] algebra G n) ≫
        (wordProductIso G n).hom ≫ word G n := by
  rw [← Category.assoc,← affineMap_comp]
  have he : (Algebra.TensorProduct.map (wordFactorCoordinates G n) (wordFactorCoordinates G n)).comp
      (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B) =
      (Algebra.TensorProduct.includeLeft : algebra G n →ₐ[k] algebra G n ⊗[k] algebra G n).comp
        (wordFactorCoordinates G n) := by ext r; simp
  rw [he,affineMap_comp,Category.assoc,wordFactorCoordinates_comp_closureInclusion]

theorem wordFactor_tensor_right (n : ℕ) :
    affineMap (Algebra.TensorProduct.map (wordFactorCoordinates G n) (wordFactorCoordinates G n)) ≫
      (affineMap (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B) ≫ closureInclusion G) =
      affineMap (Algebra.TensorProduct.includeRight : algebra G n →ₐ[k] algebra G n ⊗[k] algebra G n) ≫
        (wordProductIso G n).hom ≫ word G n := by
  rw [← Category.assoc,← affineMap_comp]
  have he : (Algebra.TensorProduct.map (wordFactorCoordinates G n) (wordFactorCoordinates G n)).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B) =
      (Algebra.TensorProduct.includeRight : algebra G n →ₐ[k] algebra G n ⊗[k] algebra G n).comp
        (wordFactorCoordinates G n) := by ext r; simp
  rw [he,affineMap_comp,Category.assoc,wordFactorCoordinates_comp_closureInclusion]

/-- two-factor injectivity reflects multiplication on the entire ideal. -/
theorem nativeMultiply_kills (r : R) (hr : r ∈ intersection G) :
    AffineEtaleReduction.coordinates R (nativeMultiply G ≫ (ComponentAffine.globalIso G).hom) r = 0 := by
  obtain ⟨n,hn⟩ := exists_injective_wordFactor G
  let a := wordFactorCoordinates G n
  let t := Algebra.TensorProduct.map a a
  have ht := tensor_map_injective a a hn hn
  apply ht
  rw [map_zero]
  let p : affine (A := k) (algebra G n ⊗[k] algebra G n) ⟶ power G n :=
    affineMap Algebra.TensorProduct.includeLeft ≫ (wordProductIso G n).hom
  let q : affine (A := k) (algebra G n ⊗[k] algebra G n) ⟶ power G n :=
    affineMap Algebra.TensorProduct.includeRight ≫ (wordProductIso G n).hom
  have he : affineMap t ≫ nativeMultiply G = append G n n p q ≫ word G (n+n) := by
    rw [nativeMultiply,MonObj.comp_mul,wordFactor_tensor_left,wordFactor_tensor_right,append_word]
    rfl
  have hh := congrArg (fun f => AffineEtaleReduction.coordinates R
    (f ≫ (ComponentAffine.globalIso G).hom) r) he
  have hz := hh.trans (word_kills G _ (n+n) (append G n n p q) r hr)
  simpa only [Category.assoc,coordinates_comp,AlgHom.comp_apply] using hz

/-- The inverse is tested on an reversed finite word. -/
theorem nativeInverse_kills (r : R) (hr : r ∈ intersection G) :
    AffineEtaleReduction.coordinates R ((closureInclusion G)⁻¹ ≫ (ComponentAffine.globalIso G).hom) r = 0 := by
  obtain ⟨n,hn⟩ := exists_injective_wordFactor G
  apply hn
  rw [map_zero]
  have he : affineMap (wordFactorCoordinates G n) ≫ (closureInclusion G)⁻¹ =
      reverse G n (wordProductIso G n).hom ≫ word G n := by
    rw [GrpObj.comp_inv,wordFactorCoordinates_comp_closureInclusion,reverse_word]
  have hh := congrArg (fun f => AffineEtaleReduction.coordinates R
    (f ≫ (ComponentAffine.globalIso G).hom) r) he
  have hz := hh.trans (word_kills G _ n (reverse G n (wordProductIso G n).hom) r hr)
  simpa only [Category.assoc,coordinates_comp,AlgHom.comp_apply] using hz

/-- Universal ambient conjugation includes every parameter of the whole G. -/
def nativeConjugate : affine (A := k) (R ⊗[k] B) ⟶ G :=
  let a := affineMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] B) ≫
    (ComponentAffine.globalIso G).inv
  let c := affineMap (Algebra.TensorProduct.includeRight : B →ₐ[k] R ⊗[k] B) ≫ closureInclusion G
  a * c * a⁻¹

/-- One-factor tensor injectivity reflects universal normality, with
no affine/reduced restriction on later scheme tests. -/
theorem nativeConjugate_kills (r : R) (hr : r ∈ intersection G) :
    AffineEtaleReduction.coordinates R (nativeConjugate G ≫ (ComponentAffine.globalIso G).hom) r = 0 := by
  obtain ⟨n,hn⟩ := exists_injective_wordFactor G
  let a := wordFactorCoordinates G n
  let t := Algebra.TensorProduct.map (AlgHom.id k R) a
  have ht := tensor_map_injective (AlgHom.id k R) a Function.injective_id hn
  apply ht
  rw [map_zero]
  let x : affine (A := k) (R ⊗[k] algebra G n) ⟶ G :=
    affineMap Algebra.TensorProduct.includeLeft ≫ (ComponentAffine.globalIso G).inv
  let p : affine (A := k) (R ⊗[k] algebra G n) ⟶ power G n :=
    affineMap Algebra.TensorProduct.includeRight ≫ (wordProductIso G n).hom
  have hl : affineMap t ≫
      (affineMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] B) ≫
        (ComponentAffine.globalIso G).inv) = x := by
    rw [← Category.assoc,← affineMap_comp]
    have he : t.comp (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] B) =
        Algebra.TensorProduct.includeLeft := by ext s; simp [t]
    rw [he]
  have hc : affineMap t ≫
      (affineMap (Algebra.TensorProduct.includeRight : B →ₐ[k] R ⊗[k] B) ≫ closureInclusion G) =
        p ≫ word G n := by
    rw [← Category.assoc,← affineMap_comp]
    have he : t.comp (Algebra.TensorProduct.includeRight : B →ₐ[k] R ⊗[k] B) =
        (Algebra.TensorProduct.includeRight : algebra G n →ₐ[k] R ⊗[k] algebra G n).comp a := by ext s; simp [t]
    rw [he,affineMap_comp,Category.assoc,wordFactorCoordinates_comp_closureInclusion]
    simp only [p,Category.assoc]
  have he : affineMap t ≫ nativeConjugate G = conjugate G x n p ≫ word G n := by
    simp only [nativeConjugate,MonObj.comp_mul,GrpObj.comp_inv,hl,hc,conjugate_word]
  have hh := congrArg (fun f => AffineEtaleReduction.coordinates R
    (f ≫ (ComponentAffine.globalIso G).hom) r) he
  have hz := hh.trans (word_kills G _ n (conjugate G x n p) r hr)
  simpa only [Category.assoc,coordinates_comp,AlgHom.comp_apply] using hz

/-- The categorical multiplication descends to the same quotient. -/
def closureMultiply : closureObject G ⊗ closureObject G ⟶ closureObject G :=
  (tensorIso (k := k) B B).inv ≫ liftWordPoint G (B ⊗[k] B) (nativeMultiply G) (nativeMultiply_kills G)

theorem closureMultiply_triangle : closureMultiply G ≫ closureInclusion G =
    (fst _ _ ≫ closureInclusion G) * (snd _ _ ≫ closureInclusion G) := by
  apply (cancel_epi (tensorIso (k := k) B B).hom).mp
  simp only [closureMultiply,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  rw [liftWordPoint_triangle,MonObj.comp_mul]
  simp only [← Category.assoc,tensorIso_fst,tensorIso_snd,nativeMultiply]

def closureInverse : closureObject G ⟶ closureObject G :=
  liftWordPoint G B (closureInclusion G)⁻¹ (nativeInverse_kills G)

theorem closureInverse_triangle : closureInverse G ≫ closureInclusion G = (closureInclusion G)⁻¹ :=
  liftWordPoint_triangle G B _ _

/-- Both source inverses retain the entire ambient conjugation parameter. -/
def conjugationSourceIso : affine (A := k) (R ⊗[k] B) ≅ G ⊗ closureObject G :=
  tensorIso (k := k) R B ≪≫ MonoidalCategory.tensorIso (ComponentAffine.globalIso G).symm (Iso.refl _)

def closureConjugation : G ⊗ closureObject G ⟶ closureObject G :=
  (conjugationSourceIso G).inv ≫ liftWordPoint G (R ⊗[k] B) (nativeConjugate G) (nativeConjugate_kills G)

theorem closureConjugation_triangle : closureConjugation G ≫ closureInclusion G =
    fst _ _ * (snd _ _ ≫ closureInclusion G) * (fst _ _)⁻¹ := by
  apply (cancel_epi (conjugationSourceIso G).hom).mp
  simp only [closureConjugation,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  rw [liftWordPoint_triangle]
  simp only [MonObj.comp_mul,GrpObj.comp_inv]
  have hl : (conjugationSourceIso G).hom ≫ fst _ _ =
      affineMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] B) ≫
        (ComponentAffine.globalIso G).inv := by
    simp only [conjugationSourceIso,Iso.trans_hom,Category.assoc,MonoidalCategory.tensorIso_hom,tensorHom_fst]
    rw [← Category.assoc,tensorIso_fst]
    rfl
  have hr : (conjugationSourceIso G).hom ≫ snd _ _ =
      affineMap (Algebra.TensorProduct.includeRight : B →ₐ[k] R ⊗[k] B) := by
    simp only [conjugationSourceIso,Iso.trans_hom,Category.assoc,MonoidalCategory.tensorIso_hom,tensorHom_snd,
      Iso.refl_hom,Category.comp_id,tensorIso_snd]
  rw [hl,← Category.assoc,hr]
  rfl
end LocalDensityMass.CommutatorWords
