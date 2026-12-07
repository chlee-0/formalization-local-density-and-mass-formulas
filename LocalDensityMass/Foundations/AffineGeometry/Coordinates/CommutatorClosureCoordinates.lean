import LocalDensityMass.Foundations.GroupSchemes.ConnectedCommutatorWordClosure
import LocalDensityMass.Foundations.GroupSchemes.CommutatorWordOperations

/-! Whole quotient-coordinate lifting and injective tensor tests for
same commutator closure. No point-surjectivity is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- Both tensor projections,also for unequal algebras. -/
theorem tensorIso_fst (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] :
    (tensorIso (k := k) R S).hom ≫ fst _ _ =
      affineMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S) := by
  apply Over.OverMorphism.ext
  exact pullbackSpecIso_inv_fst k R S

theorem tensorIso_snd (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] :
    (tensorIso (k := k) R S).hom ≫ snd _ _ =
      affineMap (Algebra.TensorProduct.includeRight : S →ₐ[k] R ⊗[k] S) := by
  apply Over.OverMorphism.ext
  exact pullbackSpecIso_inv_snd k R S

/-- Over the field,both full injective coefficient maps stay injective. -/
theorem tensor_map_injective {R S T U : Type u}
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] T) (g : S →ₐ[k] U) (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Algebra.TensorProduct.map f g) := by
  exact TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap hf hg

variable (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
local notation "R" => NaiveOrthogonal.globalRing G
local notation "B" => closureAlgebra G
local notation "π" => Ideal.Quotient.mkₐ k (intersection G)

/-- Entire quotient-coordinate comparison on every scalar algebra. -/
theorem inclusion_coordinates (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ closureObject G) :
    AffineEtaleReduction.coordinates R (p ≫ closureInclusion G ≫ (ComponentAffine.globalIso G).hom) =
      (AffineEtaleReduction.coordinates B p).comp π := by
  simp only [closureInclusion,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← affineMap_coordinates B p,← affineMap_comp,coordinates_affineMap,coordinates_affineMap]

/-- Every closure point kills the whole intersection ideal. -/
theorem inclusion_kills (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ closureObject G) (r : R) (hr : r ∈ intersection G) :
    AffineEtaleReduction.coordinates R (p ≫ closureInclusion G ≫ (ComponentAffine.globalIso G).hom) r = 0 := by
  rw [inclusion_coordinates,AlgHom.comp_apply,
    show π r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr,map_zero]

variable [IsAlgClosed k] [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]

/-- Every word substitution kills the entire ideal,over ANY ring. -/
theorem word_kills (T : Type u) [CommRing T] [Algebra k T]
    (n : ℕ) (p : affine (A := k) T ⟶ power G n) (r : R) (hr : r ∈ intersection G) :
    AffineEtaleReduction.coordinates R (p ≫ word G n ≫ (ComponentAffine.globalIso G).hom) r = 0 := by
  have h := inclusion_kills G T (p ≫ wordFactor G n) r hr
  simpa only [Category.assoc,← wordFactor_triangle G n] using h

/-- Quotient lift of a whole ideal-killing morphism. -/
def liftWordPoint (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ G)
    (hp : ∀ r ∈ intersection G,
      AffineEtaleReduction.coordinates R (p ≫ (ComponentAffine.globalIso G).hom) r = 0) :
    affine (A := k) T ⟶ closureObject G :=
  affineMap (Ideal.Quotient.liftₐ (intersection G)
    (AffineEtaleReduction.coordinates R (p ≫ (ComponentAffine.globalIso G).hom)) hp)

theorem liftWordPoint_triangle (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ G) (hp) : liftWordPoint G T p hp ≫ closureInclusion G = p := by
  apply (cancel_mono (ComponentAffine.globalIso G).hom).mp
  simp only [liftWordPoint,closureInclusion,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← affineMap_comp]
  have h : (Ideal.Quotient.liftₐ (intersection G)
      (AffineEtaleReduction.coordinates R (p ≫ (ComponentAffine.globalIso G).hom)) hp).comp π =
      AffineEtaleReduction.coordinates R (p ≫ (ComponentAffine.globalIso G).hom) := by ext r; rfl
  rw [h,affineMap_coordinates]

/-- The finite word and its factor retain the same whole point. -/
theorem wordFactorCoordinates_comp_closureInclusion (n : ℕ) :
    affineMap (wordFactorCoordinates G n) ≫ closureInclusion G =
      (wordProductIso G n).hom ≫ word G n := by
  have h := congrArg (fun t => (wordProductIso G n).hom ≫ t) (wordFactor_triangle G n)
  simpa only [wordFactor,Category.assoc,Iso.hom_inv_id_assoc] using h
end LocalDensityMass.CommutatorWords
