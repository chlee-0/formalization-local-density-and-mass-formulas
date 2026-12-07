import LocalDensityMass.Foundations.FlatDescent.AffineRegularFunctionDescent
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.AffineFaithfulFlatReflection

/-! Whole affine morphism descent along the same faithfully flat map.
All coefficients are descended through the tensor equalizer. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.AffineMorphismDescent
open AffineEtaleReduction
universe u
variable {k : Type u} [CommRing k]
  {E : Over (NaiveOrthogonal.Base (A := k))} [IsAffine E.left]
  (R B : Type u) [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
  (f : E ⟶ affine (A := k) R) (g : E ⟶ affine (A := k) B)
  (hff : (NaiveOrthogonal.affineOverHomEquiv R E f).toRingHom.FaithfullyFlat)
  (hrel : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ E),
    p ≫ f = q ≫ f → p ≫ g = q ≫ g)

include hff hrel in
/-- Every coefficient of the target map has its unique base preimage. -/
theorem coordinate_preimage (b : B) : ∃! r : R,
    NaiveOrthogonal.affineOverHomEquiv R E f r = NaiveOrthogonal.affineOverHomEquiv B E g b := by
  let S := NaiveOrthogonal.globalRing E
  let α := NaiveOrthogonal.affineOverHomEquiv R E f
  let β := NaiveOrthogonal.affineOverHomEquiv B E g
  letI : Algebra R S := α.toRingHom.toAlgebra
  letI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq (fun a => (α.commutes a).symm)
  letI : Module.FaithfullyFlat R S := hff
  let T := S ⊗[R] S
  let l : S →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let r : S →ₐ[k] T := (Algebra.TensorProduct.includeRight : S →ₐ[R] T).restrictScalars k
  let p := affineMap l ≫ (ComponentAffine.globalIso E).inv
  let q := affineMap r ≫ (ComponentAffine.globalIso E).inv
  have comp (C : Type u) [CommRing C] [Algebra k C] (v : E ⟶ affine (A := k) C)
      (a : S →ₐ[k] T) :
      (affineMap a ≫ (ComponentAffine.globalIso E).inv) ≫ v =
        affineMap (a.comp (NaiveOrthogonal.affineOverHomEquiv C E v)) := by
    conv_lhs => rw [AffineRegularFunctionDescent.expression C v]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,← affineMap_comp]
  have hlr : l.comp α = r.comp α := by
    ext c
    exact FaithfulAffineEqualizer.tensor_eq c
  have hpq : p ≫ f = q ≫ f := by rw [comp,comp,hlr]
  have he := hrel (affine (A := k) T) p q hpq
  rw [comp,comp] at he
  have hc : l.comp β = r.comp β := by
    simpa only [coordinates_affineMap] using congrArg (coordinates B) he
  obtain ⟨c,hc'⟩ := FaithfulAffineEqualizer.exists_preimage (β b) (AlgHom.congr_fun hc b)
  exact ⟨c,hc',fun d hd => FaithfulSMul.algebraMap_injective R S (hd.trans hc'.symm)⟩

/-- Coefficientwise preimages form an entire algebra hom, not just a set map. -/
def coordinateFactor : B →ₐ[k] R := by
  let α := NaiveOrthogonal.affineOverHomEquiv R E f
  let β := NaiveOrthogonal.affineOverHomEquiv B E g
  let a (b : B) : R := (coordinate_preimage R B f g hff hrel b).choose
  have ha (b : B) : α (a b) = β b := (coordinate_preimage R B f g hff hrel b).choose_spec.1
  have inj : Function.Injective α := by
    letI : Algebra R (NaiveOrthogonal.globalRing E) := α.toRingHom.toAlgebra
    letI : Module.FaithfullyFlat R (NaiveOrthogonal.globalRing E) := hff
    exact FaithfulSMul.algebraMap_injective _ _
  exact { toFun := a
          map_zero' := inj (by rw [ha,map_zero,map_zero])
          map_one' := inj (by rw [ha,map_one,map_one])
          map_add' := fun x y => inj (by rw [ha,map_add,map_add,ha,ha])
          map_mul' := fun x y => inj (by rw [ha,map_mul,map_mul,ha,ha])
          commutes' := fun c => inj (by rw [ha,β.commutes,α.commutes]) }

theorem coordinateFactor_comp :
    (NaiveOrthogonal.affineOverHomEquiv R E f).comp (coordinateFactor R B f g hff hrel) =
      NaiveOrthogonal.affineOverHomEquiv B E g := by
  ext b
  exact (coordinate_preimage R B f g hff hrel b).choose_spec.1

include hff hrel in
theorem exists_unique_factor_affine :
    ∃! a : affine (A := k) R ⟶ affine (A := k) B, f ≫ a = g := by
  refine ⟨affineMap (coordinateFactor R B f g hff hrel),?_,?_⟩
  · apply (NaiveOrthogonal.affineOverHomEquiv B E).injective
    rw [ComponentAffine.coordinates_spec_comp,coordinateFactor_comp]
  · intro a ha
    have hinj : Function.Injective (NaiveOrthogonal.affineOverHomEquiv R E f) := by
      letI : Algebra R (NaiveOrthogonal.globalRing E) :=
        (NaiveOrthogonal.affineOverHomEquiv R E f).toRingHom.toAlgebra
      letI : Module.FaithfullyFlat R (NaiveOrthogonal.globalRing E) := hff
      exact FaithfulSMul.algebraMap_injective _ _
    rw [← affineMap_coordinates B a]
    congr 1
    ext b
    apply hinj
    have he := congrArg (fun v => NaiveOrthogonal.affineOverHomEquiv B E v b) ha
    rw [← affineMap_coordinates B a,ComponentAffine.coordinates_spec_comp] at he
    exact he.trans (AlgHom.congr_fun (coordinateFactor_comp R B f g hff hrel) b).symm

variable {H Z : Over (NaiveOrthogonal.Base (A := k))} [IsAffine H.left] [IsAffine Z.left]
/-- Both Gamma-Spec inverses give the unique factor on the same target. -/
theorem exists_unique_factor_of_faithfullyFlat (f : E ⟶ H) (g : E ⟶ Z)
    (hff : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat)
    (hrel : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ E),
      p ≫ f = q ≫ f → p ≫ g = q ≫ g) : ∃! a : H ⟶ Z, f ≫ a = g := by
  have hc : NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing H) E
      (f ≫ (ComponentAffine.globalIso H).hom) = NaiveOrthogonal.globalPullback f := by
    rw [NaiveOrthogonal.affineOverHomEquiv_comp,AffineRegularFunctionDescent.globalIso_coordinates,AlgHom.comp_id]
  obtain ⟨a,ha,_⟩ := exists_unique_factor_affine (NaiveOrthogonal.globalRing H) (NaiveOrthogonal.globalRing Z)
    (f ≫ (ComponentAffine.globalIso H).hom) (g ≫ (ComponentAffine.globalIso Z).hom)
    (by rw [hc];exact hff) (fun X p q h => by
      rw [← Category.assoc,← Category.assoc]
      congr 1
      apply hrel X p q
      apply (cancel_mono (ComponentAffine.globalIso H).hom).mp
      simpa only [Category.assoc] using h)
  have hp : f ≫ ((ComponentAffine.globalIso H).hom ≫ a ≫ (ComponentAffine.globalIso Z).inv) = g := by
    apply (cancel_mono (ComponentAffine.globalIso Z).hom).mp
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using ha
  exact ⟨(ComponentAffine.globalIso H).hom ≫ a ≫ (ComponentAffine.globalIso Z).inv,hp,
    fun b hb => AffineFaithfulFlatReflection.hom_ext f hff b _ (hb.trans hp.symm)⟩
end LocalDensityMass.AffineMorphismDescent
