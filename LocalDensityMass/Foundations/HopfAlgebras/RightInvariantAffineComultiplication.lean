import LocalDensityMass.Foundations.AffineGeometry.Coordinates.RightInvariantAffineCoordinates
import LocalDensityMass.Foundations.FlatDescent.TensorSubalgebraIntersection
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineInverse
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic

/-! Comultiplication of the same right-invariant algebra.
True universal affine test points derive both entire tensor equalizer equations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.RightInvariantAffine
universe u
variable {k : Type u} [Field k]
attribute [local instance] Over.cartesianMonoidalCategory
variable {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [IsAffine H.left] (j : H ⟶ G) [IsMonHom j]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j X).range.Normal)
include hN

omit hN [GrpObj G] [GrpObj H] [IsMonHom j] in
local instance deltaPairAffine : IsAffine (G ⊗ H).left := by
  change IsAffine (CategoryTheory.Limits.pullback G.hom H.hom)
  letI : IsAffine (NaiveOrthogonal.Base (A := k)) := inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
  letI : IsAffineHom H.hom := isAffineHom_of_isAffine _
  letI : IsAffineHom (CategoryTheory.Limits.pullback.fst G.hom H.hom) := inferInstance
  exact isAffine_of_isAffineHom (CategoryTheory.Limits.pullback.fst G.hom H.hom)

omit [IsAffine G.left] [IsAffine H.left] in
/-- Right translation in the FIRST product factor is converted to a left
coset of the whole product by normality on the same test. -/
theorem projection_product_first_coset (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ G) (u : X ⟶ H) :
    ((p * (u ≫ j)) * q) ≫ projection j = (p*q) ≫ projection j := by
  obtain ⟨v, hv⟩ := (hN X).conj_mem (u ≫ j) ⟨u, rfl⟩ p
  change v ≫ j = p * (u ≫ j) * p⁻¹ at hv
  have he : (p * (u ≫ j)) * q = (v ≫ j) * (p*q) := by rw [hv]; group
  rw [he]
  exact projection_left_coset j hN X (p*q) v

omit hN [GrpObj G] [GrpObj H] [IsMonHom j] [IsAffine G.left] [IsAffine H.left] in
theorem first_productMap {A C : Type u} [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) :
    Algebra.TensorProduct.productMap
      ((Algebra.TensorProduct.includeLeft : C →ₐ[k] C ⊗[k] A).comp f)
      Algebra.TensorProduct.includeRight = Algebra.TensorProduct.map f (AlgHom.id k A) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp only [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

omit hN [GrpObj G] [GrpObj H] [IsMonHom j] [IsAffine G.left] [IsAffine H.left] in
theorem second_productMap {A C : Type u} [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) :
    Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft
      ((Algebra.TensorProduct.includeRight : C →ₐ[k] A ⊗[k] C).comp f) =
      Algebra.TensorProduct.map (AlgHom.id k A) f := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp only [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- Entire FIRST-factor equalizer equation for every ambient delta(b),
derived on the universal true (G x H)-coordinate/algebra test. -/
theorem delta_first_equalizer (b : invariants j) :
    Algebra.TensorProduct.map (NaiveOrthogonal.globalPullback (action j))
        (AlgHom.id k (NaiveOrthogonal.globalRing G)) (ambientDelta (G := G) b.val) =
      Algebra.TensorProduct.map (NaiveOrthogonal.globalPullback (fst G H))
        (AlgHom.id k (NaiveOrthogonal.globalRing G)) (ambientDelta (G := G) b.val) := by
  let C := NaiveOrthogonal.globalRing (G ⊗ H)
  let A := NaiveOrthogonal.globalRing G
  let X := AffineEtaleReduction.affine (A := k) (C ⊗[k] A)
  let θ : C →ₐ[k] C ⊗[k] A := Algebra.TensorProduct.includeLeft
  let ψ : A →ₐ[k] C ⊗[k] A := Algebra.TensorProduct.includeRight
  let p : X ⟶ G ⊗ H := AffineEtaleReduction.affineMap θ ≫ (ComponentAffine.globalIso (G ⊗ H)).inv
  let q : X ⟶ G := AffineEtaleReduction.affineMap ψ ≫ (ComponentAffine.globalIso G).inv
  have hp : p ≫ action j = (p ≫ fst G H) * ((p ≫ snd G H) ≫ j) := by
    simp only [action, MonObj.comp_mul, Category.assoc]
  have he : ((p ≫ action j)*q) ≫ projection j = ((p ≫ fst G H)*q) ≫ projection j := by
    rw [hp]
    exact projection_product_first_coset j hN X _ _ _
  have hF : AffineEtaleReduction.coordinates A ((p ≫ action j) ≫ (ComponentAffine.globalIso G).hom) =
      θ.comp (NaiveOrthogonal.globalPullback (action j)) := AffineGlobalCoordinates.point_coordinates _ θ
  have hP : AffineEtaleReduction.coordinates A ((p ≫ fst G H) ≫ (ComponentAffine.globalIso G).hom) =
      θ.comp (NaiveOrthogonal.globalPullback (fst G H)) := AffineGlobalCoordinates.point_coordinates _ θ
  have hq : AffineEtaleReduction.coordinates A (q ≫ (ComponentAffine.globalIso G).hom) = ψ :=
    AffineGlobalCoordinates.universal_coordinates G ψ
  have hc := congrArg (fun f : X ⟶ object j => AffineEtaleReduction.coordinates (invariants j) f b) he
  have hL := congrArg (fun f : invariants j →ₐ[k] C ⊗[k] A => f b)
    (projection_product_coordinates j (p ≫ action j) q)
  have hR := congrArg (fun f : invariants j →ₐ[k] C ⊗[k] A => f b)
    (projection_product_coordinates j (p ≫ fst G H) q)
  have hw := hL.symm.trans (hc.trans hR)
  rw [hF,hP,hq] at hw
  change (Algebra.TensorProduct.productMap (θ.comp _) ψ) (ambientDelta (G := G) b.val) =
    (Algebra.TensorProduct.productMap (θ.comp _) ψ) (ambientDelta (G := G) b.val) at hw
  rw [first_productMap, first_productMap] at hw
  exact hw

omit hN [GrpObj H] [IsMonHom j] in
/-- Entire SECOND-factor equalizer equation follows from the whole right
coset equation and associativity, without a normality premise. -/
theorem delta_second_equalizer (b : invariants j) :
    Algebra.TensorProduct.map (AlgHom.id k (NaiveOrthogonal.globalRing G))
        (NaiveOrthogonal.globalPullback (action j)) (ambientDelta (G := G) b.val) =
      Algebra.TensorProduct.map (AlgHom.id k (NaiveOrthogonal.globalRing G))
        (NaiveOrthogonal.globalPullback (fst G H)) (ambientDelta (G := G) b.val) := by
  let C := NaiveOrthogonal.globalRing (G ⊗ H)
  let A := NaiveOrthogonal.globalRing G
  let X := AffineEtaleReduction.affine (A := k) (A ⊗[k] C)
  let θ : C →ₐ[k] A ⊗[k] C := Algebra.TensorProduct.includeRight
  let ψ : A →ₐ[k] A ⊗[k] C := Algebra.TensorProduct.includeLeft
  let p : X ⟶ G ⊗ H := AffineEtaleReduction.affineMap θ ≫ (ComponentAffine.globalIso (G ⊗ H)).inv
  let q : X ⟶ G := AffineEtaleReduction.affineMap ψ ≫ (ComponentAffine.globalIso G).inv
  have hp : p ≫ action j = (p ≫ fst G H) * ((p ≫ snd G H) ≫ j) := by
    simp only [action, MonObj.comp_mul, Category.assoc]
  have he : (q*(p ≫ action j)) ≫ projection j = (q*(p ≫ fst G H)) ≫ projection j := by
    rw [hp, ← mul_assoc]
    exact projection_right_coset j X (q*(p ≫ fst G H)) (p ≫ snd G H)
  have hF : AffineEtaleReduction.coordinates A ((p ≫ action j) ≫ (ComponentAffine.globalIso G).hom) =
      θ.comp (NaiveOrthogonal.globalPullback (action j)) := AffineGlobalCoordinates.point_coordinates _ θ
  have hP : AffineEtaleReduction.coordinates A ((p ≫ fst G H) ≫ (ComponentAffine.globalIso G).hom) =
      θ.comp (NaiveOrthogonal.globalPullback (fst G H)) := AffineGlobalCoordinates.point_coordinates _ θ
  have hq : AffineEtaleReduction.coordinates A (q ≫ (ComponentAffine.globalIso G).hom) = ψ :=
    AffineGlobalCoordinates.universal_coordinates G ψ
  have hc := congrArg (fun f : X ⟶ object j => AffineEtaleReduction.coordinates (invariants j) f b) he
  have hL := congrArg (fun f : invariants j →ₐ[k] A ⊗[k] C => f b)
    (projection_product_coordinates j q (p ≫ action j))
  have hR := congrArg (fun f : invariants j →ₐ[k] A ⊗[k] C => f b)
    (projection_product_coordinates j q (p ≫ fst G H))
  have hw := hL.symm.trans (hc.trans hR)
  rw [hF,hP,hq] at hw
  change (Algebra.TensorProduct.productMap ψ (θ.comp _)) (ambientDelta (G := G) b.val) =
    (Algebra.TensorProduct.productMap ψ (θ.comp _)) (ambientDelta (G := G) b.val) at hw
  rw [second_productMap, second_productMap] at hw
  exact hw

/-- Both entire equalizer equations construct the unique B tensor B
preimage of every ambient comultiplication coefficient. -/
theorem delta_preimage (b : invariants j) :
    ∃! w : invariants j ⊗[k] invariants j,
      Algebra.TensorProduct.map (invariants j).val (invariants j).val w = ambientDelta (G := G) b.val :=
  TensorSubalgebraIntersection.preimage_of_equalizer (invariants j)
    (NaiveOrthogonal.globalPullback (action j)) (NaiveOrthogonal.globalPullback (fst G H))
    (fun _ => Iff.rfl) _ (delta_first_equalizer j hN b) (delta_second_equalizer j b)

def deltaValue (b : invariants j) : invariants j ⊗[k] invariants j :=
  Classical.choose (delta_preimage j hN b)

theorem deltaValue_spec (b : invariants j) :
    Algebra.TensorProduct.map (invariants j).val (invariants j).val (deltaValue j hN b) =
      ambientDelta (G := G) b.val := (Classical.choose_spec (delta_preimage j hN b)).1

/-- Entire base-field comultiplication, with its algebra laws reflected
through the injective both-factor inclusion. -/
def comultiplication : invariants j →ₐ[k] invariants j ⊗[k] invariants j where
  toFun := deltaValue j hN
  map_zero' := by
    apply TensorSubalgebraIntersection.square_injective (invariants j)
    rw [deltaValue_spec, map_zero]
    exact map_zero _
  map_one' := by
    apply TensorSubalgebraIntersection.square_injective (invariants j)
    rw [deltaValue_spec, map_one]
    exact map_one _
  map_add' b c := by
    apply TensorSubalgebraIntersection.square_injective (invariants j)
    rw [map_add, deltaValue_spec, deltaValue_spec, deltaValue_spec]
    exact map_add _ _ _
  map_mul' b c := by
    apply TensorSubalgebraIntersection.square_injective (invariants j)
    rw [map_mul, deltaValue_spec, deltaValue_spec, deltaValue_spec]
    exact map_mul _ _ _
  commutes' a := by
    apply TensorSubalgebraIntersection.square_injective (invariants j)
    rw [deltaValue_spec]
    exact (congrArg (ambientDelta (G := G)) ((invariants j).val.commutes a)).trans
      ((ambientDelta (G := G)).commutes a) |>.trans
        ((Algebra.TensorProduct.map (invariants j).val (invariants j).val).commutes a).symm

theorem comultiplication_coordinates :
    (Algebra.TensorProduct.map (invariants j).val (invariants j).val).comp (comultiplication j hN) =
      (ambientDelta (G := G)).comp (invariants j).val :=
  AlgHom.ext (deltaValue_spec j hN)

/-- Same projection preserves the constructed entire coproduct over
every receiving algebra, including zero and nonreduced rings. -/
theorem projection_product_delta {T : Type u} [CommRing T] [Algebra k T]
    (p q : AffineEtaleReduction.affine (A := k) T ⟶ G) :
    AffineEtaleReduction.coordinates (invariants j) ((p*q) ≫ projection j) =
      (Algebra.TensorProduct.productMap
        (AffineEtaleReduction.coordinates (invariants j) (p ≫ projection j))
        (AffineEtaleReduction.coordinates (invariants j) (q ≫ projection j))).comp
          (comultiplication j hN) := by
  rw [projection_product_coordinates]
  have hp : AffineEtaleReduction.coordinates (invariants j) (p ≫ projection j) =
      (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
        (p ≫ (ComponentAffine.globalIso G).hom)).comp (invariants j).val := by
    rw [projection_expression, ← Category.assoc, AffineGlobalCoordinates.coordinates_postcomp]
  have hq : AffineEtaleReduction.coordinates (invariants j) (q ≫ projection j) =
      (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
        (q ≫ (ComponentAffine.globalIso G).hom)).comp (invariants j).val := by
    rw [projection_expression, ← Category.assoc, AffineGlobalCoordinates.coordinates_postcomp]
  rw [hp, hq, ComponentAffine.productMap_map, AlgHom.comp_assoc, comultiplication_coordinates]

end LocalDensityMass.RightInvariantAffine
