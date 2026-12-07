import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroup

/-! Affine group factors preserve multiplication, reflected through the
same invariant inclusion and its injective tensor square. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineGroupMorphismCoordinates
universe u
variable {k R A : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (AffineEtaleReduction.affine (A := k) R)]
  [GrpObj (AffineEtaleReduction.affine (A := k) A)]
  (θ : R →ₐ[k] A) [IsMonHom (AffineEtaleReduction.affineMap θ)]

/-- Group maps preserve the whole extracted counit. -/
theorem counit : (AffineEtaleReduction.counit (A := k) A).comp θ =
    AffineEtaleReduction.counit (A := k) R := by
  have he : (1 : AffineEtaleReduction.affine (A := k) k ⟶ AffineEtaleReduction.affine (A := k) A) ≫
      AffineEtaleReduction.affineMap θ = 1 := MonObj.one_comp _
  have hc := congrArg (AffineEtaleReduction.coordinates R) he
  rw [AffineGlobalCoordinates.coordinates_postcomp] at hc
  exact hc

/-- Group maps preserve the entire extracted comultiplication. -/
theorem comultiplication : (AffineEtaleReduction.comultiplication (A := k) A).comp θ =
    (Algebra.TensorProduct.map θ θ).comp (AffineEtaleReduction.comultiplication (A := k) R) := by
  let p := AffineEtaleReduction.affineMap (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
  let q := AffineEtaleReduction.affineMap (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
  have he : (p*q) ≫ AffineEtaleReduction.affineMap θ =
      (p ≫ AffineEtaleReduction.affineMap θ) * (q ≫ AffineEtaleReduction.affineMap θ) := MonObj.mul_comp _ _ _
  have hc := congrArg (AffineEtaleReduction.coordinates R) he
  rw [AffineGlobalCoordinates.coordinates_postcomp] at hc
  change (AffineEtaleReduction.comultiplication (A := k) A).comp θ =
    AffineEtaleReduction.coordinates R
      ((p ≫ AffineEtaleReduction.affineMap θ) * (q ≫ AffineEtaleReduction.affineMap θ)) at hc
  rw [AffineEtaleReduction.coordinates_mul, AffineGlobalCoordinates.coordinates_postcomp,
    AffineGlobalCoordinates.coordinates_postcomp] at hc
  change (AffineEtaleReduction.comultiplication (A := k) A).comp θ =
    (Algebra.TensorProduct.productMap ((AffineEtaleReduction.coordinates A p).comp θ)
      ((AffineEtaleReduction.coordinates A q).comp θ)).comp
        (AffineEtaleReduction.comultiplication (A := k) R) at hc
  rw [ComponentAffine.productMap_map] at hc
  dsimp only [p, q] at hc
  rw [AffineEtaleReduction.coordinates_affineMap, AffineEtaleReduction.coordinates_affineMap,
    ComponentAffine.productMap_inclusions, AlgHom.id_comp] at hc
  exact hc
end LocalDensityMass.AffineGroupMorphismCoordinates

namespace LocalDensityMass.AffineHopfSubalgebra
universe u
variable {k A R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (AffineEtaleReduction.affine (A := k) A)] (B : Subalgebra k A)
  [GrpObj (AffineEtaleReduction.affine (A := k) B)] [GrpObj (AffineEtaleReduction.affine (A := k) R)]
  [IsMonHom (AffineEtaleReduction.affineMap B.val)]
  (θ : R →ₐ[k] B) [IsMonHom (AffineEtaleReduction.affineMap (B.val.comp θ))]

/-- Reflection of group laws through invariant coordinates.
No point-surjectivity or faithfully-flat quotient premise is used. -/
theorem factor_isMonHom : IsMonHom (AffineEtaleReduction.affineMap θ) := by
  apply ComponentAffine.isMonHom_from_coordinates θ
    (AffineEtaleReduction.counit (A := k) R) (AffineEtaleReduction.comultiplication (A := k) R)
    (ComponentAffine.extracted_counit) (ComponentAffine.extracted_comultiplication)
  · have he := AffineGroupMorphismCoordinates.counit (B.val.comp θ)
    have hi := AffineGroupMorphismCoordinates.counit B.val
    rw [← AlgHom.comp_assoc, hi] at he
    exact he
  · have he := AffineGroupMorphismCoordinates.comultiplication (B.val.comp θ)
    have hi := AffineGroupMorphismCoordinates.comultiplication B.val
    rw [← AlgHom.comp_assoc, hi, AlgHom.comp_assoc] at he
    have hm : Algebra.TensorProduct.map (B.val.comp θ) (B.val.comp θ) =
        (Algebra.TensorProduct.map B.val B.val).comp (Algebra.TensorProduct.map θ θ) := by
      apply AlgHom.ext
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [AlgHom.comp_apply, map_add, hx, hy]
      | tmul x y => rfl
    rw [hm, AlgHom.comp_assoc] at he
    apply AlgHom.ext
    intro b
    exact TensorSubalgebraIntersection.square_injective B (congrArg (fun f => f b) he)
end LocalDensityMass.AffineHopfSubalgebra

namespace LocalDensityMass.RightInvariantAffine
universe u
variable {k : Type u} [Field k]
attribute [local instance] Over.cartesianMonoidalCategory
variable {G H E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H] [GrpObj E]
  [IsAffine G.left] [IsAffine H.left] [IsAffine E.left] (j : H ⟶ G) [IsMonHom j]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j X).range.Normal)
include hN

/-- An ordinary affine group map's existing factor is itself a group
map. Public source applications construct the factor and whole triangle internally. -/
theorem scheme_factor_isMonHom (f : G ⟶ E) [IsMonHom f] (q : object j ⟶ E)
    (hq : projection j ≫ q = f) : letI := group j hN; IsMonHom q := by
  letI := group j hN
  letI : GrpObj (AffineEtaleReduction.affine (A := k) (invariants j)) := group j hN
  letI := AffineFieldFlat.coordinateGroup G
  letI := AffineFieldFlat.coordinateGroup E
  have hp : IsMonHom (projection j) := projection_isMonHom j hN
  have hGh : IsMonHom (ComponentAffine.globalIso G).hom := CategoryTheory.isMonHom_ofIso _
  letI := hGh
  have hGi : IsMonHom (ComponentAffine.globalIso G).inv := CategoryTheory.instIsMonHomInvOfHom _
  have hEh : IsMonHom (ComponentAffine.globalIso E).hom := CategoryTheory.isMonHom_ofIso _
  letI := hEh
  have hEi : IsMonHom (ComponentAffine.globalIso E).inv := CategoryTheory.instIsMonHomInvOfHom _
  let θ := AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing E) (q ≫ (ComponentAffine.globalIso E).hom)
  have hθ : AffineEtaleReduction.affineMap θ = q ≫ (ComponentAffine.globalIso E).hom :=
    AffineEtaleReduction.affineMap_coordinates _ _
  have hi : AffineEtaleReduction.affineMap (invariants j).val =
      (ComponentAffine.globalIso G).inv ≫ projection j := by
    have h := congrArg (fun a : G ⟶ object j => (ComponentAffine.globalIso G).inv ≫ a)
      (projection_expression j)
    have hc : (ComponentAffine.globalIso G).inv ≫
        ((ComponentAffine.globalIso G).hom ≫ AffineEtaleReduction.affineMap (invariants j).val) =
        AffineEtaleReduction.affineMap (invariants j).val :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun a => a ≫ AffineEtaleReduction.affineMap (invariants j).val)
          (Iso.inv_hom_id (ComponentAffine.globalIso G))).trans (Category.id_comp _))
    exact (h.trans hc).symm
  letI : IsMonHom (AffineEtaleReduction.affineMap (invariants j).val) := by
    have hh := @CategoryTheory.instIsMonHomComp _ _ _ _ G (object j) _ _ _
      (ComponentAffine.globalIso G).inv (projection j) hGi hp
    exact hi.symm ▸ hh
  have ht : AffineEtaleReduction.affineMap ((invariants j).val.comp θ) =
      (ComponentAffine.globalIso G).inv ≫ (f ≫ (ComponentAffine.globalIso E).hom) := by
    calc
      AffineEtaleReduction.affineMap ((invariants j).val.comp θ) =
          AffineEtaleReduction.affineMap (invariants j).val ≫ AffineEtaleReduction.affineMap θ :=
        AffineEtaleReduction.affineMap_comp _ _
      _ = ((ComponentAffine.globalIso G).inv ≫ projection j) ≫ AffineEtaleReduction.affineMap θ :=
        congrArg (fun a : AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing G) ⟶
          object j => a ≫ AffineEtaleReduction.affineMap θ) hi
      _ = (ComponentAffine.globalIso G).inv ≫ (projection j ≫ AffineEtaleReduction.affineMap θ) :=
        Category.assoc _ _ _
      _ = (ComponentAffine.globalIso G).inv ≫ (projection j ≫ (q ≫ (ComponentAffine.globalIso E).hom)) :=
        congrArg (fun a => (ComponentAffine.globalIso G).inv ≫ (projection j ≫ a)) hθ
      _ = (ComponentAffine.globalIso G).inv ≫ ((projection j ≫ q) ≫ (ComponentAffine.globalIso E).hom) :=
        congrArg (fun a => (ComponentAffine.globalIso G).inv ≫ a) (Category.assoc _ _ _).symm
      _ = (ComponentAffine.globalIso G).inv ≫ (f ≫ (ComponentAffine.globalIso E).hom) :=
        congrArg (fun a : G ⟶ E => (ComponentAffine.globalIso G).inv ≫ (a ≫ (ComponentAffine.globalIso E).hom)) hq
  letI : IsMonHom (AffineEtaleReduction.affineMap ((invariants j).val.comp θ)) := by
    have hh := @CategoryTheory.instIsMonHomComp _ _ _ _ G _ _ _ _
      (ComponentAffine.globalIso G).inv (f ≫ (ComponentAffine.globalIso E).hom) hGi
      (@CategoryTheory.instIsMonHomComp _ _ _ G E _ _ _ _ f (ComponentAffine.globalIso E).hom inferInstance hEh)
    exact ht.symm ▸ hh
  have hfactor : IsMonHom (AffineEtaleReduction.affineMap θ) := AffineHopfSubalgebra.factor_isMonHom (invariants j) θ
  have he : q = AffineEtaleReduction.affineMap θ ≫ (ComponentAffine.globalIso E).inv := by
    have hc : (q ≫ (ComponentAffine.globalIso E).hom) ≫ (ComponentAffine.globalIso E).inv = q :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun a => q ≫ a) (Iso.hom_inv_id (ComponentAffine.globalIso E))).trans
          (Category.comp_id _))
    exact ((congrArg (fun a => a ≫ (ComponentAffine.globalIso E).inv) hθ).trans hc).symm
  have hh := @CategoryTheory.instIsMonHomComp _ _ _ (object j) _ E _ _ _
    (AffineEtaleReduction.affineMap θ) (ComponentAffine.globalIso E).inv hfactor hEi
  exact he.symm ▸ hh

end LocalDensityMass.RightInvariantAffine
