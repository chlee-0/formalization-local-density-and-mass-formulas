import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic

/-! On an affine group pulled back by scalar extension, the first projection
is the spectrum of the inclusion of the coordinate algebra. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace LocalDensityMass.Manuscript.Section05

universe u

variable {A O : Type u} [CommRing A] [CommRing O] [Algebra A O]

theorem hopfBaseChange_inv_fst (H : CommHopfAlgCat.{u} A) :
    (TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := A) (S := O) H).inv.hom.hom.left ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A H)))
        (Spec.map (CommRingCat.ofHom (algebraMap A O))) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      H →ₐ[A] O ⊗[A] H).toRingHom) := by
  let p : Spec (CommRingCat.of H) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A H))
  let q : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A O))
  let t : Spec (CommRingCat.of (O ⊗[A] H)) ⟶ pullback q p :=
    (pullbackSpecIso A O H).inv
  let u : pullback q p ⟶ pullback p q := (pullbackSymmetry p q).inv
  let v : pullback p q ⟶ Spec (CommRingCat.of H) := pullback.fst p q
  have h := TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_inv_hom_hom_left
    (R := A) (S := O) H
  refine (congrArg (fun f : Spec (CommRingCat.of (O ⊗[A] H)) ⟶ pullback p q => f ≫ v) h).trans ?_
  calc
    (t ≫ u) ≫ v = t ≫ (u ≫ v) := Category.assoc t u v
    _ = t ≫ pullback.snd q p :=
      congrArg (fun f : pullback q p ⟶ Spec (CommRingCat.of H) => t ≫ f)
        (pullbackSymmetry_inv_comp_fst p q)
    _ = _ := pullbackSpecIso_inv_snd A O H

end LocalDensityMass.Manuscript.Section05
