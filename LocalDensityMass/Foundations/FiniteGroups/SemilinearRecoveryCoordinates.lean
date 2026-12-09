import LocalDensityMass.Geometry.Components.RationalDescent.ComponentAffineFieldBaseChange
import LocalDensityMass.Geometry.Components.RationalDescent.TensorScalarComponentGroups

/-! Whole semilinear scalar recovery diagrams and field point coordinates.
Ordinary algebra maps and inverses retain every tensor coefficient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.SemilinearRecovery
universe u

def conjugate {B C : Type u} [CommRing B] [CommRing C] (e : B ≃+* C) (f : B ≃+* B) : C ≃+* C :=
  e.symm.trans (f.trans e)

theorem conjugate_apply_recovery {B C : Type u} [CommRing B] [CommRing C]
    (e : B ≃+* C) (f : B ≃+* B) (b : B) : conjugate e f (e b) = e (f b) := by
  change e (f (e.symm (e b))) = _
  rw [RingEquiv.symm_apply_apply]

theorem conjugate_refl {B C : Type u} [CommRing B] [CommRing C] (e : B ≃+* C) :
    conjugate e (RingEquiv.refl _) = RingEquiv.refl _ := by
  apply RingEquiv.ext
  intro c
  exact e.apply_symm_apply c

theorem conjugate_trans {B C : Type u} [CommRing B] [CommRing C]
    (e : B ≃+* C) (s t : B ≃+* B) :
    conjugate e (s.trans t) = (conjugate e s).trans (conjugate e t) := by
  apply RingEquiv.ext
  intro c
  change e (t (s (e.symm c))) = e (t (e.symm (e (s (e.symm c)))))
  rw [RingEquiv.symm_apply_apply]

/-- Characteristic functions detect class labels over every field. -/
theorem functions_detect {E C : Type u} [Field E] [DecidableEq C] {c d : C}
    (h : ∀ f : C → E, f c = f d) : c = d := by
  by_contra hn
  have hv := h (Pi.single (M := fun _ : C => E) c 1)
  simp only [Pi.single_apply, ite_true, if_neg (fun hd : d = c => hn hd.symm)] at hv
  exact one_ne_zero hv

/-- Whole recovered comparison diagram follows from maps/inverses. -/
theorem conjugate_natural {B S C R : Type u} [CommRing B] [CommRing S] [CommRing C] [CommRing R]
    (ρ : B ≃+* C) (α : S ≃+* R) (f : B →+* S) (θ : C →+* R)
    (t : B ≃+* B) (s : S ≃+* S)
    (hsquare : ∀ b, θ (ρ b) = α (f b)) (hnatural : ∀ b, s (f b) = f (t b)) :
    (conjugate α s).toRingHom.comp θ = θ.comp (conjugate ρ t).toRingHom := by
  apply RingHom.ext
  intro c
  obtain ⟨b, rfl⟩ := ρ.surjective c
  change conjugate α s (θ (ρ b)) = θ (conjugate ρ t (ρ b))
  rw [hsquare, conjugate_apply_recovery, conjugate_apply_recovery, hsquare, hnatural]

section Scalar
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
local instance naturalRightB : Algebra E (B ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance naturalRightS : Algebra E (S ⊗[k] E) := Algebra.TensorProduct.rightAlgebra

/-- Entire coordinate scalar diagram, before any recovery. -/
theorem tensor_natural (f : B →ₐ[k] S) (τ : E ≃ₐ[k] E) (z : B ⊗[k] E) :
    TensorScalarComponent.ringEquiv S τ (ComponentAffineField.coordinateMap E f z) =
      ComponentAffineField.coordinateMap E f (TensorScalarComponent.ringEquiv B τ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a => rfl
end Scalar

section Scheme
variable {E B C : Type u} [Field E] [CommRing B] [Algebra E B] [CommRing C] [Algebra E C]

/-- Full scheme scalar conjugation is Spec of the same recovered ring map. -/
theorem conjugate_spec (e : B ≃ₐ[E] C) (f : B ≃+* B) :
    ((Over.forget _).mapIso (ComponentAffine.algebraIso e)).hom ≫
      (Scheme.Spec.mapIso f.toCommRingCatIso.op).hom ≫
        ((Over.forget _).mapIso (ComponentAffine.algebraIso e).symm).hom =
    Spec.map (CommRingCat.ofHom (conjugate e.toRingEquiv f).toRingHom) := by
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
end Scheme

section Points
variable {k E B : Type u} [Field k] [Field E] [Algebra k E] [CommRing B] [Algebra E B]

/-- Full semilinear point scheme law reflects all evaluation coordinates. -/
theorem point_coordinates (τ : E ≃ₐ[k] E) (e : B ≃+* B)
    (p q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) B))
    (h : q.left = (TensorScalarComponent.fieldIso τ).inv ≫ p.left ≫ Spec.map (CommRingCat.ofHom e.toRingHom))
    (b : B) :
    ComponentAffine.fieldPointCoordinates q b = τ.symm (ComponentAffine.fieldPointCoordinates p (e b)) := by
  have heq : CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates q).toRingHom =
      CommRingCat.ofHom (τ.symm.toRingHom.comp ((ComponentAffine.fieldPointCoordinates p).toRingHom.comp e.toRingHom)) := by
    apply Spec.map_injective
    change Spec.map (CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates q).toRingHom) =
      Spec.map (CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates p).toRingHom ≫ CommRingCat.ofHom τ.symm.toRingHom)
    rw [Spec.map_comp, Spec.map_comp, ComponentAffine.fieldPointCoordinates_spec,
      ComponentAffine.fieldPointCoordinates_spec]
    exact h
  exact congrArg (fun f : CommRingCat.of B ⟶ CommRingCat.of E => f b) heq
end Points
section Projection
variable {k E B C : Type u} [Field k] [Field E] [Algebra k E]
  [CommRing B] [Algebra E B] [CommRing C] [Algebra E C]

theorem conjugate_coeff (e : B ≃ₐ[E] C) (s : B ≃+* B) (τ : E ≃ₐ[k] E)
    (hs : ∀ a, s (algebraMap E B a) = algebraMap E B (τ a)) (a : E) :
    conjugate e.toRingEquiv s (algebraMap E C a) = algebraMap E C (τ a) := by
  calc
    conjugate e.toRingEquiv s (algebraMap E C a) = conjugate e.toRingEquiv s (e (algebraMap E B a)) :=
      congrArg (conjugate e.toRingEquiv s) (e.commutes a).symm
    _ = e (s (algebraMap E B a)) := conjugate_apply_recovery e.toRingEquiv s _
    _ = e (algebraMap E B (τ a)) := congrArg e (hs a)
    _ = algebraMap E C (τ a) := e.commutes _

theorem scheme_projection (s : C ≃+* C) (τ : E ≃ₐ[k] E)
    (hs : ∀ a, s (algebraMap E C a) = algebraMap E C (τ a)) :
    Spec.map (CommRingCat.ofHom s.toRingHom) ≫ (AffineEtaleReduction.affine (A := E) C).hom =
      (AffineEtaleReduction.affine (A := E) C).hom ≫ (TensorScalarComponent.fieldIso τ).hom := by
  change Spec.map (CommRingCat.ofHom s.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap E C)) =
    Spec.map (CommRingCat.ofHom (algebraMap E C)) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  exact hs a
theorem conjugate_projection (e : B ≃ₐ[E] C) (s : B ≃+* B) (τ : E ≃ₐ[k] E)
    (hs : ∀ a, s (algebraMap E B a) = algebraMap E B (τ a)) :
    Spec.map (CommRingCat.ofHom (conjugate e.toRingEquiv s).toRingHom) ≫
      (AffineEtaleReduction.affine (A := E) C).hom =
    (AffineEtaleReduction.affine (A := E) C).hom ≫ (TensorScalarComponent.fieldIso τ).hom :=
  scheme_projection _ τ (conjugate_coeff e s τ hs)
end Projection
end LocalDensityMass.SemilinearRecovery
