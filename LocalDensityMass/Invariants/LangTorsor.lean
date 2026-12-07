import LocalDensityMass.Geometry.Kernel.IdentityComponent.FiniteFieldLangLiftingCore

/-! The Lang point on an affine left torsor over a finite field.
This provides the rational-point step of `lem:auxiliary-plane-twist`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.Manuscript.Section07

open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

universe u

variable {k : Type u} [Field k]
variable (H S : Type u) [CommRing H] [CommRing S] [Algebra k H] [Algebra k S]

local notation "G" => affine (A := k) H
local notation "X" => affine (A := k) S
local notation "Z" => affine (A := k) (AlgebraicClosure k)

/-- A finite-type affine left torsor under a smooth geometrically connected
affine group over a finite field has a rational point. The action laws are on
closure-valued points and the pair isomorphism is the map
`(g, x) ↦ (g • x, x)`. -/
theorem affineLeftTorsor_nonempty_rationalPoint
    [Fintype k] [GrpObj G] [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum (H ⊗[k] AlgebraicClosure k))]
    [Algebra.FiniteType k S]
    (act : G ⊗ X ⟶ X)
    (actionLaws : (∀ p : Z ⟶ X, lift (1 : Z ⟶ G) p ≫ act = p) ∧
      (∀ (g h : Z ⟶ G) (p : Z ⟶ X),
        lift (g * h) p ≫ act = lift g (lift h p ≫ act) ≫ act))
    (cover : Surjective (X).hom)
    (pair : G ⊗ X ≅ X ⊗ X)
    (pair_hom : pair.hom = lift act (snd G X)) :
    Nonempty (affine (A := k) k ⟶ X) := by
  let projection : X ⟶ affine (A := k) k := affineMap (Algebra.ofId k S)
  let : Surjective projection.left := cover
  let : IsAffine (X).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of S)))
  let : IsAffine (affine (A := k) k).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
  let : LocallyOfFiniteType (X).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  let : LocallyOfFiniteType (affine (A := k) k).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨x, _⟩ := AffineGeometricFinite.closure_points_surjective projection
    (affineMap (Algebra.ofId k (AlgebraicClosure k)))
  let Fx := x ≫ FiniteFieldScheme.frobenius k S
  let t := lift x Fx ≫ pair.inv
  have ht : t ≫ lift act (snd G X) = lift x Fx := by
    simp only [t, ← pair_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hfirst : t ≫ act = x := by
    simpa only [Category.assoc, lift_fst] using
      congrArg (fun f : Z ⟶ X ⊗ X => f ≫ fst X X) ht
  have hsecond : t ≫ snd G X = Fx := by
    simpa only [Category.assoc, lift_snd] using
      congrArg (fun f : Z ⟶ X ⊗ X => f ≫ snd X X) ht
  let b := t ≫ fst G X
  have hb : lift b Fx ≫ act = x := by
    have hlift : lift b Fx = t := by
      apply CartesianMonoidalCategory.hom_ext
      · exact lift_fst _ _
      · exact (lift_snd _ _).trans hsecond.symm
    rw [hlift, hfirst]
  obtain ⟨a, ha⟩ := FiniteFieldLangLift.lang_field_surjective H b
  change a ≫ FiniteFieldScheme.lang k H = b at ha
  rw [FiniteFieldScheme.lang_points] at ha
  have haF : a ≫ FiniteFieldScheme.frobenius k H = a * b :=
    (inv_mul_eq_iff_eq_mul).mp ha
  have actionF (g : Z ⟶ G) (p : Z ⟶ X) :
      (lift g p ≫ act) ≫ FiniteFieldScheme.frobenius k S =
        lift (g ≫ FiniteFieldScheme.frobenius k H)
          (p ≫ FiniteFieldScheme.frobenius k S) ≫ act := by
    rw [← FiniteFieldLangLift.frobenius_natural _ (lift g p ≫ act),
      ← FiniteFieldLangLift.frobenius_natural _ g,
      ← FiniteFieldLangLift.frobenius_natural _ p, ← Category.assoc, comp_lift]
  have hfixed : (lift a x ≫ act) ≫ FiniteFieldScheme.frobenius k S = lift a x ≫ act := by
    rw [actionF, haF]
    change lift (a * b) Fx ≫ act = lift a x ≫ act
    rw [actionLaws.2, hb]
  obtain ⟨p, _⟩ := FiniteFieldLangLift.rational_of_frobenius_fixed S (lift a x ≫ act) hfixed
  exact ⟨p⟩

end LocalDensityMass.Manuscript.Section07
