import LocalDensityMass.Foundations.Smoothness.ClassicalSmoothness
import LocalDensityMass.Foundations.Smoothness.DualNumberSmooth

/-! # Tangent-space criterion for smoothness

Over an algebraically closed field K, a morphism between smooth affine K-schemes
is smooth if tangent vectors lift over every K-point. Passing to the spectra of
the coordinate algebras turns the geometric lifting condition into the lifting
condition for K-algebra maps to the dual numbers. See Milne, *Algebraic Groups*,
Appendix A.71. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open LocalDensityMass.AffineEtaleReduction (affine affineMap affineMap_comp coordinates
  coordinates_affineMap affineMap_coordinates coordinates_comp)

namespace LocalDensityMass.Foundations.Smoothness

universe u

variable {K : Type u} [Field K]

/-- Lifting tangent vectors along a morphism over `Spec K`. -/
def TangentLifts {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ Y) : Prop :=
  ∀ (x : affine (A := K) K ⟶ X) (p : affine (A := K) (DualNumber K) ⟶ Y),
    affineMap (TrivSqZeroExt.fstHom K K K) ≫ p = x ≫ f →
    ∃ q : affine (A := K) (DualNumber K) ⟶ X,
      affineMap (TrivSqZeroExt.fstHom K K K) ≫ q = x ∧ q ≫ f = p

/-- The premise is invariant under isomorphisms of source and target. -/
theorem TangentLifts.of_iso {X Y X' Y' : Over (NaiveOrthogonal.Base (A := K))}
    {f : X ⟶ Y} (h : TangentLifts f) (eX : X ≅ X') (eY : Y ≅ Y') :
    TangentLifts (eX.inv ≫ f ≫ eY.hom) := by
  intro x p hp
  obtain ⟨q, hq1, hq2⟩ := h (x ≫ eX.inv) (p ≫ eY.inv) (by
    rw [← Category.assoc, hp]
    simp [Category.assoc])
  refine ⟨q ≫ eX.hom, ?_, ?_⟩
  · rw [← Category.assoc, hq1]
    simp
  · simp [Category.assoc, reassoc_of% hq2]

/-- The affine case, for an algebra map `α : A → B`. -/
theorem smooth_affineMap_of_tangentLifts [IsAlgClosed K] {A B : Type u}
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra.Smooth K A] [Algebra.Smooth K B] (α : A →ₐ[K] B)
    (h : TangentLifts (affineMap α)) : Smooth (affineMap α).left := by
  let _ : Algebra A B := α.toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq fun k => (α.commutes k).symm
  have hα : IsScalarTower.toAlgHom K A B = α := by ext; rfl
  have hs : Algebra.Smooth A B := by
    apply smooth_of_dualNumberLifts (K := K)
    intro x p hp
    obtain ⟨q, hq1, hq2⟩ := h (affineMap x) (affineMap p) (by
      rw [← affineMap_comp, ← affineMap_comp, hp, hα])
    refine ⟨coordinates B q, ?_, ?_⟩
    · have := congrArg (coordinates B) hq1
      rwa [coordinates_comp, coordinates_affineMap] at this
    · rw [hα]
      have := congrArg (coordinates A) hq2
      rw [← affineMap_coordinates B q, ← affineMap_comp, coordinates_affineMap,
        coordinates_affineMap] at this
      exact this
  change Smooth (Spec.map (CommRingCat.ofHom α.toRingHom))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap (R := A) (S := B)).mpr hs

/-- The global-section algebra structure of an object over `Spec K`. -/
abbrev globalAlgebra (X : Over (NaiveOrthogonal.Base (A := K))) : Algebra K Γ(X.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ X.hom.appTop).hom.toAlgebra

/-- An affine object over `Spec K` is isomorphic to `affine` of its global sections. -/
def isoAffine (X : Over (NaiveOrthogonal.Base (A := K))) [IsAffine X.left] :
    letI := globalAlgebra X
    X ≅ affine (A := K) Γ(X.left, ⊤) :=
  letI := globalAlgebra X
  Over.isoMk X.left.isoSpec (by
    change X.left.isoSpec.hom ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ X.hom.appTop) = X.hom
    rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
      Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id])

/-- Over an algebraically closed field, the dual-number lifting condition implies smoothness. -/
theorem tangentSmoothnessCriterion (K : Type u) [Field K] [IsAlgClosed K] :
    ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K := by
  intro X Y hX hY hXs hYs f hf
  let _ := globalAlgebra X
  let _ := globalAlgebra Y
  let eX := isoAffine X
  let eY := isoAffine Y
  let f' := eX.inv ≫ f ≫ eY.hom
  have hf' : TangentLifts f' := TangentLifts.of_iso hf eX eY
  have hsmooth : ∀ (Z : Over (NaiveOrthogonal.Base (A := K))) [IsAffine Z.left],
      Smooth Z.hom → (letI := globalAlgebra Z; Algebra.Smooth K Γ(Z.left, ⊤)) := by
    intro Z _ hZ
    let _ := globalAlgebra Z
    have h1 : Smooth (affine (A := K) Γ(Z.left, ⊤)).hom := by
      rw [← Over.w (isoAffine Z).inv]
      change Smooth (Z.left.isoSpec.inv ≫ Z.hom)
      infer_instance
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap K Γ(Z.left, ⊤)))) at h1
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at h1
    exact (RingHom.smooth_algebraMap).mp h1
  have : Algebra.Smooth K Γ(X.left, ⊤) := hsmooth X hXs
  have : Algebra.Smooth K Γ(Y.left, ⊤) := hsmooth Y hYs
  have hf'eq : f' = affineMap (coordinates Γ(Y.left, ⊤) f') :=
    (affineMap_coordinates _ f').symm
  have hs' : Smooth f'.left := by
    rw [hf'eq] at hf' ⊢
    exact smooth_affineMap_of_tangentLifts _ hf'
  have hfeq : f.left = X.left.isoSpec.hom ≫ f'.left ≫ Y.left.isoSpec.inv := by
    change f.left = eX.hom.left ≫ f'.left ≫ eY.inv.left
    simp [f', ← Over.comp_left]
  rw [hfeq]
  infer_instance

end LocalDensityMass.Foundations.Smoothness
