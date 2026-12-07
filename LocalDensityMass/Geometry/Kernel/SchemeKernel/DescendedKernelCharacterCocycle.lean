import LocalDensityMass.Geometry.Components.ReflectionAndDickson.AffineFaithfulFlatReflection
import LocalDensityMass.Foundations.Unipotence.SchemeAdditiveCocycle

/-! Reflect the descended multiplication defect through FF
pair/triple covers. Every receiving scheme is retained. No downstairs
cocycle,commutativity or point-lifting certificate is supplied. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.DescendedKernelCharacterCocycle
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance reflectedGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance reflectedGaAffine : IsAffine (AdditiveGroupScheme.object k).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (AdditiveGroupScheme.Ring k))))
variable {E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  [IsCommMonObj E] [IsAffine E.left] [IsAffine H.left]
  (f : E ⟶ H) [IsMonHom f] (t : E ⟶ AdditiveGroupScheme.object k)
  (c : H ⊗ H ⟶ AdditiveGroupScheme.object k)
  (hc : (f ⊗ₘ f) ≫ c = KernelCharacterMultiplicationDefect.map t)

include hc in
/-- Both universal projections compare the same entire regular defect. -/
theorem pullback_value {X : Over (NaiveOrthogonal.Base (A := k))} (p q : X ⟶ E) :
    SchemeAdditiveCocycle.value c (p ≫ f) (q ≫ f) = KernelCharacterMultiplicationDefect.point t p q := by
  have he : lift (p ≫ f) (q ≫ f) = lift p q ≫ (f ⊗ₘ f) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst,Category.assoc,tensorHom_fst,← Category.assoc,lift_fst]
    · rw [lift_snd,Category.assoc,tensorHom_snd,← Category.assoc,lift_snd]
  rw [SchemeAdditiveCocycle.value,he,Category.assoc,hc,KernelCharacterMultiplicationDefect.map_points]

variable (hf : Flat f.left) (hs : Surjective f.left)
include hc hf hs in
/-- Whole symmetry reflected through FF, then tested on every scheme. -/
theorem symmetric (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ H) :
    SchemeAdditiveCocycle.value c p q = SchemeAdditiveCocycle.value c q p := by
  have he : SchemeAdditiveCocycle.value c (fst H H) (snd H H) =
      SchemeAdditiveCocycle.value c (snd H H) (fst H H) := by
    apply AffineFaithfulFlatReflection.hom_ext (f ⊗ₘ f) (AffineFaithfulFlatReflection.pair_coordinates f hf hs)
    rw [SchemeAdditiveCocycle.value_comp,SchemeAdditiveCocycle.value_comp,tensorHom_fst,tensorHom_snd,
      pullback_value f t c hc,pullback_value f t c hc]
    exact KernelCharacterMultiplicationDefect.point_symm t _ _
  have h := congrArg (fun z => lift p q ≫ z) he
  simpa only [SchemeAdditiveCocycle.value_comp,lift_fst,lift_snd] using h

variable (ht : η[E] ≫ t = η[AdditiveGroupScheme.object k])
include hc hf hs ht in
/-- Unit normalization reflects through same top FF, not rational points. -/
theorem one_left (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H) :
    SchemeAdditiveCocycle.value c 1 p = 1 := by
  have h1 : SchemeAdditiveCocycle.value c (1 : E ⟶ H) f = 1 := by
    have h := pullback_value f t c hc (1 : E ⟶ E) (𝟙 E)
    simpa only [MonObj.one_comp,Category.id_comp,KernelCharacterMultiplicationDefect.point_one_left t ht] using h
  have he : SchemeAdditiveCocycle.value c (1 : H ⟶ H) (𝟙 H) = 1 := by
    apply AffineFaithfulFlatReflection.hom_ext f (AffineFaithfulFlatReflection.cover_coordinates f hf hs)
    simpa only [SchemeAdditiveCocycle.value_comp,MonObj.comp_one,Category.comp_id] using h1
  have h := congrArg (fun z => p ≫ z) he
  simpa only [SchemeAdditiveCocycle.value_comp,MonObj.comp_one,Category.comp_id] using h

include hc hf hs ht in
theorem one_right (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H) :
    SchemeAdditiveCocycle.value c p 1 = 1 := by
  rw [symmetric f t c hc hf hs X p 1,one_left f t c hc hf hs ht X p]

include hc hf hs in
/-- FOUR entire faces reflected through the triple FF cover. -/
theorem cocycle (X : Over (NaiveOrthogonal.Base (A := k))) (p q r : X ⟶ H) :
    SchemeAdditiveCocycle.value c p q * SchemeAdditiveCocycle.value c (p*q) r =
      SchemeAdditiveCocycle.value c q r * SchemeAdditiveCocycle.value c p (q*r) := by
  let h1 := fst H (H ⊗ H)
  let h2 := snd H (H ⊗ H) ≫ fst H H
  let h3 := snd H (H ⊗ H) ≫ snd H H
  let e1 := fst E (E ⊗ E)
  let e2 := snd E (E ⊗ E) ≫ fst E E
  let e3 := snd E (E ⊗ E) ≫ snd E E
  have he : SchemeAdditiveCocycle.value c h1 h2 * SchemeAdditiveCocycle.value c (h1*h2) h3 =
      SchemeAdditiveCocycle.value c h2 h3 * SchemeAdditiveCocycle.value c h1 (h2*h3) := by
    apply AffineFaithfulFlatReflection.hom_ext (f ⊗ₘ (f ⊗ₘ f))
      (AffineFaithfulFlatReflection.cube_coordinates f hf hs)
    have hc1 : (f ⊗ₘ (f ⊗ₘ f)) ≫ h1 = e1 ≫ f := tensorHom_fst _ _
    have hc2 : (f ⊗ₘ (f ⊗ₘ f)) ≫ h2 = e2 ≫ f := by
      have h := congrArg (fun z => z ≫ fst H H) (tensorHom_snd f (f ⊗ₘ f))
      simpa only [Category.assoc,tensorHom_fst,h2,e2] using h
    have hc3 : (f ⊗ₘ (f ⊗ₘ f)) ≫ h3 = e3 ≫ f := by
      dsimp [h3,e3]
      rw [← Category.assoc (f ⊗ₘ (f ⊗ₘ f)) (snd H (H ⊗ H)) (snd H H),
        tensorHom_snd,Category.assoc,tensorHom_snd] <;> simp only [Category.assoc]
    have hm12 : (e1 ≫ f)*(e2 ≫ f) = (e1*e2) ≫ f := by rw [MonObj.mul_comp]
    have hm23 : (e2 ≫ f)*(e3 ≫ f) = (e2*e3) ≫ f := by rw [MonObj.mul_comp]
    simp only [MonObj.comp_mul,SchemeAdditiveCocycle.value_comp,hc1,hc2,hc3,hm12,hm23,
      pullback_value f t c hc]
    exact KernelCharacterMultiplicationDefect.point_cocycle t e1 e2 e3
  have h := congrArg (fun z => lift p (lift q r) ≫ z) he
  simpa only [MonObj.comp_mul,SchemeAdditiveCocycle.value_comp,h1,h2,h3,← Category.assoc,
    lift_fst,lift_snd] using h

include hc hf hs ht in
/-- The normalized symmetric condition is proved, not an endpoint input. -/
theorem normalized : SchemeAdditiveCocycle.Normalized c :=
  ⟨one_left f t c hc hf hs ht,one_right f t c hc hf hs ht,
    symmetric f t c hc hf hs,cocycle f t c hc hf hs⟩

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  [GrpObj (AffineEtaleReduction.affine (A := k) R)]
  [GrpObj (AffineEtaleReduction.affine (A := k) S)]
  [IsCommMonObj (AffineEtaleReduction.affine (A := k) S)]
  [IsMonHom (AffineGaExtensionDescent.projection (k := k) R S)]
  {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
  (n : N ⟶ AffineEtaleReduction.affine (A := k) S) [IsMonHom n]
  (hk : IsPullback n (toUnit _) (AffineGaExtensionDescent.projection (k := k) R S)
    η[AffineEtaleReduction.affine (A := k) R])
  (φ : N ⟶ AdditiveGroupScheme.object k) [IsMonHom φ]
include hk in
/-- Source FF constructs t/c and discharges all downstairs equations. -/
theorem exists_normalized [Module.FaithfullyFlat R S] :
    IsCommMonObj (AffineEtaleReduction.affine (A := k) R) ∧
      ∃ t : AffineEtaleReduction.affine (A := k) S ⟶ AdditiveGroupScheme.object k,
        η[AffineEtaleReduction.affine (A := k) S] ≫ t = η[AdditiveGroupScheme.object k] ∧ n ≫ t = φ ∧
        ∃ c : AffineEtaleReduction.affine (A := k) R ⊗ AffineEtaleReduction.affine (A := k) R ⟶
            AdditiveGroupScheme.object k,
          (AffineGaExtensionDescent.projection (k := k) R S ⊗ₘ
            AffineGaExtensionDescent.projection (k := k) R S) ≫ c =
              KernelCharacterMultiplicationDefect.map t ∧ SchemeAdditiveCocycle.Normalized c := by
  obtain ⟨t,ht,hn,c,hc⟩ := AffineKernelCharacterDefectDescent.exists_coordinate_defect R S n hk φ
  obtain ⟨hf,hs⟩ := AffineKernelCharacterQuotient.projection_flat_surjective (k := k) R S
  letI : IsAffine (AffineEtaleReduction.affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI : IsAffine (AffineEtaleReduction.affine (A := k) S).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of S)))
  exact ⟨AffineFaithfulFlatReflection.target_commutative _ hf hs,t,ht,hn,c,hc,normalized _ t c hc hf hs ht⟩
end LocalDensityMass.DescendedKernelCharacterCocycle
