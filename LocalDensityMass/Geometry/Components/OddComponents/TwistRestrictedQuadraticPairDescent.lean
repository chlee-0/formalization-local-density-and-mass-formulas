import LocalDensityMass.Geometry.Components.OddComponents.TwistRestrictedQuadraticQuotientPair
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! Descend the left-action pair along the quadratic scalar cover. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
  MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

universe u v

private theorem scalarActionPair_isPullback {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {G X : C} (B : C) (action : G ⊗ X ⟶ X) :
    IsPullback (scalarActionPair B action) (𝟙 G ⊗ₘ snd B X)
      (snd B (X ⊗ X)) (CartesianMonoidalCategory.lift action (snd G X)) := by
  let f := CartesianMonoidalCategory.lift action (snd G X)
  let p := 𝟙 G ⊗ₘ snd B X
  have w : scalarActionPair B action ≫ snd B (X ⊗ X) = p ≫ f := by
    simp only [scalarActionPair, lift_snd, p, f, comp_lift, tensorHom_snd, Category.assoc]
  let l (s : PullbackCone (snd B (X ⊗ X)) f) : s.pt ⟶ G ⊗ (B ⊗ X) :=
    CartesianMonoidalCategory.lift (s.snd ≫ fst G X)
      (CartesianMonoidalCategory.lift (s.fst ≫ fst B (X ⊗ X)) (s.snd ≫ snd G X))
  have hp (s : PullbackCone (snd B (X ⊗ X)) f) : l s ≫ p = s.snd := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [l, p, Category.assoc, tensorHom_fst, Category.comp_id, lift_fst]
    · simp only [l, p, Category.assoc, tensorHom_snd, lift_snd, lift_snd_assoc]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ w)
    (PullbackCone.IsLimit.mk w l ?_ hp ?_)
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · simp only [l, Category.assoc, scalarActionPair, lift_fst, lift_snd_assoc, lift_fst_assoc]
    · rw [Category.assoc, w, ← Category.assoc, hp]
      exact s.condition.symm
  · intro s t ht hs
    have hg := congrArg (fun q => q ≫ fst G X) hs
    have hx := congrArg (fun q => q ≫ snd G X) hs
    have hb := congrArg (fun q => q ≫ fst B (X ⊗ X)) ht
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [p, l, Category.assoc, tensorHom_fst, Category.comp_id, lift_fst] using hg
    · apply CartesianMonoidalCategory.hom_ext
      · simpa only [l, Category.assoc, scalarActionPair, lift_fst, lift_snd_assoc] using hb
      · simpa only [p, l, Category.assoc, tensorHom_snd, lift_snd, lift_snd_assoc] using hx

private theorem isIso_actionPair_of_scalar {k B : Type u} [CommRing k] [CommRing B]
    [Algebra k B] [Module.FaithfullyFlat k B]
    {G X : Over (NaiveOrthogonal.Base (A := k))} (action : G ⊗ X ⟶ X)
    (h : IsIso (scalarActionPair (affine (A := k) B) action)) :
    IsIso (CartesianMonoidalCategory.lift action (snd G X)) := by
  let Y := X ⊗ X
  let S := affine (A := k) B
  let f := CartesianMonoidalCategory.lift action (snd G X)
  let q : S ⊗ Y ⟶ Y := snd S Y
  have hs : Flat S.hom ∧ Surjective S.hom :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k B))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  letI : Flat S.hom := hs.1
  letI : Surjective S.hom := hs.2
  letI : QuasiCompact S.hom := inferInstanceAs
    (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k B))))
  have hq : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) q.left := by
    change (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (pullback.snd S.hom Y.hom)
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  let forget := Over.forget (NaiveOrthogonal.Base (A := k))
  have square := (scalarActionPair_isPullback S action).map forget
  letI : IsIso (scalarActionPair S action) := h
  haveI hf : IsIso (forget.map f) :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := .isomorphisms Scheme) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      square hq (inferInstanceAs (IsIso (forget.map (scalarActionPair S action))))
  exact isIso_of_reflects_iso f forget

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance quadraticDescentIdentityRing : CommRing Q := inferInstance
local instance quadraticDescentIdentityAlgebra : Algebra κ Q := inferInstance

set_option maxHeartbeats 800000 in
private def twistRestrictedPairDescentBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : Module.FaithfullyFlat A (TwistRing τ) := twistRing_faithfullyFlat τ
  letI : Nontrivial Bκ := inferInstance
  letI : Module.FaithfullyFlat κ Bκ := inferInstance
  let d := @twistDescendedQuotientLeftCoaction A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let e := @twistRestrictedQuadraticQuotientPair A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let h := @twistRestrictedQuadraticQuotientPairHom A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR =>
    let coaction := d hm hR
    let action := (affineTensorIso Q _).inv ≫ affineMap coaction
    let B := affine (A := κ) Bκ
    let pair := e hm hR
    have hforward : pair.hom = scalarActionPair B action := h hm hR
    have hscalar : IsIso (scalarActionPair B action) := by
      rw [← hforward]
      infer_instance
    let f := CartesianMonoidalCategory.lift action (snd _ _)
    let hf : IsIso f := isIso_actionPair_of_scalar (B := Bκ) action hscalar
    letI : IsIso f := hf
    PProd.mk (asIso f) (show (asIso f).hom = f from rfl)

/-- The pair isomorphism obtained by descent from the quadratic chart. -/
def twistRestrictedPairIsoOfQuadraticChart :=
  let binding := @twistRestrictedPairDescentBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).1

/-- The descended forward map remains exactly the action and second projection. -/
def twistRestrictedPairIsoOfQuadraticChartHom :=
  let binding := @twistRestrictedPairDescentBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR => (binding hm hR).2

end LocalDensityMass.BasedLattice
