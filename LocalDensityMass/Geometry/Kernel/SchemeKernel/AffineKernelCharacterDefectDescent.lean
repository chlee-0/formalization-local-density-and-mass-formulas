import LocalDensityMass.Foundations.FlatDescent.AffineRegularFunctionDescent
import LocalDensityMass.Geometry.Kernel.SchemeKernel.KernelCharacterMultiplicationDefect
import LocalDensityMass.Geometry.Kernel.Quotients.AffineKernelCharacterQuotient

/-! The multiplication defect descends along the top cover's
whole tensor square. No descended cocycle,group law or pushout certificate
is received. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineKernelCharacterDefectDescent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance descentGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

/-- The product of affines stays affine,including zero rings. -/
theorem product_affine (E F : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] [IsAffine F.left] : IsAffine (E ⊗ F).left := by
  change IsAffine (pullback E.hom F.hom)
  letI : IsAffine (NaiveOrthogonal.Base (A := k)) := inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
  letI : IsAffineHom F.hom := isAffineHom_of_isAffine _
  letI : IsAffineHom (pullback.fst E.hom F.hom) := inferInstance
  exact isAffine_of_isAffineHom (pullback.fst E.hom F.hom)

variable {N E H : Over (NaiveOrthogonal.Base (A := k))}
  [GrpObj N] [GrpObj E] [GrpObj H] [IsCommMonObj E]
  [IsAffine E.left] [IsAffine H.left]
  (f : E ⟶ H) [IsMonHom f] (t : E ⟶ AdditiveGroupScheme.object k)
  (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) f η[H])
  (φ : N ⟶ AdditiveGroupScheme.object k) [IsMonHom φ]
  (ha : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) (a : X ⟶ N),
    (p*(a ≫ n)) ≫ t = (p ≫ t)*(a ≫ φ))
include hk ha in
/-- Regular function on same H x H, with the entire pullback equation. -/
theorem exists_defect (hf : Flat f.left) (hs : Surjective f.left) :
    ∃ c : H ⊗ H ⟶ AdditiveGroupScheme.object k,
      (f ⊗ₘ f) ≫ c = KernelCharacterMultiplicationDefect.map t := by
  letI : MorphismProperty.RespectsIso (@Flat) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition
      (fun _ _ g (_ : IsIso g) => inferInstance)
  letI : IsAffine (E ⊗ E).left := product_affine E E
  letI : IsAffine (H ⊗ H).left := product_affine H H
  have hff : (NaiveOrthogonal.globalPullback (f ⊗ₘ f)).toRingHom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp
      ⟨FiniteSchemeProductInclusion.tensor_property (@Flat) f f hf hf,
        FiniteSchemeProductInclusion.tensor_property (@Surjective) f f hs hs⟩
  apply AffineRegularFunctionDescent.scheme_exists_factor (f ⊗ₘ f)
    (KernelCharacterMultiplicationDefect.map t) hff
  intro X p q h
  have hp : (p ≫ fst _ _) ≫ f = (q ≫ fst _ _) ≫ f := by
    simpa only [Category.assoc,tensorHom_fst] using congrArg (fun z => z ≫ fst H H) h
  have hq : (p ≫ snd _ _) ≫ f = (q ≫ snd _ _) ≫ f := by
    simpa only [Category.assoc,tensorHom_snd] using congrArg (fun z => z ≫ snd H H) h
  have hpoint (r : X ⟶ E ⊗ E) : r ≫ KernelCharacterMultiplicationDefect.map t =
      KernelCharacterMultiplicationDefect.point t (r ≫ fst _ _) (r ≫ snd _ _) := by
    simp only [KernelCharacterMultiplicationDefect.map,KernelCharacterMultiplicationDefect.point,
      MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc]
  rw [hpoint,hpoint]
  exact KernelCharacterMultiplicationDefect.point_equal_fibres t n φ ha f hk _ _ _ _ hp hq

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  [GrpObj (AffineEtaleReduction.affine (A := k) R)]
  [GrpObj (AffineEtaleReduction.affine (A := k) S)]
  [IsCommMonObj (AffineEtaleReduction.affine (A := k) S)]
  [IsMonHom (AffineGaExtensionDescent.projection (k := k) R S)]
  {M : Over (NaiveOrthogonal.Base (A := k))} [GrpObj M]
  (j : M ⟶ AffineEtaleReduction.affine (A := k) S) [IsMonHom j]
  (hj : IsPullback j (toUnit _) (AffineGaExtensionDescent.projection (k := k) R S)
    η[AffineEtaleReduction.affine (A := k) R])
  (ψ : M ⟶ AdditiveGroupScheme.object k) [IsMonHom ψ]
include hj in
/-- Source FF constructs both the normalized coordinate and its descended defect. -/
theorem exists_coordinate_defect [Module.FaithfullyFlat R S] :
    ∃ t : AffineEtaleReduction.affine (A := k) S ⟶ AdditiveGroupScheme.object k,
      η[AffineEtaleReduction.affine (A := k) S] ≫ t = η[AdditiveGroupScheme.object k] ∧ j ≫ t = ψ ∧
      ∃ c : AffineEtaleReduction.affine (A := k) R ⊗ AffineEtaleReduction.affine (A := k) R ⟶
          AdditiveGroupScheme.object k,
        (AffineGaExtensionDescent.projection (k := k) R S ⊗ₘ
          AffineGaExtensionDescent.projection (k := k) R S) ≫ c =
          KernelCharacterMultiplicationDefect.map t := by
  obtain ⟨t,ht,hn,ha⟩ := AffineKernelCharacterCoordinate.exists_regularMap R S j hj ψ
  obtain ⟨hf,hs⟩ := AffineKernelCharacterQuotient.projection_flat_surjective (k := k) R S
  letI : IsAffine (AffineEtaleReduction.affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI : IsAffine (AffineEtaleReduction.affine (A := k) S).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of S)))
  obtain ⟨c,hc⟩ := exists_defect (AffineGaExtensionDescent.projection (k := k) R S) t j hj ψ ha hf hs
  exact ⟨t,ht,hn,c,hc⟩
end LocalDensityMass.AffineKernelCharacterDefectDescent
