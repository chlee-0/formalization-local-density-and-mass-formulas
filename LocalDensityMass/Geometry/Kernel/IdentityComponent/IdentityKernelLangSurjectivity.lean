import LocalDensityMass.Geometry.Components.OddComponents.TwistedOrbitImagesCore
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelLangCotangent

/-! Old-closure Lang surjectivity and rational Pi surjectivity.
Whole geometric orbit image partition and same kernel connectedness supply
the surjectivity of the Lang map, with terminal hypotheses retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance langSurjectiveKernelBaseRing : CommRing (L.identityKernelRing D m) := inferInstance
local instance langSurjectiveKernelBaseAlgebra : Algebra κ (L.identityKernelRing D m) := inferInstance
local instance langSurjectiveOldKappa : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance langSurjectiveKernelBaseModule : Module κ (L.identityKernelRing D m) := Algebra.toModule
local instance langSurjectiveKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
variable (E : Type u) [Field E] [Algebra κ E]
local instance langSurjectiveKernelRight : Algebra E (L.identityKernelRing D m ⊗[κ] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance langSurjectiveKernelScalarGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := κ) (L.identityKernelRing D m) E

local instance langSurjectiveFrobeniusHom : IsMonHom
    (AffineEtaleReduction.affineMap
      (FiniteFieldScheme.scalarCoordinateFrobenius κ (L.identityKernelRing D m) E)) :=
  ScalarLang.frobenius_isMonHom κ (L.identityKernelRing D m) E

/-- Same geometric connectedness in the right tensor carrier. -/
theorem identityKernelOldClosure_connected :
    ConnectedSpace (PrimeSpectrum (L.identityKernelRing D m ⊗[κ] AlgebraicClosure κ)) := by
  have ha : langSurjectiveOldKappa (κ := κ) = AlgebraicClosure.instAlgebra κ :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [ha]
  letI : Algebra κ (AlgebraicClosure κ) := AlgebraicClosure.instAlgebra κ
  letI : ConnectedSpace (PrimeSpectrum (AlgebraicClosure κ ⊗[κ] L.identityKernelRing D m)) :=
    L.identityKernel_geometricallyConnected D m
  let h : PrimeSpectrum (AlgebraicClosure κ ⊗[κ] L.identityKernelRing D m) ≃ₜ
      PrimeSpectrum (L.identityKernelRing D m ⊗[κ] AlgebraicClosure κ) :=
    PrimeSpectrum.homeomorphOfRingEquiv
      (Algebra.TensorProduct.commRight κ (AlgebraicClosure κ) (L.identityKernelRing D m)).toRingEquiv
  exact h.surjective.connectedSpace h.continuous

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- The Lang map is surjective on points over the algebraic closure.  -/
theorem identityKernelScalarLang_oldClosure_surjective
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Function.Surjective (fun p : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      AffineEtaleReduction.affine (A := AlgebraicClosure κ)
        (L.identityKernelRing D m ⊗[κ] AlgebraicClosure κ) =>
          p ≫ L.identityKernelScalarLangMorphism D m (AlgebraicClosure κ)) := by
  letI : Algebra.Smooth κ (L.identityKernelRing D m) := L.identityKernel_smooth D m hm
  letI := L.identityKernelOldClosure_connected D m
  exact ScalarLang.lang_affinePoints_surjective κ (L.identityKernelRing D m) (AlgebraicClosure κ)

/-- Surjectivity of the Lang morphism on the kernel follows from its geometric orbit decomposition. -/
theorem identityKernelSchemeLang_surjective
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Function.Surjective (L.identityKernelSchemeLang D m) := by
  intro p
  let e := KernelPoint.fieldTests (k := κ) (AlgebraicClosure κ) (L.identityKernelRing D m)
  let t := e.symm p
  let i := ComponentAffine.sameFieldTestIso (k := AlgebraicClosure κ)
  obtain ⟨g, hg⟩ := L.identityKernelScalarLang_oldClosure_surjective D m hm (i.hom ≫ t)
  change g ≫ L.identityKernelScalarLangMorphism D m (AlgebraicClosure κ) = i.hom ≫ t at hg
  let q := i.inv ≫ g
  have hq : q ≫ L.identityKernelScalarLangMorphism D m (AlgebraicClosure κ) = t := by
    change (i.inv ≫ g) ≫ _ = t
    rw [Category.assoc, hg, Iso.inv_hom_id_assoc]
  refine ⟨e q, ?_⟩
  rw [← identityKernelScalarLang_oldClosure, hq]
  exact e.apply_symm_apply p

/-- Rational Pi point hom is actually surjective at every terminal stage, without hLang. -/
theorem rationalPiPointHom_surjective
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Function.Surjective (L.rationalPiPointHom D m) :=
  L.rationalPi_surjective_of_kernelSchemeLang D m (L.identityKernelSchemeLang_surjective D m hm)
end LocalDensityMass.BasedLattice
