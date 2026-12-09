import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelSchemeLang
import LocalDensityMass.Geometry.Kernel.IdentityComponent.LangCotangentCore

/-! Lang and twisted orbit cotangent invertibility for the Pi identity kernel over every further field. All maps use the scalar
pullback group; old-closure Lang values agree with the retained map.
Open orbits and geometric Lang surjectivity remain separate obligations. -/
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
local instance cotangentKernelBaseRing : CommRing (L.identityKernelRing D m) := inferInstance
local instance cotangentKernelBaseAlgebra : Algebra κ (L.identityKernelRing D m) := inferInstance
local instance cotangentOldKappa : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance cotangentKernelBaseModule : Module κ (L.identityKernelRing D m) := Algebra.toModule
local instance cotangentKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
variable (E : Type u) [Field E] [Algebra κ E]
local instance cotangentKernelRight : Algebra E (L.identityKernelRing D m ⊗[κ] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance cotangentKernelScalarGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := κ) (L.identityKernelRing D m) E

/-- Same scalar kernel group, not a supplied geometric model. -/
def identityKernelScalarOrbit
    (x : AffineEtaleReduction.affine (A := E) E ⟶
      AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :=
  ScalarLang.orbit κ (L.identityKernelRing D m) E x

/-- Every orbit has the full inverse/translation cotangent map at every point. -/
theorem identityKernelScalarOrbit_pointDifferential
    (ε : L.identityKernelRing D m ⊗[κ] E →ₐ[E] E)
    (x : AffineEtaleReduction.affine (A := E) E ⟶
      AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :
    AffineEtaleReduction.IdentityDifferential.map (L.identityKernelRing D m ⊗[κ] E)
      (ε.comp (AffineEtaleReduction.coordinates _ (L.identityKernelScalarOrbit D m E x))) ε
      (AffineEtaleReduction.coordinates _ (L.identityKernelScalarOrbit D m E x)) rfl =
        (AffineEtaleReduction.IdentityDifferential.augmentedEquiv _
          (ε.comp (AffineEtaleReduction.coordinates _ (L.identityKernelScalarOrbit D m E x))) ε
          (LangCotangent.inverseTranslationEquiv _
            (x * AffineEtaleReduction.affineMap
              (ε.comp (FiniteFieldScheme.scalarCoordinateFrobenius κ (L.identityKernelRing D m) E))))
          (LangCotangent.orbit_evaluation _ _ ε x)).toLinearMap := by
  apply LangCotangent.orbit_pointDifferential
  intro z
  letI := ε.toAlgebra
  change (1 : E) ⊗ₜ[L.identityKernelRing D m ⊗[κ] E]
    KaehlerDifferential.D E (L.identityKernelRing D m ⊗[κ] E)
      (FiniteFieldScheme.scalarCoordinateFrobenius κ (L.identityKernelRing D m) E z) = 0
  rw [FiniteFieldScheme.scalarFrobenius_kaehler, TensorProduct.tmul_zero]

/-- Entire orbit cotangent bijectivity, without a Lang or differential certificate. -/
theorem identityKernelScalarOrbit_pointDifferential_bijective
    (ε : L.identityKernelRing D m ⊗[κ] E →ₐ[E] E)
    (x : AffineEtaleReduction.affine (A := E) E ⟶
      AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :
    Function.Bijective (AffineEtaleReduction.IdentityDifferential.map
      (L.identityKernelRing D m ⊗[κ] E)
      (ε.comp (AffineEtaleReduction.coordinates _ (L.identityKernelScalarOrbit D m E x))) ε
      (AffineEtaleReduction.coordinates _ (L.identityKernelScalarOrbit D m E x)) rfl) :=
  ScalarLang.orbit_pointDifferential_bijective κ (L.identityKernelRing D m) E ε x

/-- Lang scheme map of same scalar pullback of the kernel. -/
def identityKernelScalarLangMorphism := ScalarLang.lang κ (L.identityKernelRing D m) E

/-- Whole geometric Lang cotangent invertibility at every scalar point. -/
theorem identityKernelScalarLang_pointDifferential_bijective
    (ε : L.identityKernelRing D m ⊗[κ] E →ₐ[E] E) :
    Function.Bijective (AffineEtaleReduction.IdentityDifferential.map
      (L.identityKernelRing D m ⊗[κ] E)
      (ε.comp (AffineEtaleReduction.coordinates _ (L.identityKernelScalarLangMorphism D m E))) ε
      (AffineEtaleReduction.coordinates _ (L.identityKernelScalarLangMorphism D m E)) rfl) :=
  ScalarLang.lang_pointDifferential_bijective κ (L.identityKernelRing D m) E ε

/-- Full base-field test Lang equality, not a point-label substitution. -/
theorem identityKernelScalarLang_fieldTests
    (p : ComponentPointGroup.Points
      (AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E))) :
    KernelPoint.fieldTests E (L.identityKernelRing D m)
      (p ≫ L.identityKernelScalarLangMorphism D m E) =
        KernelPoint.fieldTests E (L.identityKernelRing D m) p ≫
          L.identityKernelLangMorphism D m :=
  ScalarLang.lang_fieldTests κ (L.identityKernelRing D m) E p

/-- On the old closure this is precisely the retained kernel Lang map. -/
theorem identityKernelScalarLang_oldClosure
    (p : ComponentPointGroup.Points
      (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
        (L.identityKernelRing D m ⊗[κ] AlgebraicClosure κ))) :
    @KernelPoint.fieldTests κ _ (AlgebraicClosure κ) _ _ (L.identityKernelRing D m)
      (cotangentKernelBaseRing L D m) (cotangentKernelBaseAlgebra L D m)
      (cotangentKernelGroup L D m)
      (p ≫ L.identityKernelScalarLangMorphism D m (AlgebraicClosure κ)) =
        L.identityKernelSchemeLang D m
          (@KernelPoint.fieldTests κ _ (AlgebraicClosure κ) _ _ (L.identityKernelRing D m)
            (cotangentKernelBaseRing L D m) (cotangentKernelBaseAlgebra L D m)
            (cotangentKernelGroup L D m) p) := by
  exact (L.identityKernelScalarLang_fieldTests D m (AlgebraicClosure κ) p).trans
    (L.identityKernelLangMorphism_points D m
      (@KernelPoint.fieldTests κ _ (AlgebraicClosure κ) _ _ (L.identityKernelRing D m)
        (cotangentKernelBaseRing L D m) (cotangentKernelBaseAlgebra L D m)
        (cotangentKernelGroup L D m) p))

end LocalDensityMass.BasedLattice
