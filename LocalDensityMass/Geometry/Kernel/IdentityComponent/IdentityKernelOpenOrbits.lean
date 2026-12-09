import LocalDensityMass.Foundations.Smoothness.OrbitEtaleCore
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelLangCotangent

/-! Terminal kernel orbits and Lang are smooth/open scheme maps.
Whole infinitesimal corrections construct their etale coordinate algebras;
Geometric Lang surjectivity and orbit transitivity remain separate. -/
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
local instance openOrbitKernelBaseRing : CommRing (L.identityKernelRing D m) := inferInstance
local instance openOrbitKernelBaseAlgebra : Algebra κ (L.identityKernelRing D m) := inferInstance
local instance openOrbitOldKappa : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance openOrbitKernelBaseModule : Module κ (L.identityKernelRing D m) := Algebra.toModule
local instance openOrbitKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
variable (E : Type u) [Field E] [Algebra κ E]
local instance openOrbitKernelRight : Algebra E (L.identityKernelRing D m ⊗[κ] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance openOrbitKernelScalarGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := κ) (L.identityKernelRing D m) E

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Same terminal kernel smoothness derives right scalar tensor smoothness. -/
theorem identityKernelScalar_smooth
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Algebra.Smooth E (L.identityKernelRing D m ⊗[κ] E) := by
  letI : Algebra.Smooth κ (L.identityKernelRing D m) := L.identityKernel_smooth D m hm
  exact ScalarLang.scalarSmooth κ (L.identityKernelRing D m) E

/-- Entire terminal orbit coordinate map is etale, from square-zero correction. -/
theorem identityKernelScalarOrbit_etale
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (x : AffineEtaleReduction.affine (A := E) E ⟶
      AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :
    letI : Algebra (L.identityKernelRing D m ⊗[κ] E) (L.identityKernelRing D m ⊗[κ] E) :=
      (AffineEtaleReduction.coordinates _ (L.identityKernelScalarOrbit D m E x)).toRingHom.toAlgebra
    Algebra.Etale (L.identityKernelRing D m ⊗[κ] E) (L.identityKernelRing D m ⊗[κ] E) := by
  letI : Algebra.Smooth κ (L.identityKernelRing D m) := L.identityKernel_smooth D m hm
  exact ScalarLang.orbit_etale κ (L.identityKernelRing D m) E x

/-- The terminal twisted orbit scheme map is actually Smooth. -/
theorem identityKernelScalarOrbit_smooth
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (x : AffineEtaleReduction.affine (A := E) E ⟶
      AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :
    Smooth (L.identityKernelScalarOrbit D m E x).left := by
  letI : Algebra.Smooth κ (L.identityKernelRing D m) := L.identityKernel_smooth D m hm
  exact ScalarLang.orbit_smooth κ (L.identityKernelRing D m) E x

/-- Every terminal orbit is open on its entire scalar scheme. -/
theorem identityKernelScalarOrbit_isOpenMap
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (x : AffineEtaleReduction.affine (A := E) E ⟶
      AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :
    IsOpenMap (L.identityKernelScalarOrbit D m E x).left := by
  letI : Algebra.Smooth κ (L.identityKernelRing D m) := L.identityKernel_smooth D m hm
  exact ScalarLang.orbit_isOpenMap κ (L.identityKernelRing D m) E x

/-- Whole scheme orbit image is open, including non-closed primes. -/
theorem identityKernelScalarOrbit_range_isOpen
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (x : AffineEtaleReduction.affine (A := E) E ⟶
      AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :
    IsOpen (Set.range (L.identityKernelScalarOrbit D m E x).left) :=
  (L.identityKernelScalarOrbit_isOpenMap D m E hm x).isOpen_range

/-- Same terminal scalar Lang scheme map is smooth. -/
theorem identityKernelScalarLang_smooth
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Smooth (L.identityKernelScalarLangMorphism D m E).left := by
  letI : Algebra.Smooth κ (L.identityKernelRing D m) := L.identityKernel_smooth D m hm
  exact ScalarLang.lang_smooth κ (L.identityKernelRing D m) E

/-- Same whole Lang scheme morphism is open. No Lang surjectivity hypothesis. -/
theorem identityKernelScalarLang_isOpenMap
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    IsOpenMap (L.identityKernelScalarLangMorphism D m E).left := by
  letI : Algebra.Smooth κ (L.identityKernelRing D m) := L.identityKernel_smooth D m hm
  exact ScalarLang.lang_isOpenMap κ (L.identityKernelRing D m) E

/-- Open whole Lang image is retained; openness alone is not geometric transitivity. -/
theorem identityKernelScalarLang_range_isOpen
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    IsOpen (Set.range (L.identityKernelScalarLangMorphism D m E).left) :=
  (L.identityKernelScalarLang_isOpenMap D m E hm).isOpen_range
end LocalDensityMass.BasedLattice
