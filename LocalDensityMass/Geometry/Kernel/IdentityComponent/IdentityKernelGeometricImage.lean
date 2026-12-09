import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricImagePointsCore
import LocalDensityMass.Geometry.Components.OddComponents.TwistedOrbitPointPartitionCore
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelOpenOrbits

/-! Kernel point orbit partition and complete geometric image lifts.
Finite type is derived from the retained terminal smoothness. geometric transitivity and Lang surjectivity remain separate. -/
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
local instance imagePointKernelBaseRing : CommRing (L.identityKernelRing D m) := inferInstance
local instance imagePointKernelBaseAlgebra : Algebra κ (L.identityKernelRing D m) := inferInstance
local instance imagePointOldKappa : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance imagePointKernelBaseModule : Module κ (L.identityKernelRing D m) := Algebra.toModule
local instance imagePointKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
variable (E : Type u) [Field E] [Algebra κ E]
local instance imagePointKernelRight : Algebra E (L.identityKernelRing D m ⊗[κ] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance imagePointKernelScalarGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := κ) (L.identityKernelRing D m) E

local instance imagePointFrobeniusHom : IsMonHom
    (AffineEtaleReduction.affineMap
      (FiniteFieldScheme.scalarCoordinateFrobenius κ (L.identityKernelRing D m) E)) :=
  ScalarLang.frobenius_isMonHom κ (L.identityKernelRing D m) E

/-- Point orbit partition, not a group/congruence or finite actor quotient. -/
def identityKernelTwistedOrbitSetoid :=
  AffineTwistedOrbit.setoid (L.identityKernelRing D m ⊗[κ] E)
    (FiniteFieldScheme.scalarCoordinateFrobenius κ (L.identityKernelRing D m) E)

/-- Point orbit label. -/
def identityKernelTwistedOrbitClass
    (p : AffineEtaleReduction.affine (A := E) E ⟶
      AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :=
  AffineTwistedOrbit.pointClass (L.identityKernelRing D m ⊗[κ] E)
    (FiniteFieldScheme.scalarCoordinateFrobenius κ (L.identityKernelRing D m) E) p

/-- Every point-class equation is whole scheme-orbit postcomposition. -/
theorem identityKernelTwistedOrbitClass_eq
    (x y : AffineEtaleReduction.affine (A := E) E ⟶
      AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E)) :
    L.identityKernelTwistedOrbitClass D m E x = L.identityKernelTwistedOrbitClass D m E y ↔
      ∃ g : AffineEtaleReduction.affine (A := E) E ⟶
        AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E),
          g ≫ L.identityKernelScalarOrbit D m E x = y :=
  AffineTwistedOrbit.class_eq_iff _ _ x y

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [IsAlgClosed E]

/-- Whole geometric orbit image membership is exactly the orbit class of the whole point. -/
theorem identityKernelScalarOrbit_image_iff_class
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (x : AffineEtaleReduction.affine (A := E) E ⟶
      AffineEtaleReduction.affine (A := E) (L.identityKernelRing D m ⊗[κ] E))
    (ε : L.identityKernelRing D m ⊗[κ] E →ₐ[E] E) :
    GeometricImagePoint.prime ε ∈ Set.range (L.identityKernelScalarOrbit D m E x).left ↔
      L.identityKernelTwistedOrbitClass D m E x =
        L.identityKernelTwistedOrbitClass D m E (AffineEtaleReduction.affineMap ε) := by
  letI : Algebra.Smooth E (L.identityKernelRing D m ⊗[κ] E) := L.identityKernelScalar_smooth D m E hm
  exact AffineTwistedOrbit.image_iff_class _ _ x ε

/-- Entire point lift for every geometric point in the whole Lang scheme image. -/
theorem identityKernelScalarLang_image_iff_lift
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (ε : L.identityKernelRing D m ⊗[κ] E →ₐ[E] E) :
    GeometricImagePoint.prime ε ∈ Set.range (L.identityKernelScalarLangMorphism D m E).left ↔
      ∃ ψ : L.identityKernelRing D m ⊗[κ] E →ₐ[E] E,
        ψ.comp (AffineEtaleReduction.coordinates _ (L.identityKernelScalarLangMorphism D m E)) = ε := by
  letI : Algebra.Smooth E (L.identityKernelRing D m ⊗[κ] E) := L.identityKernelScalar_smooth D m E hm
  exact ScalarLang.lang_image_iff_lift κ (L.identityKernelRing D m) E ε
end LocalDensityMass.BasedLattice
