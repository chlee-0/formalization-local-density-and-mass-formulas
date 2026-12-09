import LocalDensityMass.Foundations.FiniteGroups.FiniteFieldPointSupportCore
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualReducedKernelGroup

/-! Same U finite receiving-field points/algebraic-field support
and finite order. Odd-prime exclusion/unipotence remain separate obligations. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CartesianMonoidalCategory
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance finitePointSourceSourceGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance finitePointSourceTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance finitePointSourceReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance finitePointSourceReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance finitePointSourceReducedFiniteType :
    LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- U points over every finite receiving field form a finite group. -/
theorem residualReducedKernelFieldPoints_finite (K : Type u) [Field K] [Algebra κ K] [Finite K] :
    Finite (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) :=
  AffineFiniteFieldPoints.finite (L.residualReducedKernelObject D m hm) K

/-- Finite coefficient field supports every algebraic-field U point, with
all Gamma coordinates and exact scalar precomposition preserved. -/
theorem residualReducedKernelFieldPoint_factor (K : Type u) [Field K] [Algebra κ K]
    [Algebra.IsAlgebraic κ K]
    (p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) :
    ∃ E : Type u, ∃ hE : Field E, ∃ hF : Finite E, ∃ hA : Algebra κ E,
      letI := hE
      letI := hF
      letI := hA
      ∃ j : E →ₐ[κ] K, Function.Injective j ∧
        ∃ q : AffineEtaleReduction.affine (A := κ) E ⟶ L.residualReducedKernelObject D m hm,
          AffineEtaleReduction.affineMap j ≫ q = p ∧
          ∀ r : NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm),
            j (AffineEtaleReduction.coordinates _ (q ≫
              (ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom) r) =
                AffineEtaleReduction.coordinates _ (p ≫
                  (ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom) r :=
  AffineFiniteFieldPoints.factor (L.residualReducedKernelObject D m hm) p

/-- Every same geometric U point has finite order. Exclusion of odd prime order
and hence 2-power order/unipotence remain distinct unproved obligations. -/
theorem residualReducedKernelFieldPoint_isOfFinOrder (K : Type u) [Field K] [Algebra κ K]
    [Algebra.IsAlgebraic κ K]
    (p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) :
    IsOfFinOrder p := AffineFiniteFieldPoints.isOfFinOrder (L.residualReducedKernelObject D m hm) p
/-- True whole reduced-kernel inclusion point hom on every test. -/
def residualReducedKernelSourcePointHom (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.residualReducedKernelObject D m hm) →* (X ⟶ L.componentResidueObject D m) := by
  letI := L.residualReducedKernelSourceInclusion_isMonHom D m hm
  exact { toFun p := p ≫ L.residualReducedKernelSourceInclusion D m hm
          map_one' := MonObj.one_comp _
          map_mul' p q := MonObj.mul_comp p q _ }

end LocalDensityMass.BasedLattice
