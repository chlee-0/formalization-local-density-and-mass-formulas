import LocalDensityMass.Foundations.CotangentTheory.AdaptedSubspaceLine
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityTensorRepresentation

/-! U0 adapted alternating line inside the same finite tensor
representation. Its whole scheme line stabilizer is the unique U0
lift condition, with no reducedness or test-geometry premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance kernelIdentityLineCarrierFinite : Module.Finite κ (L.u0FiniteCoordinateCarrier D m hm) :=
  L.repCarrierFinite D m hm

/-- Complement and basis adapted to same ideal space W. -/
def u0IdealAdaptedCoordinates : AdaptedSubspace.Data (L.u0FiniteIdealSpace D m hm)
    (Module.finrank κ (L.u0FiniteCoordinateCarrier D m hm)) :=
  AdaptedSubspace.data (L.u0FiniteCoordinateBasis D m hm) (L.u0FiniteIdealSpace D m hm)

/-- ONE residue field vector in the existing degree-dim(W) carrier. -/
def u0AlternatingVector :
    L.u0TensorIndex D m hm (L.u0IdealTensorDegree D m hm) → κ :=
  AdaptedSubspace.scalarVector (L.u0IdealAdaptedCoordinates D m hm) κ
    (L.u0FiniteCoordinateBasis D m hm)

/-- All coordinates of the scalar-extended same vector. -/
def u0AlternatingLineCoordinates (T : Type u) [CommRing T] [Algebra κ T] :
    Fin (Fintype.card (L.u0TensorIndex D m hm (L.u0IdealTensorDegree D m hm))) → T :=
  AdaptedSubspace.scalarVector (L.u0IdealAdaptedCoordinates D m hm) T
    (L.u0FiniteCoordinateBasis D m hm) ∘
      (FiniteTensorMatrix.number _ (L.u0IdealTensorDegree D m hm)).symm

/-- Entire receiving scalar square of ONE residue field tensor vector. -/
theorem u0AlternatingLineCoordinates_scalar (T : Type u) [CommRing T] [Algebra κ T]
    (i : Fin (Fintype.card (L.u0TensorIndex D m hm (L.u0IdealTensorDegree D m hm)))) :
    algebraMap κ T (L.u0AlternatingLineCoordinates D m hm κ i) =
      L.u0AlternatingLineCoordinates D m hm T i :=
  AdaptedSubspace.scalarVector_base (L.u0IdealAdaptedCoordinates D m hm) T
    (L.u0FiniteCoordinateBasis D m hm) _

/-- The vector is nonzero, including W=0 and V=0. -/
theorem u0AlternatingVector_ne_zero : L.u0AlternatingVector D m hm ≠ 0 :=
  AdaptedSubspace.scalarVector_ne_zero (L.u0IdealAdaptedCoordinates D m hm)
    (L.u0FiniteCoordinateBasis D m hm)

/-- The transported alternating vector has a retained linear coordinate one
in every receiving algebra, not just a nonzero geometric coordinate. -/
theorem u0AlternatingLine_primitive (T : Type u) [CommRing T] [Algebra κ T] :
    (FiniteTensorMatrix.power _ (AdaptedSubspace.backwardBasis
      (L.u0IdealAdaptedCoordinates D m hm) T (L.u0FiniteCoordinateBasis D m hm))).mulVec
      (AdaptedSubspace.scalarVector (L.u0IdealAdaptedCoordinates D m hm) T
        (L.u0FiniteCoordinateBasis D m hm))
      (L.u0IdealAdaptedCoordinates D m hm).tuple = 1 :=
  AdaptedSubspace.scalarVector_primitive (L.u0IdealAdaptedCoordinates D m hm) T
    (L.u0FiniteCoordinateBasis D m hm)

/-- The whole line stabilizer under the represented tensor action on
every scheme test is exactly the unique U0 lift condition. -/
theorem u0AlternatingLine_stabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m) :
    (∃ c : NaiveOrthogonal.globalRing X,
      (L.u0TensorPointArrays D m hm (L.u0IdealTensorDegree D m hm) X p).matrix.mulVec
          (L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X)) =
        c • L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X)) ↔
    ∃! q : X ⟶ L.reducedKernelIdentityObject D m hm,
      q ≫ L.reducedKernelIdentityToIdentity D m hm = p := by
  rw [u0TensorSchemeRepresentation_allScheme]
  change (∃ c : NaiveOrthogonal.globalRing X,
    (FiniteTensorMatrix.numbered _ (L.u0FinitePointArrays D m hm X p).matrix).mulVec
        (L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X)) =
      c • L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X)) ↔ _
  rw [u0AlternatingLineCoordinates,FiniteTensorMatrix.numbered_line_iff,
    AdaptedSubspace.scalarVector_line_iff _ _ _ _ _ (L.u0FinitePointArrays D m hm X p).inverse_mul]
  rw [← L.u0FiniteSchemeRepresentation_stabilizer_allScheme D m hm X p]
  change (∀ z ∈ LinearMap.range (L.u0FiniteScalarInclusion D m hm (NaiveOrthogonal.globalRing X)),
    L.u0FiniteSchemePointOperator D m hm X p z ∈
      LinearMap.range (L.u0FiniteScalarInclusion D m hm (NaiveOrthogonal.globalRing X))) ↔ _
  constructor
  · intro h z
    exact h _ ⟨z,rfl⟩
  · intro h z hz
    obtain ⟨w,rfl⟩ := hz
    exact h w

/-- U0 preserves this same alternating line on every scheme
 test. No character-triviality or fixed-vector conclusion is asserted. -/
theorem u0AlternatingLine_subgroup_allScheme
    (X : Over (NaiveOrthogonal.Base (A := κ))) (q : X ⟶ L.reducedKernelIdentityObject D m hm) :
    ∃ c : NaiveOrthogonal.globalRing X,
      (L.u0TensorPointArrays D m hm (L.u0IdealTensorDegree D m hm) X
        (q ≫ L.reducedKernelIdentityToIdentity D m hm)).matrix.mulVec
          (L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X)) =
        c • L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X) := by
  letI := L.reducedKernelIdentityToIdentity_closed D m hm
  haveI : Mono (L.reducedKernelIdentityToIdentity D m hm) :=
    (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (L.reducedKernelIdentityToIdentity D m hm).left))
  apply (L.u0AlternatingLine_stabilizer_allScheme D m hm X _).mpr
  exact ⟨q,rfl,fun y hy => (cancel_mono _).mp hy⟩
end LocalDensityMass.BasedLattice
