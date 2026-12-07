import LocalDensityMass.Geometry.Kernel.Quotients.TauCetiInvariantKernelComparison
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinatePointEquiv
import LocalDensityMass.Geometry.Smoothening.AffineReducedFieldSmooth
import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced
import TauCeti.RingTheory.TensorProduct.Reduced
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Exactness

/-! Direct frozen Exactness on the same whole subgroup ideal.
Only the ambient smooth group supplies reducedness and finite type. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.TauCetiExactness
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
variable {N G : Over (NaiveOrthogonal.Base (A := k))}
  [GrpObj N] [GrpObj G] [IsAffine N.left] [IsAffine G.left] [Smooth G.hom]
variable (j : N ⟶ G) [IsMonHom j] [IsClosedImmersion j.left]
variable (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)),
  (GroupSchemeKernel.pointHom j X).range.Normal)

/-- The same literal ideal is the whole augmentation-extension kernel. -/
def Exact : Prop :=
  TauCetiInvariantKernelComparison.Comparison j hN ∧
  let originalIdeal := RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  ∃ I : TauCeti.HopfIdeal k (NaiveOrthogonal.globalRing G),
    I.toIdeal = originalIdeal ∧ ∃ hn : I.IsNormal,
      TauCeti.CommHopfAlgCat.kernelHopfIdeal
        (TauCeti.CommHopfAlgCat.coinvariantsι
          (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) hn) = I

/-- Ambient finite type and geometric reducedness are derived from geometry.
No reducedness or smoothness hypothesis is imposed on the subgroup. -/
theorem exactness : Exact j hN := by
  have hComparison := TauCetiInvariantKernelComparison.comparison j hN
  have oldFinite : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) :=
    AffineCoordinateModel.coordinateFinite k G
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing G) := by
    letI := AffineReducedField.global_smooth G
    exact SmoothFieldReduced.reduced (K := k)
  refine ⟨hComparison, ?_⟩
  let originalIdeal := RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) := by
    change @Algebra.FiniteType k (NaiveOrthogonal.globalRing G) _ _
      (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
    rw [TauCetiGamma.algebra_eq G]
    exact oldFinite
  letI : Algebra.IsGeometricallyReduced k (NaiveOrthogonal.globalRing G) :=
    TauCeti.instIsGeometricallyReducedOfPerfectField k (NaiveOrthogonal.globalRing G)
  obtain ⟨I, hI, hn⟩ := (TauCetiHopfNormal.wholeNormal j hN).2
  exact ⟨I, hI, hn, TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq
    (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) (I := I) hn⟩

end LocalDensityMass.TauCetiExactness
