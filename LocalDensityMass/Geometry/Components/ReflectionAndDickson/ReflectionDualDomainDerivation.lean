import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionDualParameter
import LocalDensityMass.Geometry.Smoothening.OrthogonalDualNumberTangent

/-! The dual point gives a derivation at its identity.
The square-zero ideal is in the receiving dual ring, not in the source ring. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (hi : i ∈ L.residualIndices D) (K : Type u) [CommRing K] [Algebra κ K]
  (x w : Fin n → K)
local notation "q" => MvPolynomial.map D.reduction
  (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero)
variable [IsAdicComplete (maximalIdeal A) A]

/-- Coordinates of the same left-centered dual point. -/
def reflectionDualSourceCoordinates (hx : IsUnit (MvPolynomial.aeval x q)) (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    L.componentResidueRing D m →ₐ[κ] DualNumber K := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  exact AffineEtaleReduction.coordinates (L.componentResidueRing D m)
    (L.reflectionDualLeftCenteredPoint D i hi K x w hx m)

/-- Entire specialization is the identity counit, base changed to K. -/
theorem reflectionDualSourceCoordinates_specialization
    (hx : IsUnit (MvPolynomial.aeval x q)) (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    (fstHom κ K K).comp (L.reflectionDualSourceCoordinates D i hi K x w hx m) =
      (Algebra.ofId κ K).comp
        (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
  calc
    (fstHom κ K K).comp (L.reflectionDualSourceCoordinates D i hi K x w hx m) =
        AffineEtaleReduction.coordinates (L.componentResidueRing D m)
          (AffineEtaleReduction.affineMap (fstHom κ K K) ≫
            L.reflectionDualLeftCenteredPoint D i hi K x w hx m) :=
      (AffineEtaleReduction.coordinates_comp (L.componentResidueRing D m)
        (fstHom κ K K) (L.reflectionDualLeftCenteredPoint D i hi K x w hx m)).symm
    _ = AffineEtaleReduction.coordinates (L.componentResidueRing D m)
        (1 : AffineEtaleReduction.affine (A := κ) K ⟶
          AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      congrArg (AffineEtaleReduction.coordinates (L.componentResidueRing D m))
        (L.reflectionDualLeftCenteredPoint_identity D i hi K x w hx m)
    _ = _ := AffineEtaleReduction.coordinates_one (L.componentResidueRing D m)

/-- A derivation of the entire source ring. Its scalar action is the fixed
identity counit followed by inl, independently of the moving reflection point. -/
def reflectionDualSourceIdealDerivation
    (hx : IsUnit (MvPolynomial.aeval x q)) (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    let e := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
    let eDual := (inlAlgHom κ K K).comp e
    letI : Algebra (L.componentResidueRing D m) (DualNumber K) := eDual.toAlgebra
    Derivation κ (L.componentResidueRing D m) (DualNumberTangent.ideal K) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
  let e := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
  let eDual := (inlAlgHom κ K K).comp e
  letI : Algebra (L.componentResidueRing D m) (DualNumber K) := eDual.toAlgebra
  letI : IsScalarTower κ (L.componentResidueRing D m) (DualNumber K) :=
    IsScalarTower.of_algebraMap_eq (fun a => (eDual.commutes a).symm)
  apply derivationToSquareZeroOfLift (DualNumberTangent.ideal K)
    (DualNumberTangent.ideal_square K)
    (L.reflectionDualSourceCoordinates D i hi K x w hx m)
  apply AlgHom.ext
  intro r
  apply Ideal.Quotient.eq.mpr
  change ((L.reflectionDualSourceCoordinates D i hi K x w hx m) r - eDual r).fst = 0
  change ((L.reflectionDualSourceCoordinates D i hi K x w hx m) r).fst - e r = 0
  exact sub_eq_zero.mpr (AlgHom.congr_fun
    (L.reflectionDualSourceCoordinates_specialization D i hi K x w hx m) r)

/-- The produced derivation is exactly the epsilon coefficient of every coordinate. This is not a chosen tangent map or a caller derivative certificate. -/
theorem reflectionDualSourceIdealDerivation_snd
    (hx : IsUnit (MvPolynomial.aeval x q)) (m : ℕ)
    (r : L.componentResidueRing D m) :
    letI := L.componentResidueRingAlgebra D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    let e := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
    letI : Algebra (L.componentResidueRing D m) (DualNumber K) :=
      ((inlAlgHom κ K K).comp e).toAlgebra
    ((L.reflectionDualSourceIdealDerivation D i hi K x w hx m r).val).snd =
      ((L.reflectionDualSourceCoordinates D i hi K x w hx m) r).snd := by
  change ((L.reflectionDualSourceCoordinates D i hi K x w hx m) r).snd - 0 =
    ((L.reflectionDualSourceCoordinates D i hi K x w hx m) r).snd
  exact sub_zero _

end LocalDensityMass.BasedLattice
