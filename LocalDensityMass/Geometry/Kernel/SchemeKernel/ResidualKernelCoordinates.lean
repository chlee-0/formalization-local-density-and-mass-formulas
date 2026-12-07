import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualReducedKernelGroup

/-! Phi kernel membership is exact triviality of all reduced/
full residual actions and entire coordinate maps, including zero indices. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance residualKernelCoordinatesModule (i : ℕ) : Module κ (L.Residual D i) := L.residualModule D i
local instance residualKernelCoordinatesSourceRing : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance residualKernelCoordinatesSourceGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance residualKernelCoordinatesTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance residualKernelCoordinatesReducedGroup (i : ℕ) :
    GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
local instance residualKernelCoordinatesFullGroup (i : ℕ) :
    GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i

/-- All indices detect the entire kernel; omitted factors are
unit targets, not forgotten conditions. -/
theorem residualKernelPoint_iff_reduced (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : ∀ i : ℕ, IsScalarTower A κ (L.Residual D i) := fun i => L.residualModule_tower D i
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    p ∈ (L.residualProductPointHom D m hm X).ker ↔
      ∀ i : ℕ, p ≫ L.residueReducedQuadraticMap D m hm i = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : ∀ i : ℕ, IsScalarTower A κ (L.Residual D i) := fun i => L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  change p ≫ L.residualProductMap D m hm = 1 ↔ _
  constructor
  · intro h i
    letI := L.residualProductProjection_isMonHom D i
    have hp := congrArg (fun q => q ≫ L.residualProductProjection D i) h
    rw [Category.assoc,L.residualProductMap_projection,MonObj.one_comp] at hp
    exact hp
  · intro h
    apply (L.residualProductPointsMulEquiv D X).injective
    funext i
    letI := L.residualProductProjection_isMonHom D i
    change (p ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D i =
      1 ≫ L.residualProductProjection D i
    rw [Category.assoc,L.residualProductMap_projection,h i,MonObj.one_comp]

/-- The reduced-to-full Mono and same factor square give the
exact full quadratic action kernel on every scheme test. -/
theorem residualKernelPoint_iff_full (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : ∀ i : ℕ, IsScalarTower A κ (L.Residual D i) := fun i => L.residualModule_tower D i
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    p ∈ (L.residualProductPointHom D m hm X).ker ↔
      ∀ i : ℕ, p ≫ L.residueQuadraticMap D m hm i = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : ∀ i : ℕ, IsScalarTower A κ (L.Residual D i) := fun i => L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  rw [L.residualKernelPoint_iff_reduced]
  constructor
  · intro h i
    letI := L.residualReducedQuadraticInclusion_isMonHom D i
    have hp := congrArg (fun q => q ≫ L.residualReducedQuadraticInclusionOver D i) (h i)
    rw [Category.assoc,L.residueReducedQuadraticMap_comp,MonObj.one_comp] at hp
    exact hp
  · intro h i
    letI := L.residualReducedQuadraticInclusion_isMonHom D i
    letI := L.residualReducedQuadraticInclusion_mono D i
    apply (cancel_mono (L.residualReducedQuadraticInclusionOver D i)).mp
    rw [Category.assoc,L.residueReducedQuadraticMap_comp,h i,MonObj.one_comp]

/-- Entire coefficient homs, both forward/inverse matrix arrays and
Gamma scalars have unit values exactly on the same phi kernel. -/
theorem residualKernelPoint_iff_coordinates (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : ∀ i : ℕ, IsScalarTower A κ (L.Residual D i) := fun i => L.residualModule_tower D i
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    p ∈ (L.residualProductPointHom D m hm X).ker ↔
      ∀ i : ℕ,
        (NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X p).comp
          (L.residueQuadraticCoordinates D m hm i) =
            NaiveOrthogonal.affineOverHomEquiv (L.residualQuadraticRing D i) X
              (1 : X ⟶ Over.mk (L.residualQuadraticProjection D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : ∀ i : ℕ, IsScalarTower A κ (L.Residual D i) := fun i => L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  let p₀ : X ⟶ AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m) := p
  have hcomp (i : ℕ) :
      NaiveOrthogonal.affineOverHomEquiv (L.residualQuadraticRing D i) X
        (p ≫ L.residueQuadraticMap D m hm i) =
      (NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X p).comp
        (L.residueQuadraticCoordinates D m hm i) := by
    change NaiveOrthogonal.affineOverHomEquiv (L.residualQuadraticRing D i) X
      (p₀ ≫ AffineEtaleReduction.affineMap (L.residueQuadraticCoordinates D m hm i)) =
      (NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X p₀).comp
        (L.residueQuadraticCoordinates D m hm i)
    exact ComponentAffine.coordinates_spec_comp (L.residualQuadraticRing D i)
      (L.componentResidueRing D m) X p₀ (L.residueQuadraticCoordinates D m hm i)
  rw [L.residualKernelPoint_iff_full]
  constructor
  · intro h i
    exact (hcomp i).symm.trans
      (congrArg (NaiveOrthogonal.affineOverHomEquiv (L.residualQuadraticRing D i) X) (h i))
  · intro h i
    exact (NaiveOrthogonal.affineOverHomEquiv (L.residualQuadraticRing D i) X).injective
      ((hcomp i).trans (h i))

/-- Reduced kernel point has true unit value on every full factor. -/
theorem residualReducedKernelPoint_full (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.residualReducedKernelObject D m hm) (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : ∀ i : ℕ, IsScalarTower A κ (L.Residual D i) := fun i => L.residualModule_tower D i
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    (p ≫ L.residualReducedKernelSourceInclusion D m hm) ≫
      L.residueQuadraticMap D m hm i = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : ∀ i : ℕ, IsScalarTower A κ (L.Residual D i) := fun i => L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  have hp : (p ≫ L.residualReducedKernelSourceInclusion D m hm) ∈
      (L.residualProductPointHom D m hm X).ker := by
    change (p ≫ L.residualReducedKernelSourceInclusion D m hm) ≫
      L.residualProductMap D m hm = 1
    rw [Category.assoc,L.residualReducedKernelSourceInclusion_identity,MonObj.comp_one]
  exact (L.residualKernelPoint_iff_full D m hm X _).mp hp i
end LocalDensityMass.BasedLattice
