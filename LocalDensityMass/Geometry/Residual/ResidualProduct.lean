import LocalDensityMass.Geometry.Residual.ResidualQuadraticPointsBasic
import LocalDensityMass.Geometry.Smoothening.ProductGroupSchemes
import LocalDensityMass.Geometry.Residual.ResidualProductBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticGroupMorphism

/-! The finite-support product of the reduced residual groups.
Zero residual spaces are retained as terminal factors on every scheme test. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- An omitted residual space is literally the zero module. -/
theorem residual_subsingleton_of_not_mem (i : ℕ) (hi : i ∉ L.residualIndices D) :
    Subsingleton (L.Residual D i) := by
  simpa only [L.mem_residualIndices, not_not] using hi

/-- Zero-space full quadratic groups have exactly one point on every scheme test,
including tests with nonreduced or zero global sections. -/
theorem residualQuadraticTest_subsingleton (i : ℕ) (hi : i ∉ L.residualIndices D)
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Subsingleton (X ⟶ Over.mk (L.residualQuadraticProjection D i)) := by
  letI := L.residualModule D i
  letI := L.residualQuadraticGroup D i
  letI := L.residual_subsingleton_of_not_mem D i hi
  let e := (L.residualQuadraticSchemePointsMulEquiv D i X).trans
    (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (NaiveOrthogonal.globalRing X))
  refine ⟨fun p q => e.injective ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact Subsingleton.elim _ _

/-- The same reduced zero-space target is terminal on all scheme tests by its
Mono inclusion into the full target, without receiving reducedness. -/
theorem residualReducedQuadraticTest_subsingleton (i : ℕ) (hi : i ∉ L.residualIndices D)
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Subsingleton (X ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) := by
  letI := L.residualReducedQuadraticInclusion_mono D i
  letI := L.residualQuadraticTest_subsingleton D i hi X
  refine ⟨fun p q => (cancel_mono (L.residualReducedQuadraticInclusionOver D i)).mp ?_⟩
  exact Subsingleton.elim _ _

/-- Product group, constructed from the same individual groups. -/
def residualProductGroup : GrpObj (L.residualProductTarget D) := by
  letI : ∀ j : ↑(L.residualIndices D), GrpObj (L.residualProductFamily D j) :=
    fun j => L.residualReducedQuadraticGroup D j.val
  exact ProductGroup.groupObject (L.residualProductFamily D)

/-- Every index has its projection; omitted factors have the
unique unit morphism to their zero-space target. -/
def residualProductProjection (i : ℕ) :
    L.residualProductTarget D ⟶ Over.mk (L.residualReducedQuadraticProjection D i) := by
  letI := L.residualReducedQuadraticGroup D i
  exact if hi : i ∈ L.residualIndices D then Pi.π (L.residualProductFamily D) ⟨i, hi⟩ else 1

@[simp] theorem residualProductProjection_active (i : ℕ) (hi : i ∈ L.residualIndices D) :
    L.residualProductProjection D i = Pi.π (L.residualProductFamily D) ⟨i, hi⟩ := by
  letI := L.residualReducedQuadraticGroup D i
  exact dif_pos hi

/-- The finite-support object satisfies the product universal property
for all indices, retaining the zero factors. -/
def residualProductIsLimit :
    IsLimit (Fan.mk (L.residualProductTarget D) (L.residualProductProjection D)) := by
  refine mkFanLimit (Fan.mk (L.residualProductTarget D) (L.residualProductProjection D))
    (fun s => Pi.lift (f := L.residualProductFamily D) (fun j : ↑(L.residualIndices D) => s.proj j.val)) ?_ ?_
  · intro s i
    change Pi.lift (f := L.residualProductFamily D) (fun j : ↑(L.residualIndices D) => s.proj j.val) ≫
      L.residualProductProjection D i = s.proj i
    by_cases hi : i ∈ L.residualIndices D
    · rw [L.residualProductProjection_active D i hi]
      exact Pi.lift_comp_π _ _
    · letI := L.residualReducedQuadraticTest_subsingleton D i hi s.pt
      exact Subsingleton.elim _ _
  · intro s f hf
    apply Pi.hom_ext (f := L.residualProductFamily D)
    intro j
    have h := hf j.val
    change f ≫ L.residualProductProjection D j.val = s.proj j.val at h
    have hp := congrArg (fun q => f ≫ q)
      (L.residualProductProjection_active D j.val j.property)
    exact (hp.symm.trans h).trans
      (Pi.lift_comp_π (f := L.residualProductFamily D)
        (fun j : ↑(L.residualIndices D) => s.proj j.val) j).symm

/-- Every all-index projection preserves both unit and multiplication. -/
theorem residualProductProjection_isMonHom (i : ℕ) :
    letI := L.residualProductGroup D
    letI := L.residualReducedQuadraticGroup D i
    IsMonHom (L.residualProductProjection D i) := by
  letI := L.residualProductGroup D
  letI := L.residualReducedQuadraticGroup D i
  letI : ∀ j : ↑(L.residualIndices D), GrpObj (L.residualProductFamily D j) :=
    fun j => L.residualReducedQuadraticGroup D j.val
  by_cases hi : i ∈ L.residualIndices D
  · rw [L.residualProductProjection_active D i hi]
    exact ProductGroup.projection_isMonHom (L.residualProductFamily D) ⟨i, hi⟩
  · apply ProductGroup.isMonHom_of_points
    · intro X
      letI := L.residualReducedQuadraticTest_subsingleton D i hi X
      exact Subsingleton.elim _ _
    · intro X p q
      letI := L.residualReducedQuadraticTest_subsingleton D i hi X
      exact Subsingleton.elim _ _

/-- The same product scheme represents the entire all-index point
family as a group, with no restrictions on the receiving scheme. -/
def residualProductPointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.residualProductGroup D
    letI : ∀ i : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) :=
      fun i => L.residualReducedQuadraticGroup D i
    (X ⟶ L.residualProductTarget D) ≃*
      ((i : ℕ) → X ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) := by
  letI := L.residualProductGroup D
  letI : ∀ i : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) :=
    fun i => L.residualReducedQuadraticGroup D i
  refine
    { toFun := fun p i => p ≫ L.residualProductProjection D i
      invFun := fun p => Pi.lift (f := L.residualProductFamily D) (fun j : ↑(L.residualIndices D) => p j.val)
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · intro p
    apply Pi.hom_ext (f := L.residualProductFamily D)
    intro j
    exact (Pi.lift_comp_π (f := L.residualProductFamily D)
      (fun j : ↑(L.residualIndices D) => p ≫ L.residualProductProjection D j.val) j).trans
        (congrArg (fun q => p ≫ q) (L.residualProductProjection_active D j.val j.property))
  · intro p
    funext i
    dsimp only
    by_cases hi : i ∈ L.residualIndices D
    · rw [L.residualProductProjection_active D i hi]
      exact Pi.lift_comp_π (f := L.residualProductFamily D)
        (fun j : ↑(L.residualIndices D) => p j.val) ⟨i, hi⟩
    · letI := L.residualReducedQuadraticTest_subsingleton D i hi X
      exact Subsingleton.elim _ _
  · intro p q
    funext i
    letI := L.residualProductProjection_isMonHom D i
    exact MonObj.mul_comp p q (L.residualProductProjection D i)

@[simp] theorem residualProductPointsMulEquiv_apply
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.residualProductTarget D) (i : ℕ) :
    letI := L.residualProductGroup D
    letI : ∀ i : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) :=
      fun i => L.residualReducedQuadraticGroup D i
    L.residualProductPointsMulEquiv D X p i = p ≫ L.residualProductProjection D i := rfl

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- The product map is the categorical lift of the same
individual reduced maps, with zero and empty support retained. -/
def residualProductMap :
    Over.mk (L.componentResidueProjection D m) ⟶ L.residualProductTarget D := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  exact Pi.lift (f := L.residualProductFamily D) (fun j : ↑(L.residualIndices D) => by
    letI := L.residualModule D j.val
    letI := L.residualModule_tower D j.val
    exact L.residueReducedQuadraticMap D m hm j.val)

/-- Every source phi_i is recovered by its product projection. -/
theorem residualProductMap_projection (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.residualProductMap D m hm ≫ L.residualProductProjection D i =
      L.residueReducedQuadraticMap D m hm i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  by_cases hi : i ∈ L.residualIndices D
  · rw [L.residualProductProjection_active D i hi]
    exact Pi.lift_comp_π _ _
  · letI := L.residualReducedQuadraticTest_subsingleton D i hi
      (Over.mk (L.componentResidueProjection D m))
    exact Subsingleton.elim _ _

/-- Product unit/multiplication diagrams, derived from every individual reduced group morphism. -/
theorem residualProductMap_isMonHom :
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    IsMonHom (L.residualProductMap D m hm) := by
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI : ∀ j : ↑(L.residualIndices D), GrpObj (L.residualProductFamily D j) :=
    fun j => L.residualReducedQuadraticGroup D j.val
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : ∀ i : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) :=
    fun i => L.residualReducedQuadraticGroup D i
  let f : (j : ↑(L.residualIndices D)) →
      Over.mk (L.componentResidueProjection D m) ⟶ L.residualProductFamily D j := fun j => by
    letI := L.residualModule D j.val
    letI := L.residualModule_tower D j.val
    exact L.residueReducedQuadraticMap D m hm j.val
  letI : ∀ j : ↑(L.residualIndices D), IsMonHom (f j) := by
    intro j
    letI := L.residualModule D j.val
    letI := L.residualModule_tower D j.val
    letI := L.residualQuadraticGroup D j.val
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D j.val)) :=
      L.residualQuadraticGroup D j.val
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    exact L.residueReducedQuadraticMap_isMonHom D m hm j.val
  exact ProductGroup.lift_isMonHom (L.residualProductFamily D) f

/-- The product inverse diagram. -/
theorem residualProductMap_inv :
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    GrpObj.inv ≫ L.residualProductMap D m hm =
      L.residualProductMap D m hm ≫ GrpObj.inv := by
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualProductMap_isMonHom D m hm
  exact GrpObj.inv_hom (L.residualProductMap D m hm)

/-- All scheme tests have the product point hom. -/
def residualProductPointHom (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    (X ⟶ L.componentResidueObject D m) →* (X ⟶ L.residualProductTarget D) := by
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualProductMap_isMonHom D m hm
  exact
    { toFun := fun p => p ≫ L.residualProductMap D m hm
      map_one' := MonObj.one_comp _
      map_mul' := fun p q => MonObj.mul_comp p q _ }

/-- Entire reduced coordinates of every projected product test. -/
theorem residualProductPointHom_coordinates (i : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    NaiveOrthogonal.affineOverHomEquiv (L.residualReducedQuadraticRing D i) X
      (L.residualProductPointHom D m hm X p ≫ L.residualProductProjection D i) =
        (NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X p).comp
          (L.residueReducedQuadraticCoordinates D m hm i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  have h : (p ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D i =
      p ≫ L.residueReducedQuadraticMap D m hm i :=
    (Category.assoc p (L.residualProductMap D m hm) (L.residualProductProjection D i)).trans
      (congrArg (fun q => p ≫ q) (L.residualProductMap_projection D m hm i))
  exact (congrArg (fun q => NaiveOrthogonal.affineOverHomEquiv
    (L.residualReducedQuadraticRing D i) X q) h).trans
      (ComponentAffine.coordinates_spec_comp (L.residualReducedQuadraticRing D i)
        (L.componentResidueRing D m) X p (L.residueReducedQuadraticCoordinates D m hm i))

end LocalDensityMass.BasedLattice
