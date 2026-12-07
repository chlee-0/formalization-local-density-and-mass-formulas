import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroupFunctoriality
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroup

/-! Same-field component maps for the retained source chain.
All maps are the pulled-back comparisons, retaining old point classes
and canonical reflection values. Field-extension and Pi scheme are separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Same finite-chain coordinates, with base-scalar actions. -/
def chainCoordinateMap (m : ℕ) : (L.geometricDilatationStage D 0).carrier →ₐ[A]
    (L.geometricDilatationStage D m).carrier := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Chain.coordinateMap F κ (AlgebraicClosure κ) D.reduction_surjective
    D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
    (L.geometricDilatationStage D 0) m

theorem chainCoordinateMap_comparison (m : ℕ) :
    affineMap (L.chainCoordinateMap D m) = L.geometricDilatationChainComparisonOver D m := rfl

/-- The naive comparison retains the entire chain coordinate map. -/
theorem chainCoordinateMap_source (m : ℕ) :
    (L.chainCoordinateMap D m).comp (L.geometricDilatationSourceCoordinateMap D 0) =
      L.geometricDilatationSourceCoordinateMap D m := rfl

/-- Chain comparison is a morphism of retained groups. -/
theorem chainComparison_isMonHom (m : ℕ) :
    IsMonHom (L.geometricDilatationChainComparisonOver D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Chain.comparison_isMonHom F κ (AlgebraicClosure κ) D.reduction_surjective
    D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
    (L.geometricDilatationStage D 0) m

/-- Geometric base change of the same source-chain comparison. -/
def geometricChainComparison (m : ℕ) : L.geometricModelGroup D m ⟶
    L.geometricModelGroup D 0 :=
  (Over.pullback (geometricResidueMap (A := A) D)).map
    (L.geometricDilatationChainComparisonOver D m)

/-- Monoidal pullback supplies the group-morphism laws on exact fibre endpoints. -/
theorem geometricChainComparison_isMonHom (m : ℕ) :
    letI := L.geometricGroupObject D m
    letI := L.geometricGroupObject D 0
    IsMonHom (L.geometricChainComparison D m) := by
  letI := L.geometricGroupObject D m
  letI := L.geometricGroupObject D 0
  letI := L.chainComparison_isMonHom D m
  change IsMonHom ((Over.pullback (geometricResidueMap (A := A) D)).map
    (L.geometricDilatationChainComparisonOver D m))
  infer_instance

/-- Constructed component group map, from the chain comparison itself. -/
def componentChainMap (m : ℕ) :
    letI := L.geometricGroupObject D m
    letI := L.geometricGroupObject D 0
    L.geometricComponentGroup D m →* L.geometricComponentGroup D 0 := by
  letI := L.geometricGroupObject D m
  letI := L.geometricGroupObject D 0
  letI := L.geometricChainComparison_isMonHom D m
  exact ComponentPointGroup.map (L.geometricChainComparison D m)

/-- Every field-point class follows the pulled-back comparison. -/
theorem componentChainMap_projection (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    L.componentChainMap D m (L.componentProjection D m p) =
      L.componentProjection D 0 (p ≫ L.geometricChainComparison D m) := rfl

/-- Agreement with old TOPOLOGICAL classes uses the literal geometric map. -/
theorem componentChainMap_class (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    L.componentClassesEquiv D 0
      (L.componentChainMap D m (L.componentProjection D m p)) =
      L.geometricComponentClass D 0
        ((L.geometricChainComparison D m).left
          (p.left (closedPoint (AlgebraicClosure κ)))) := rfl

/-- Comparison from the recursive successor, retaining same coefficients. -/
def successorComparison (m : ℕ) :
    affine (A := A) (L.geometricDilatationStage D (m + 1)).carrier ⟶
      affine (A := A) (L.geometricDilatationStage D m).carrier :=
  affineMap (L.geometricDilatationStage_successorMap D m)

/-- Entire naive coordinates retain the recursive successor map. -/
theorem successorComparison_source (m : ℕ) :
    L.successorComparison D m ≫ L.geometricDilatationSourceComparisonOver D m =
      L.geometricDilatationSourceComparisonOver D (m + 1) := by
  exact (affineMap_comp (L.geometricDilatationSourceCoordinateMap D m)
    (L.geometricDilatationStage_successorMap D m)).symm

/-- Successor group laws come from the genuine retained saturated step. -/
theorem successorComparison_isMonHom (m : ℕ) :
    IsMonHom (L.successorComparison D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Chain.stepMap_isMonHom F κ (AlgebraicClosure κ) D.reduction_surjective
    D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
    (L.geometricDilatationStage D m)

/-- Successor comparison on the same geometric fibres. -/
def geometricSuccessorComparison (m : ℕ) :
    L.geometricModelGroup D (m + 1) ⟶ L.geometricModelGroup D m :=
  (Over.pullback (geometricResidueMap (A := A) D)).map (L.successorComparison D m)

theorem geometricSuccessorComparison_isMonHom (m : ℕ) :
    letI := L.geometricGroupObject D (m + 1)
    letI := L.geometricGroupObject D m
    IsMonHom (L.geometricSuccessorComparison D m) := by
  letI := L.geometricGroupObject D (m + 1)
  letI := L.geometricGroupObject D m
  letI := L.successorComparison_isMonHom D m
  change IsMonHom ((Over.pullback (geometricResidueMap (A := A) D)).map
    (L.successorComparison D m))
  infer_instance

/-- Recursive component group map, retaining the full successor comparison. -/
def componentSuccessorMap (m : ℕ) :
    letI := L.geometricGroupObject D (m + 1)
    letI := L.geometricGroupObject D m
    L.geometricComponentGroup D (m + 1) →* L.geometricComponentGroup D m := by
  letI := L.geometricGroupObject D (m + 1)
  letI := L.geometricGroupObject D m
  letI := L.geometricSuccessorComparison_isMonHom D m
  exact ComponentPointGroup.map (L.geometricSuccessorComparison D m)

theorem componentSuccessorMap_projection (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D (m + 1))) :
    L.componentSuccessorMap D m (L.componentProjection D (m + 1) p) =
      L.componentProjection D m (p ≫ L.geometricSuccessorComparison D m) := rfl

/-- Chain recursion on entire over-A comparison maps. -/
theorem chainComparison_succ (m : ℕ) :
    L.geometricDilatationChainComparisonOver D (m + 1) =
      L.successorComparison D m ≫ L.geometricDilatationChainComparisonOver D m := by
  rw [← chainCoordinateMap_comparison, ← chainCoordinateMap_comparison,
    successorComparison, ← affineMap_comp]
  rfl

/-- Pullback preserves the same recursive comparison diagram. -/
theorem geometricChainComparison_succ (m : ℕ) :
    L.geometricChainComparison D (m + 1) =
      L.geometricSuccessorComparison D m ≫ L.geometricChainComparison D m := by
  let T := Over.pullback (geometricResidueMap (A := A) D)
  exact (congrArg (fun f => T.map f) (L.chainComparison_succ D m)).trans
    (T.map_comp (L.successorComparison D m)
      (L.geometricDilatationChainComparisonOver D m))

/-- Constructed component maps compose along the retained chain. -/
theorem componentChainMap_succ (m : ℕ) :
    letI := L.geometricGroupObject D (m + 1)
    letI := L.geometricGroupObject D m
    letI := L.geometricGroupObject D 0
    L.componentChainMap D (m + 1) =
      (L.componentChainMap D m).comp (L.componentSuccessorMap D m) := by
  letI := L.geometricGroupObject D (m + 1)
  letI := L.geometricGroupObject D m
  letI := L.geometricGroupObject D 0
  apply MonoidHom.ext
  intro c
  refine Quotient.inductionOn c ?_
  intro p
  change L.componentChainMap D (m + 1) (L.componentProjection D (m + 1) p) =
    L.componentChainMap D m
      (L.componentSuccessorMap D m (L.componentProjection D (m + 1) p))
  rw [componentChainMap_projection, componentSuccessorMap_projection,
    componentChainMap_projection, geometricChainComparison_succ, Category.assoc]

section Reflections
variable [IsAdicComplete (maximalIdeal A) A]

/-- Unique smooth isometry lifts commute with entire chain coordinates. -/
theorem isometryAlgebraMap_chain (m : ℕ) (S : Type u)
    [CommRing S] [Algebra A S] [Algebra.Smooth A S] (p : NaiveOrthogonal.Point L.gram S) :
    (L.isometryAlgebraMap D m S p).comp (L.chainCoordinateMap D m) =
      L.isometryAlgebraMap D 0 S p := by
  apply (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D 0 S).injective
  rw [geometricDilatationSource_smoothAlgebraIsometryEquiv_apply,
    AlgHom.comp_assoc, chainCoordinateMap_source, isometryAlgebraMap_comparison]
  simp only [NaiveOrthogonal.represented_lift, isometryAlgebraMap, Equiv.apply_symm_apply]

/-- Every reflected reduction preserves its over-field point through
same chain comparison. No point or component compatibility certificate. -/
theorem reflectionGeometricGroupPoint_chain (m j : ℕ) (S : Type u)
    [CommRing S] [Algebra A S] [Algebra.Smooth A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ)
      (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S),
    L.reflectionGeometricGroupPoint D m j S ρ p ≫
      L.geometricChainComparison D m =
        L.reflectionGeometricGroupPoint D 0 j S ρ p := by
  intro ρ p
  apply Over.OverMorphism.ext
  change geometricAlgebraPoint D _ S ρ _ ≫
    ((Over.pullback (geometricResidueMap (A := A) D)).map
      (affineMap (L.chainCoordinateMap D m))).left = _
  rw [geometricAlgebraPoint_map, isometryAlgebraMap_chain]
  rfl

/-- Canonical reflected component elements are compatible across stages. -/
theorem reflectionComponentElement_chain (m j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.componentChainMap D m (L.reflectionComponentElement D m j hj) =
      L.reflectionComponentElement D 0 j hj := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  unfold reflectionComponentElement
  rw [componentChainMap_projection, reflectionGeometricGroupPoint_chain]

/-- Entire smooth-test isometry evaluations preserve successor coordinates. -/
theorem isometryAlgebraMap_successor (m : ℕ) (S : Type u)
    [CommRing S] [Algebra A S] [Algebra.Smooth A S] (p : NaiveOrthogonal.Point L.gram S) :
    (L.isometryAlgebraMap D (m + 1) S p).comp
      (L.geometricDilatationStage_successorMap D m) = L.isometryAlgebraMap D m S p := by
  apply (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m S).injective
  rw [geometricDilatationSource_smoothAlgebraIsometryEquiv_apply, AlgHom.comp_assoc]
  change (NaiveOrthogonal.represented L.gram)
    ((L.isometryAlgebraMap D (m + 1) S p).comp
      (L.geometricDilatationSourceCoordinateMap D (m + 1))) = _
  rw [isometryAlgebraMap_comparison]
  simp only [NaiveOrthogonal.represented_lift, isometryAlgebraMap, Equiv.apply_symm_apply]

theorem reflectionGeometricGroupPoint_successor (m j : ℕ) (S : Type u)
    [CommRing S] [Algebra A S] [Algebra.Smooth A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ)
      (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S),
    L.reflectionGeometricGroupPoint D (m + 1) j S ρ p ≫
      L.geometricSuccessorComparison D m =
        L.reflectionGeometricGroupPoint D m j S ρ p := by
  intro ρ p
  apply Over.OverMorphism.ext
  change geometricAlgebraPoint D _ S ρ _ ≫
    ((Over.pullback (geometricResidueMap (A := A) D)).map
      (affineMap (L.geometricDilatationStage_successorMap D m))).left = _
  rw [geometricAlgebraPoint_map, isometryAlgebraMap_successor]
  rfl

/-- Successor component map retains same canonical supported reflection element. -/
theorem reflectionComponentElement_successor (m j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.componentSuccessorMap D m (L.reflectionComponentElement D (m + 1) j hj) =
      L.reflectionComponentElement D m j hj := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  unfold reflectionComponentElement
  rw [componentSuccessorMap_projection, reflectionGeometricGroupPoint_successor]

end Reflections
end BasedLattice
end LocalDensityMass
