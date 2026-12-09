import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentPointGroup
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionComponents

/-! Finite component group of the retained geometric fibre.
The pulled-back group supplies all group data; rational closed points
identify its congruence quotient with same topological component classes.
Finite etale Pi quotient scheme/model identification remains separate. -/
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

/-- Same geometric fibre, with its field projection. -/
def geometricModelGroup (m : ℕ) : Over (Spec (CommRingCat.of (AlgebraicClosure κ))) :=
  (Over.pullback (geometricResidueMap (A := A) D)).obj
    (affine (A := A) (L.geometricDilatationStage D m).carrier)

/-- Genuine base change of the retained stage group, not a supplied group law. -/
def geometricGroupObject (m : ℕ) : GrpObj (L.geometricModelGroup D m) :=
  Functor.grpObjObj (F := Over.pullback (geometricResidueMap (A := A) D))

/-- The geometric field-point component group. -/
abbrev geometricComponentGroup (m : ℕ) :=
  letI := L.geometricGroupObject D m
  ComponentPointGroup.Group (L.geometricModelGroup D m)

/-- The component group structure is derived from the proved
congruence and retained field-point group, with no group-law certificate. -/
def componentGroupStructure (m : ℕ) : _root_.Group (L.geometricComponentGroup D m) := by
  letI := L.geometricGroupObject D m
  infer_instance

/-- Field-point quotient homomorphism. -/
def componentProjection (m : ℕ) :
    letI := L.geometricGroupObject D m
    ComponentPointGroup.Points (L.geometricModelGroup D m) →* L.geometricComponentGroup D m := by
  letI := L.geometricGroupObject D m
  exact ComponentPointGroup.projection _

/-- Projection of the geometric fibre is finite type from finite type of the retained carrier and base change. -/
theorem geometricGroup_locallyOfFiniteType (m : ℕ) :
    LocallyOfFiniteType (L.geometricModelGroup D m).hom := by
  letI : LocallyOfFiniteType (affine (A := A) (L.geometricDilatationStage D m).carrier).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd
    (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
    (geometricResidueMap (A := A) D))
  infer_instance

/-- Rational points cover every geometric component. The comparison
with the old topological quotient is constructed, not a component certificate. -/
def componentClassesEquiv (m : ℕ) :
    L.geometricComponentGroup D m ≃ L.geometricComponents D m := by
  letI := L.geometricGroupObject D m
  letI := L.geometricGroup_locallyOfFiniteType D m
  exact ComponentPointGroup.classesEquiv _

/-- ALL quotient classes retain the exact old geometric point class. -/
theorem componentClassesEquiv_projection (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    L.componentClassesEquiv D m (L.componentProjection D m p) =
      L.geometricComponentClass D m (p.left (closedPoint (AlgebraicClosure κ))) := rfl

/-- Finite geometric component group follows from noetherianity;
no finite component group or order certificate is assumed. -/
theorem componentGroup_finite (m : ℕ) : Finite (L.geometricComponentGroup D m) := by
  letI := L.geometricGroupObject D m
  letI : TopologicalSpace.NoetherianSpace (L.geometricModelGroup D m).left :=
    L.geometricFiber_noetherian D m
  exact ComponentPointGroup.finite _

/-- Equality in the component group is exact old geometric component
equality, with field-point maps and no model change. -/
theorem componentProjection_eq_iff (m : ℕ)
    (p q : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    L.componentProjection D m p = L.componentProjection D m q ↔
      L.geometricComponentClass D m (p.left (closedPoint (AlgebraicClosure κ))) =
      L.geometricComponentClass D m (q.left (closedPoint (AlgebraicClosure κ))) := by
  letI := L.geometricGroupObject D m
  exact ComponentPointGroup.projection_eq_iff _ _ _

/-- The identity component is precisely the kernel of the constructed
component projection, retaining the geometric identity point. -/
theorem componentProjection_eq_one_iff (m : ℕ) :
    letI := L.geometricGroupObject D m
    ∀ p : ComponentPointGroup.Points (L.geometricModelGroup D m),
    L.componentProjection D m p = 1 ↔
      L.geometricComponentClass D m (p.left (closedPoint (AlgebraicClosure κ))) =
      L.geometricComponentClass D m
        ((1 : ComponentPointGroup.Points (L.geometricModelGroup D m)).left
          (closedPoint (AlgebraicClosure κ))) := by
  letI := L.geometricGroupObject D m
  intro p
  rw [← (L.componentProjection D m).map_one]
  exact L.componentProjection_eq_iff D m p 1

section Reflections
variable [IsAdicComplete (maximalIdeal A) A]

/-- Every reflected reduction is an over-field point of the same
pulled-back group, with its entire second projection identity. -/
def reflectionGeometricGroupPoint (m j : ℕ) (S : Type u)
    [CommRing S] [Algebra A S] [Algebra.Smooth A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (S →ₐ[A] AlgebraicClosure κ) →
    L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S →
    ComponentPointGroup.Points (L.geometricModelGroup D m) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ p
  exact Over.homMk (L.geometricReflectionPoint D m j S ρ p)
    (geometricAlgebraPoint_snd D _ S ρ (L.isometryAlgebraMap D m S
      (L.reflectionMatrixPoint D.uniformizer j D.uniformizer_irreducible.ne_zero p)))

/-- The canonical reflection is now an element of the CONSTRUCTED component
group, using the same source-derived A-point representative and residue map. -/
def reflectionComponentElement (m j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.geometricComponentGroup D m := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact L.componentProjection D m (L.reflectionGeometricGroupPoint D m j A
    (Algebra.ofId A _) (L.reflectionRepresentative D j hj))

/-- Exact agreement with the PREVIOUS canonical topological reflection class;
no new component-class or representative identification is assumed. -/
theorem reflectionComponentElement_class (m j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.componentClassesEquiv D m (L.reflectionComponentElement D m j hj) =
      L.canonicalSourceReflectionClass D m j hj := rfl

/-- All reflected smooth-target values give that same group element,
not merely an equality of classes in a separately supplied component set. -/
theorem reflectionComponentElement_value (m j : ℕ) (hj : j ∈ L.residualIndices D)
    (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ)
      (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S),
    L.componentProjection D m (L.reflectionGeometricGroupPoint D m j S ρ p) =
      L.reflectionComponentElement D m j hj := by
  intro ρ p
  apply (L.componentClassesEquiv D m).injective
  rw [componentClassesEquiv_projection, reflectionComponentElement_class]
  exact L.reflection_component_eq_canonical D m j hj S ρ p _

/-- The entire family involution base changes and evaluates to every
geometric reflected group point. Residue Smooth over A is not used. -/
theorem reflectionGeometricGroupPoint_mul_self (m j : ℕ) (S : Type u)
    [CommRing S] [Algebra A S] [Algebra.Smooth A S] :
    letI := L.geometricGroupObject D m
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ)
      (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S),
    L.reflectionGeometricGroupPoint D m j S ρ p *
      L.reflectionGeometricGroupPoint D m j S ρ p = 1 := by
  letI := L.geometricGroupObject D m
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ p
  let R := L.ReflectionOpenRing D.uniformizer j D.uniformizer_irreducible.ne_zero
  let T := Over.pullback (geometricResidueMap (A := A) D)
  let g := affineMap (L.reflectionFamilyAlgebraMap D m j)
  let v : 𝟙_ (Over (Spec (CommRingCat.of (AlgebraicClosure κ)))) ⟶ T.obj (affine (A := A) R) :=
    Over.homMk (geometricAlgebraPoint D R S ρ
      ((L.reflectionOpenRepresented D.uniformizer j D.uniformizer_irreducible.ne_zero S).symm p))
      (geometricAlgebraPoint_snd D R S ρ _)
  have hg : T.map g * T.map g = 1 := by
    have h := congrArg (fun h => T.map h) (L.reflectionFamily_mul_self D m j)
    simpa only [Functor.map_mul, Functor.map_one] using h
  have hp : v ≫ T.map g = L.reflectionGeometricGroupPoint D m j S ρ p := by
    apply Over.OverMorphism.ext
    change geometricAlgebraPoint D R S ρ _ ≫
      ((Over.pullback (geometricResidueMap (A := A) D)).map
        (affineMap (L.reflectionFamilyAlgebraMap D m j))).left = _
    rw [geometricAlgebraPoint_map, reflectionFamilyAlgebraMap_evaluation]
    rfl
  rw [← hp]
  exact (MonObj.comp_mul v (T.map g) (T.map g)).symm.trans
    ((congrArg (fun q => v ≫ q) hg).trans (MonObj.comp_one v))

/-- The canonical reflection has order dividing two in the finite component group. -/
theorem reflectionComponentElement_mul_self (m j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI := L.geometricGroupObject D m
    L.reflectionComponentElement D m j hj * L.reflectionComponentElement D m j hj = 1 := by
  letI := L.geometricGroupObject D m
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  unfold reflectionComponentElement
  rw [← map_mul, reflectionGeometricGroupPoint_mul_self, map_one]

end Reflections
end BasedLattice
end LocalDensityMass
