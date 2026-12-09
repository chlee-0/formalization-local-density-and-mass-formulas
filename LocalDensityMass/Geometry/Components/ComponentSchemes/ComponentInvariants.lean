import LocalDensityMass.Geometry.Components.RationalDescent.SemilinearComponentCoordinates
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentFiniteSupport

/-! κ-invariant component-function algebra and coordinate embedding.
These constructed invariant subalgebras are not a finite-etale descent certificate.
Finite etaleness/base-change/scheme descent/group quotient remain separate. -/
noncomputable section
namespace LocalDensityMass
universe u

/-- Simultaneous fixed subalgebra of an ordinary algebra-automorphism
family. Group laws or a finite-model certificate are not needed for this definition. -/
def equivFixedSubalgebra {k R G : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (Φ : G → R ≃ₐ[k] R) : Subalgebra k R where
  carrier := {r | ∀ g, Φ g r = r}
  zero_mem' := fun g => (Φ g).map_zero
  one_mem' := fun g => (Φ g).map_one
  add_mem' := fun hx hy g => by rw [map_add, hx g, hy g]
  mul_mem' := fun hx hy g => by rw [map_mul, hx g, hy g]
  algebraMap_mem' := fun r g => (Φ g).commutes r

/-- The entire fixedness condition is equality in the base ring. -/
theorem mem_equivFixedSubalgebra {k R G : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (Φ : G → R ≃ₐ[k] R) (r : R) :
    r ∈ equivFixedSubalgebra Φ ↔ ∀ g, Φ g r = r := Iff.rfl

namespace BasedLattice
open IsLocalRing
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Constructed κ-subalgebra of split functions fixed by entire Galois family. -/
def invariantComponentAlgebra (m : ℕ) :
    Subalgebra κ (L.splitComponentAlgebra D m) :=
  equivFixedSubalgebra (L.splitComponentScalarEquiv D m)

/-- The exact value and old-class permutation invariant equation. -/
theorem invariantComponentAlgebra_mem (m : ℕ) (f : L.splitComponentAlgebra D m) :
    f ∈ L.invariantComponentAlgebra D m ↔
      ∀ (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponents D m),
        σ (f (L.scalarComponentEquiv D m σ c)) = f c := by
  change (∀ σ, L.splitComponentScalarEquiv D m σ f = f) ↔ _
  constructor
  · intro h σ c
    exact congrFun (h σ) c
  · intro h σ
    ext c
    exact h σ c

/-- Simultaneous invariant subalgebra of same tensor coordinates. -/
def invariantGeometricAlgebra (m : ℕ) :
    letI := L.geometricComponentRingKappaAlgebra D m
    Subalgebra κ (L.geometricComponentRing D m) := by
  letI := L.geometricComponentRingKappaAlgebra D m
  exact equivFixedSubalgebra (L.componentTensorScalarAlgEquiv D m)

/-- Entire coordinate map sends invariant functions to invariant tensor coordinates, by the proved semilinear diagram. -/
theorem invariantComponent_coordinate_mem (m : ℕ)
    (f : L.invariantComponentAlgebra D m) :
    letI := L.geometricComponentRingKappaAlgebra D m
    L.splitComponentCoordinateMapKappa D m f.val ∈ L.invariantGeometricAlgebra D m := by
  letI := L.geometricComponentRingKappaAlgebra D m
  intro σ
  have h := congrArg (fun g => g f.val) (L.splitComponentCoordinateMapKappa_scalar D m σ)
  change (L.componentTensorScalarAlgEquiv D m σ)
    (L.splitComponentCoordinateMapKappa D m f.val) =
    L.splitComponentCoordinateMapKappa D m ((L.splitComponentScalarEquiv D m σ) f.val) at h
  rw [f.property σ] at h
  exact h

/-- κ-algebra map between CONSTRUCTED invariant algebras, retaining
all coordinate values and no finite-etale/descent certificate. -/
def invariantComponentCoordinateMap (m : ℕ) :
    letI := L.geometricComponentRingKappaAlgebra D m
    L.invariantComponentAlgebra D m →ₐ[κ] L.invariantGeometricAlgebra D m := by
  letI := L.geometricComponentRingKappaAlgebra D m
  exact {
    toFun f := ⟨L.splitComponentCoordinateMapKappa D m f.val,
      L.invariantComponent_coordinate_mem D m f⟩
    map_zero' := Subtype.ext (map_zero _)
    map_one' := Subtype.ext (map_one _)
    map_add' := fun f g => Subtype.ext (map_add _ f.val g.val)
    map_mul' := fun f g => Subtype.ext (map_mul _ f.val g.val)
    commutes' := fun k => Subtype.ext ((L.splitComponentCoordinateMapKappa D m).commutes k) }

/-- All invariant coordinate values are the same split-map values. -/
theorem invariantComponentCoordinateMap_apply (m : ℕ)
    (f : L.invariantComponentAlgebra D m) :
    letI := L.geometricComponentRingKappaAlgebra D m
    (L.invariantComponentCoordinateMap D m f).val =
      L.splitComponentCoordinateMapKappa D m f.val := rfl

/-- Entire constructed invariant coordinate map is injective. -/
theorem invariantComponentCoordinateMap_injective (m : ℕ) :
    letI := L.geometricComponentRingKappaAlgebra D m
    Function.Injective (L.invariantComponentCoordinateMap D m) := by
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  intro f g h
  apply Subtype.ext
  apply L.splitComponentCoordinateMap_injective D m
  exact congrArg Subtype.val h

/-- Fixing same normal field fixes every old class,
with the exact inverse convention of the retained component action. -/
theorem componentNormalFixing_classes (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (hσ : σ ∈ (L.componentNormalField D m).fixingSubgroup)
    (c : L.geometricComponents D m) : L.scalarComponentEquiv D m σ c = c := by
  letI := L.geometricGroupObject D m
  letI := L.galoisComponentAction D m
  obtain ⟨g, rfl⟩ := (L.componentClassesEquiv D m).surjective c
  have hi : σ.symm ∈ (L.componentNormalField D m).fixingSubgroup :=
    (L.componentNormalField D m).fixingSubgroup.inv_mem hσ
  have hg := L.componentNormalField_fixing D m σ.symm hi g
  change L.scalarComponentGroupEquiv D m σ g = g at hg
  rw [← scalarComponentGroupEquiv_classes, hg]

/-- Every invariant function coefficient is fixed by the normal-field
fixing subgroup, derived from whole finite component support. -/
theorem invariantComponent_coefficient_fixed (m : ℕ)
    (f : L.invariantComponentAlgebra D m)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (hσ : σ ∈ (L.componentNormalField D m).fixingSubgroup)
    (c : L.geometricComponents D m) : σ (f.val c) = f.val c := by
  have h := congrFun (f.property σ) c
  change σ (f.val (L.scalarComponentEquiv D m σ c)) = f.val c at h
  rw [componentNormalFixing_classes L D m σ hσ c] at h
  exact h

/-- Coefficient belongs to the fixed field. Equality of THIS
fixed field with the finite normal field remains a separate descent theorem. -/
theorem invariantComponent_coefficient_mem_fixedField (m : ℕ)
    (f : L.invariantComponentAlgebra D m) (c : L.geometricComponents D m) :
    f.val c ∈ IntermediateField.fixedField (L.componentNormalField D m).fixingSubgroup := by
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact L.invariantComponent_coefficient_fixed D m f σ hσ c

section Reflections
variable [IsAdicComplete (maximalIdeal A) A]

/-- Supported canonical reflections give invariant component functions,
with no whole-action triviality or generation premise. -/
def invariantReflectionFunction (m j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.invariantComponentAlgebra D m := by
  classical
  refine ⟨Pi.single (L.canonicalSourceReflectionClass D m j hj) 1, ?_⟩
  intro σ
  exact SemilinearFunctions.scalarEquiv_single σ _ _
    (L.scalarComponentEquiv_canonical D m j σ hj)

/-- The characteristic function retains its exact scalar values. -/
theorem invariantReflectionFunction_apply (m j : ℕ) (hj : j ∈ L.residualIndices D)
    (c : L.geometricComponents D m) :
    letI := Classical.decEq (L.geometricComponents D m)
    (L.invariantReflectionFunction D m j hj).val c =
      Pi.single (M := fun _ : L.geometricComponents D m => AlgebraicClosure κ)
        (L.canonicalSourceReflectionClass D m j hj) 1 c := rfl

/-- Entire invariant coordinate of a supported reflection function is precisely
its component idempotent in same tensor ring. -/
theorem invariantReflectionFunction_coordinate (m j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI := L.geometricComponentRingKappaAlgebra D m
    (L.invariantComponentCoordinateMap D m (L.invariantReflectionFunction D m j hj)).val =
      L.geometricComponentIdempotent D m (L.canonicalSourceReflectionClass D m j hj) := by
  classical
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI := L.geometricComponents_discrete D m
  exact FiniteComponentIdempotents.splitAlgebraMap_single _ _ _

/-- The whole canonical reflection idempotent is Galois-fixed in the ring. -/
theorem reflectionComponentIdempotent_invariant (m j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI := L.geometricComponentRingKappaAlgebra D m
    L.geometricComponentIdempotent D m (L.canonicalSourceReflectionClass D m j hj) ∈
      L.invariantGeometricAlgebra D m := by
  letI := L.geometricComponentRingKappaAlgebra D m
  rw [← invariantReflectionFunction_coordinate]
  exact (L.invariantComponentCoordinateMap D m (L.invariantReflectionFunction D m j hj)).property

end Reflections
end BasedLattice
end LocalDensityMass
