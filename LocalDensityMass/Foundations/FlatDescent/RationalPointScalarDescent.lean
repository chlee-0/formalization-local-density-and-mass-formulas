import LocalDensityMass.Foundations.FlatDescent.RationalScalarHomDescentCore
import LocalDensityMass.Geometry.Kernel.IdentityComponent.LangFieldTestsCore
import LocalDensityMass.Foundations.FiniteGroups.SemilinearPointFamiliesCore
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentClassFieldEquivalence
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteFunctionGroupReflectionCore

/-! Whole affine field points descend from their base-coefficients.
Field fixedness, faithful scalars and true group point extension retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.RationalPointScalar
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K B : Type u} [Field k] [Field K] [Algebra k K] [CommRing B] [Algebra k B]
local instance descentRight : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra

/-- Terminal point of an arbitrary field algebra homomorphism. -/
def fieldPoint (φ : B →ₐ[k] k) : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) B) :=
  (ComponentAffine.sameFieldTestIso (k := k)).inv ≫ AffineEtaleReduction.affineMap φ

/-- Every algebra coefficient is retained by the terminal point. -/
theorem fieldPoint_coordinates (φ : B →ₐ[k] k) : ComponentAffine.fieldPointCoordinates (fieldPoint φ) = φ := by
  rw [← ComponentAffine.sameFieldTest_coordinates]
  change AffineEtaleReduction.coordinates B
    ((ComponentAffine.sameFieldTestIso (k := k)).hom ≫ ((ComponentAffine.sameFieldTestIso (k := k)).inv ≫ _)) = _
  rw [Iso.hom_inv_id_assoc, AffineEtaleReduction.coordinates_affineMap]



variable [GrpObj (AffineEtaleReduction.affine (A := k) B)]
local instance descentTensorGroup : GrpObj (AffineEtaleReduction.affine (A := K) (B ⊗[k] K)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) B K

/-- Entire coordinates of the point extension. -/
theorem extendPoint_baseCoordinates (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) B)) :
    baseCoordinates (ComponentClassField.extendPoint (K := K) p) =
      (Algebra.ofId k K).comp (ComponentAffine.fieldPointCoordinates p) := by
  apply AlgHom.ext
  intro b
  have h : CommRingCat.ofHom (baseCoordinates (ComponentClassField.extendPoint (K := K) p)).toRingHom =
      CommRingCat.ofHom ((algebraMap k K).comp (ComponentAffine.fieldPointCoordinates p).toRingHom) := by
    apply Spec.map_injective
    change Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] K) ≫
      CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates (ComponentClassField.extendPoint (K := K) p)).toRingHom) =
      Spec.map (CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates p).toRingHom ≫ CommRingCat.ofHom (algebraMap k K))
    rw [Spec.map_comp, Spec.map_comp, ComponentAffine.fieldPointCoordinates_spec, ComponentAffine.fieldPointCoordinates_spec]
    exact ComponentClassField.extendPoint_fst p
  exact congrArg (fun g : CommRingCat.of B ⟶ CommRingCat.of K => g b) h

/-- Point extension retains every base and field coefficient. -/
theorem extendPoint_tmul (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) B)) (b : B) (a : K) :
    ComponentAffine.fieldPointCoordinates (ComponentClassField.extendPoint (K := K) p) (b ⊗ₜ[k] a) =
      a * algebraMap k K (ComponentAffine.fieldPointCoordinates p b) := by
  rw [tensorPoint_tmul, extendPoint_baseCoordinates]
  rfl

/-- Faithful field scalars detect whole points. -/
theorem extendPoint_injective : Function.Injective (ComponentClassField.extendPoint (k := k) (K := K) (R := B)) := by
  intro p q h
  apply SemilinearPointFamily.points_ext
  intro b
  apply (algebraMap k K).injective
  have hv := congrArg (fun r => baseCoordinates r b) h
  change baseCoordinates (ComponentClassField.extendPoint (k := k) (K := K) p) b =
    baseCoordinates (ComponentClassField.extendPoint (k := k) (K := K) q) b at hv
  rw [extendPoint_baseCoordinates, extendPoint_baseCoordinates] at hv
  exact hv

variable [PerfectField k] [IsAlgClosed K] [Algebra.IsAlgebraic k K]





/-- Fixed coefficients construct a whole base-field point preimage. -/
theorem fixed_coefficients_point_exists
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (B ⊗[k] K)))
    (h : ∀ (b : B) (σ : K ≃ₐ[k] K), σ (baseCoordinates q b) = baseCoordinates q b) :
    ∃ p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) B),
      ComponentClassField.extendPoint (K := K) p = q := by
  refine ⟨fieldPoint (descendHom (baseCoordinates q) h), ?_⟩
  apply SemilinearPointFamily.points_ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a => rw [extendPoint_tmul, fieldPoint_coordinates, descendHom_coordinates, tensorPoint_tmul]

end LocalDensityMass.RationalPointScalar
