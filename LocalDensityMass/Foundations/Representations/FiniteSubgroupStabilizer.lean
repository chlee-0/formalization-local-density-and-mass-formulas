import LocalDensityMass.Foundations.HopfAlgebras.AffineFiniteCoalgebraCore
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroupFactor

/-! Finite coordinate subspaces detecting the entire defining ideal of an
closed affine subgroup. All receiving algebras, including nonreduced
ones, are retained. No invariant-vector or quotient certificate is received. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteSubgroupStabilizer
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k R S : Type u} [Field k] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]
  [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
  (φ : R →ₐ[k] S) [IsMonHom (affineMap φ)]

/-- Whole unit compatibility of the subgroup coordinates. -/
theorem counit_square : (counit (A := k) S).comp φ = counit (A := k) R :=
  AffineGroupMorphismCoordinates.counit φ

/-- Whole coproduct compatibility, detected on the universal pair, not field points. -/
theorem delta_square : (comultiplication (A := k) S).comp φ =
    (Algebra.TensorProduct.map φ φ).comp (comultiplication (A := k) R) :=
  AffineGroupMorphismCoordinates.comultiplication φ

variable [Algebra.FiniteType k R]
/-- The entire defining ideal, without reduction. -/
def ideal : Ideal R := RingHom.ker φ.toRingHom

omit [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)] [IsMonHom (affineMap φ)] in
/-- Finite generation of the whole defining ideal. -/
theorem ideal_finite : (ideal φ).FG := by
  letI := Algebra.FiniteType.isNoetherianRing k R
  exact IsNoetherian.noetherian _
def generators : Finset R := Classical.choose (ideal_finite φ)
omit [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)] [IsMonHom (affineMap φ)] in
theorem generators_span : Ideal.span (generators φ : Set R) = ideal φ :=
  Classical.choose_spec (ideal_finite φ)
omit [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)] [IsMonHom (affineMap φ)] in
theorem generator_mem (r : R) (hr : r ∈ generators φ) : r ∈ ideal φ := by
  rw [← generators_span]
  exact Ideal.subset_span hr

/-- Finite ambient coaction space, containing the entire chosen ideal family. -/
abbrev carrier := AffineFiniteCoalgebraCore.carrier (k := k) R (generators φ)
local instance carrierFinite : Module.Finite k (carrier φ) :=
  FiniteCoordinateSubcomodule.carrier_finite _ _

omit [GrpObj (affine (A := k) S)] [IsMonHom (affineMap φ)] in
theorem generator_mem_carrier (r : R) (hr : r ∈ generators φ) : r ∈ carrier φ :=
  FiniteCoordinateSubcomodule.generator_mem _ _ (AffineFiniteCoordinate.epsilon (k := k) R)
    (AffineFiniteCoordinate.epsilon_delta (k := k) R) r hr

/-- Ideal intersection with the same finite ambient coordinate space. -/
def restriction : carrier φ →ₗ[k] S := φ.toLinearMap.comp (carrier φ).subtype
def idealSpace : Submodule k (carrier φ) := LinearMap.ker (restriction φ)
local instance idealSpaceFinite : Module.Finite k (idealSpace φ) := inferInstance

/-- Entire coaction retained on the finite carrier. -/
def coaction : carrier φ →ₗ[k] carrier φ ⊗[k] R :=
  AffineFiniteCoalgebraCore.coaction (k := k) R (generators φ)
omit [GrpObj (affine (A := k) S)] [IsMonHom (affineMap φ)] in
theorem coaction_spec (v : carrier φ) :
    TensorProduct.map (carrier φ).subtype LinearMap.id (coaction φ v) =
      comultiplication (A := k) R v.val :=
  FiniteCoordinateSubcomodule.coaction_spec _ _ _ v

variable {T : Type u} [CommRing T] [Algebra k T]
/-- Right translate restricted to the entire closed subgroup, over T. -/
def translated (f : R →ₐ[k] T) : R →ₐ[k] S ⊗[k] T :=
  (Algebra.TensorProduct.map φ f).comp (comultiplication (A := k) R)

omit [Algebra.FiniteType k R] in
/-- Counit contraction recovers every receiving coefficient. -/
theorem translated_counit (f : R →ₐ[k] T) (r : R) :
    Algebra.TensorProduct.productMap ((Algebra.ofId k T).comp (counit (A := k) S))
      (AlgHom.id k T) (translated φ f r) = f r := by
  have he (z : R ⊗[k] R) :
      Algebra.TensorProduct.productMap ((Algebra.ofId k T).comp (counit (A := k) S))
        (AlgHom.id k T) (Algebra.TensorProduct.map φ f z) =
      f (FiniteCoordinateSubcomodule.slice (AffineFiniteCoordinate.epsilon (k := k) R)
        (TensorProduct.comm k R R z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      have hc := congrArg (fun g : R →ₐ[k] k => g x) (counit_square φ)
      simpa [FiniteCoordinateSubcomodule.slice_tmul,AffineFiniteCoordinate.epsilon,
        Algebra.smul_def,map_mul,AlgHom.commutes] using congrArg (fun a : k => algebraMap k T a * f y) hc
  exact (he _).trans (congrArg f (AffineFiniteCoordinate.epsilon_left_delta (k := k) R r))

omit [Algebra.FiniteType k R] in
/-- Subgroup-valued coefficients kill every right-translated ideal element. -/
theorem translated_zero (hφ : Function.Surjective φ) (f : R →ₐ[k] T)
    (hf : ideal φ ≤ RingHom.ker f.toRingHom) (r : R) (hr : r ∈ ideal φ) :
    translated φ f r = 0 := by
  let τ := AlgHom.liftOfSurjective φ hφ f hf
  have hτ : τ.comp φ = f := AlgHom.liftOfSurjective_comp φ hφ f hf
  have hc := congrArg (fun g : R →ₐ[k] S ⊗[k] S => g r) (delta_square φ)
  have h0 : φ r = 0 := hr
  change comultiplication (A := k) S (φ r) =
    Algebra.TensorProduct.map φ φ (comultiplication (A := k) R r) at hc
  rw [h0,map_zero] at hc
  have hm : (Algebra.TensorProduct.map (AlgHom.id k S) τ).comp
      (Algebra.TensorProduct.map φ φ) = Algebra.TensorProduct.map φ f := by
    rw [← Algebra.TensorProduct.map_comp,AlgHom.id_comp,hτ]
  have he := congrArg (Algebra.TensorProduct.map (AlgHom.id k S) τ) hc
  rw [map_zero,← AlgHom.comp_apply,hm] at he
  exact he.symm

/-- Exact finite-subspace criterion for the whole defining ideal on every algebra. -/
theorem finite_stabilizer_iff (hφ : Function.Surjective φ) (f : R →ₐ[k] T) :
    (∀ w : idealSpace φ, translated φ f w.val.val = 0) ↔
      ideal φ ≤ RingHom.ker f.toRingHom := by
  constructor
  · intro hw
    rw [← generators_span]
    apply Ideal.span_le.mpr
    intro r hr
    let v : carrier φ := ⟨r,generator_mem_carrier φ r hr⟩
    let w : idealSpace φ := ⟨v,generator_mem φ r hr⟩
    have h := congrArg (Algebra.TensorProduct.productMap
      ((Algebra.ofId k T).comp (counit (A := k) S)) (AlgHom.id k T)) (hw w)
    rw [translated_counit,map_zero] at h
    exact h
  · intro hf w
    exact translated_zero φ hφ f hf w.val.val w.property
end LocalDensityMass.FiniteSubgroupStabilizer
