import LocalDensityMass.Foundations.GroupCentres.AffineDescendedCenterGroup
import LocalDensityMass.Foundations.GroupCentres.FullCenterEtalePoints

/-! Saturated subgroup dilatations at contracted full-family centers of
finite-type affine groups. The group input is genuine. No iteration, termination
or smoothening certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A]
variable (R : Type u) [CommRing R] [Algebra A R] [Algebra.FiniteType A R]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (affine (A := A) R)]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
local instance dilatationBaseCommRing : CommRing (FiberRing (A := A) R k) := Algebra.TensorProduct.instCommRing
namespace Dilatation
open NaiveOrthogonal
open NaiveOrthogonal.FlatGroup
/-- Integral equations of the contracted geometric center. -/
def integralIdeal : Ideal R :=
  (descendedIdeal (A := A) R k K).comap
    (Algebra.TensorProduct.includeRight : R →ₐ[A] FiberRing (A := A) R k).toRingHom

omit [IsDomain A] [IsDedekindDomain A] [Algebra.FiniteType A R] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Surjective residue scalars recover exactly the same contracted ideal. -/
theorem integralIdeal_map (hk : Function.Surjective (algebraMap A k)) :
    (integralIdeal (A := A) R k K).map
      (Algebra.TensorProduct.includeRight : R →ₐ[A] FiberRing (A := A) R k).toRingHom =
    descendedIdeal (A := A) R k K :=
  Ideal.map_comap_of_surjective _
    (Algebra.TensorProduct.includeRight_surjective R hk) _

omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Noetherianity supplies finite integral center generators. -/
theorem exists_generators : ∃ m : ℕ, ∃ g : Fin m → R,
    Ideal.span (Set.range g) = integralIdeal (A := A) R k K := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A _
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (integralIdeal (A := A) R k K))
  exact ⟨m, g, hg⟩

def generatorCount : ℕ := (exists_generators (A := A) R k K).choose

def generators : Fin (generatorCount (A := A) R k K) → R :=
  (exists_generators (A := A) R k K).choose_spec.choose

omit [Fintype k] [Algebra.IsAlgebraic k K] in
theorem generators_span : Ideal.span (Set.range (generators (A := A) R k K)) = integralIdeal (A := A) R k K :=
  (exists_generators (A := A) R k K).choose_spec.choose_spec

variable (hk : Function.Surjective (algebraMap A k)) (π : A)
variable (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A))
variable (T : Type u) [CommRing T] [Algebra A T]

/-- Literal reduction into the descended geometric subgroup, over every algebra. -/
def conditionPoints : Subgroup ((affine (A := A) T ⟶ affine (A := A) R)) := by
  letI := LiftableReduction.DilatationGroup.residueAlgebra hk π hker T
  letI := LiftableReduction.DilatationGroup.residueTower hk π hker T
  exact (Descended.points (A := A) R k K (T := LiftableReduction.DilatationGroup.Residue π T)).comap
    (AffineEtaleReduction.pointsMap (A := A) R (Ideal.Quotient.mkₐ A (Ideal.span ({algebraMap A T π} : Set T))))

omit [IsDomain A] [IsDedekindDomain A] [Algebra.FiniteType A R] in
/-- The residue subgroup condition is exactly divisibility of its integral equations. -/
theorem mem_conditionPoints (x : (affine (A := A) T ⟶ affine (A := A) R)) :
    x ∈ conditionPoints (A := A) R k K hk π hker T ↔
      ∀ r ∈ integralIdeal (A := A) R k K, algebraMap A T π ∣ (coordinates R x) r := by
  letI := LiftableReduction.DilatationGroup.residueAlgebra hk π hker T
  letI := LiftableReduction.DilatationGroup.residueTower hk π hker T
  let q := Ideal.Quotient.mkₐ A (Ideal.span ({algebraMap A T π} : Set T))
  change Descended.Condition (A := A) R k K (AffineEtaleReduction.pointsMap (A := A) R q x) ↔ _
  constructor
  · intro hx r hr
    have hz := hx (1 ⊗ₜ[A] r) hr
    rw [Descended.scalarPoint_includeRight] at hz
    change (coordinates R (affineMap q ≫ x)) r = 0 at hz
    rw [coordinates_comp] at hz
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  · intro hx z hz
    obtain ⟨r, rfl⟩ := Algebra.TensorProduct.includeRight_surjective R hk z
    change scalarPoint R k (AffineEtaleReduction.pointsMap (A := A) R q x) (1 ⊗ₜ[A] r) = 0
    rw [Descended.scalarPoint_includeRight]
    change (coordinates R (affineMap q ≫ x)) r = 0
    rw [coordinates_comp]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hx r hz))

/-- Derived finite generators retain precisely that geometric subgroup condition. -/
theorem condition_iff_generators (x : (affine (A := A) T ⟶ affine (A := A) R)) :
    x ∈ conditionPoints (A := A) R k K hk π hker T ↔
      AffineDilatation.CenterCondition A (R) π (generators (A := A) R k K) (coordinates R x) := by
  rw [mem_conditionPoints]
  constructor
  · intro hx j
    exact hx _ (generators_span (A := A) R k K ▸ Ideal.subset_span ⟨j, rfl⟩)
  · intro hx r hr
    let q := Ideal.Quotient.mkₐ A (Ideal.span ({algebraMap A T π} : Set T))
    have hz : integralIdeal (A := A) R k K ≤ RingHom.ker (q.comp (coordinates R x)) := by
      rw [← generators_span (A := A) R k K]
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hx j))
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hz hr))

/-- Literal saturated divided-generator coordinates, using the derived family. -/
abbrev Ring := AffineDilatation.Ring A F (R) π (generators (A := A) R k K)

variable {T} {U : Type u} [CommRing U] [Algebra A U]

def pointsMap (f : T →ₐ[A] U) : conditionPoints (A := A) R k K hk π hker T →*
    conditionPoints (A := A) R k K hk π hker U where
  toFun x := ⟨AffineEtaleReduction.pointsMap (A := A) R f x.val, by
    rw [mem_conditionPoints]
    have hx := (mem_conditionPoints (A := A) R k K hk π hker T x.val).mp x.property
    intro r hr
    obtain ⟨b, hb⟩ := hx r hr
    refine ⟨f b, ?_⟩
    change (coordinates R (affineMap f ≫ x.val)) r = algebraMap A U π * f b
    rw [coordinates_comp]
    change f ((coordinates R x.val) r) = algebraMap A U π * f b
    rw [← f.commutes π, ← map_mul]
    exact congrArg f hb⟩
  map_one' := Subtype.ext ((AffineEtaleReduction.pointsMap (A := A) R f).map_one)
  map_mul' x y := Subtype.ext ((AffineEtaleReduction.pointsMap (A := A) R f).map_mul x.val y.val)

/-- Exact saturated representation requires cancellation on the target. -/
def pointsEquiv [Module.IsTorsionFree A T] (hπ : π ≠ 0) :
    (Ring (A := A) R F k K π →ₐ[A] T) ≃ conditionPoints (A := A) R k K hk π hker T where
  toFun f := ⟨affineMap (f.comp (AffineDilatation.comparison A F _ π (generators (A := A) R k K))),
    (condition_iff_generators (A := A) R k K hk π hker T _).mpr
      (by simpa only [coordinates_affineMap] using AffineDilatation.centerCondition_of_factor A F _ π _ f)⟩
  invFun x := AffineDilatation.lift A F _ π (generators (A := A) R k K) (coordinates R x.val)
    ((condition_iff_generators (A := A) R k K hk π hker T _).mp x.property)
  left_inv f := by
    apply AffineDilatation.hom_ext A F R π (generators (A := A) R k K) hπ _ f
    exact (AffineDilatation.lift_comparison A F R π (generators (A := A) R k K) _ _).trans
      (coordinates_affineMap R _)
  right_inv x := by
    apply Subtype.ext
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap _) = coordinates R x.val
    rw [coordinates_affineMap]
    exact AffineDilatation.lift_comparison A F _ π _ (coordinates R x.val) _

/-- The exact flat-target comparison commutes with every algebra map. -/
theorem pointsEquiv_natural [Module.IsTorsionFree A T] [Module.IsTorsionFree A U]
    (hπ : π ≠ 0) (f : T →ₐ[A] U) (g : Ring (A := A) R F k K π →ₐ[A] T) :
    pointsEquiv (A := A) R F k K hk π hker hπ (f.comp g) =
      pointsMap (A := A) R k K hk π hker f (pointsEquiv (A := A) R F k K hk π hker hπ g) := by
  apply Subtype.ext
  apply (coordinatesEquiv R).injective
  change coordinates R (affineMap ((f.comp g).comp _)) =
    coordinates R (affineMap f ≫ affineMap (g.comp _))
  rw [coordinates_affineMap, coordinates_comp, coordinates_affineMap]
  rfl

section IntegralPoints
variable {O : Type u} [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]
variable (ρ : O →ₐ[A] K)

omit [IsDomain A] [IsDedekindDomain A] [Algebra.FiniteType A R] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Full-family evaluations annihilate the same integral preimage ideal. -/
theorem integral_equation_zero (x : affine (A := A) O ⟶ affine (A := A) R)
    {r : R} (hr : r ∈ integralIdeal (A := A) R k K) : ρ (coordinates R x r) = 0 := by
  have h : residueFiberMap (A := A) R k K (1 ⊗ₜ[A] r) ∈ ideal (A := A) R K := hr
  simp only [residueFiberMap, fiberMap, Algebra.TensorProduct.map_tmul, map_one,
    AlgHom.id_apply] at h
  have hz := (mem_ideal (A := A) R K _).mp h
    ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, ρ, x⟩
  simpa only [evaluation_tmul, Lift.reduce, coordinates_comp, AlgHom.comp_apply, one_mul]
    using hz

omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- A literal principal field-reduction kernel gives every required division. -/
theorem integral_centerCondition
    (hρ : RingHom.ker ρ.toRingHom = Ideal.span ({algebraMap A O π} : Set O))
    (x : affine (A := A) O ⟶ affine (A := A) R) :
    AffineDilatation.CenterCondition A R π (generators (A := A) R k K) (coordinates R x) := by
  intro j
  apply Ideal.mem_span_singleton.mp
  rw [← hρ]
  exact integral_equation_zero (A := A) R k K ρ x
    (generators_span (A := A) R k K ▸ Ideal.subset_span ⟨j, rfl⟩)

/-- The comparison preserves each integral lift uniquely. -/
def integralPointsEquiv [Module.IsTorsionFree A O] (hπ : π ≠ 0)
    (hρ : RingHom.ker ρ.toRingHom = Ideal.span ({algebraMap A O π} : Set O)) :
    (Ring (A := A) R F k K π →ₐ[A] O) ≃ (affine (A := A) O ⟶ affine (A := A) R) where
  toFun f := affineMap (f.comp (AffineDilatation.comparison A F R π (generators (A := A) R k K)))
  invFun x := AffineDilatation.lift A F R π (generators (A := A) R k K) (coordinates R x)
    (integral_centerCondition (A := A) R k K π ρ hρ x)
  left_inv f := by
    apply AffineDilatation.hom_ext A F R π (generators (A := A) R k K) hπ _ f
    exact (AffineDilatation.lift_comparison A F R π (generators (A := A) R k K) _ _).trans
      (coordinates_affineMap R _)
  right_inv x := by
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap _) = coordinates R x
    rw [coordinates_affineMap]
    exact AffineDilatation.lift_comparison A F R π (generators (A := A) R k K) _ _
end IntegralPoints

section WholeEtalePoints
open IsLocalRing
variable [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A]
variable {O : Type u} [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]
omit [Fintype k] in
/-- Local products assemble divisions, including zero/nonlocal targets. -/
theorem etale_centerCondition (hπ : Irreducible π)
    (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)
    (x : affine (A := A) O ⟶ affine (A := A) R) :
    letI : Algebra A (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower A k (AlgebraicClosure k) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
    AffineDilatation.CenterCondition A R π
      (generators (A := A) R k (AlgebraicClosure k)) (coordinates R x) := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
  have hz : algebraMap A (AlgebraicClosure k) π = 0 := by
    have h : algebraMap A k π = 0 := by
      change π ∈ RingHom.ker (algebraMap A k)
      rw [hk, hπ.maximalIdeal_eq]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap k (AlgebraicClosure k) (algebraMap A k π) = 0
    rw [h, map_zero]
  intro j
  apply (AffineDilatation.scalar_dvd_iff_pi
    (FiniteEtaleDecomposition.localProduct (A := A) (O := O)) π _).mpr
  intro i
  letI := (FiniteEtaleDecomposition.component_finiteEtale i).1
  letI := (FiniteEtaleDecomposition.component_finiteEtale i).2
  letI := FiniteEtaleDecomposition.component_local i
  let ρ : FiniteEtaleDecomposition.Component i →ₐ[A] AlgebraicClosure k :=
    LocalEtaleResidue.closureReduction (O := FiniteEtaleDecomposition.Component i) hk
  have hr := LocalEtaleResidue.reduction_kernel π hπ.maximalIdeal_eq hz ρ
  let q : O →ₐ[A] FiniteEtaleDecomposition.Component i := Ideal.Quotient.mkₐ A _
  have h := integral_centerCondition (A := A) R k (AlgebraicClosure k) π ρ hr
    (AffineEtaleReduction.pointsMap R q x)
  have he : coordinates R (AffineEtaleReduction.pointsMap R q x) = q.comp (coordinates R x) :=
    coordinates_comp R q x
  rw [he] at h
  exact h j

/-- Whole finite étale points are preserved by the literal generic step. -/
def etalePointsEquiv (hπ : Irreducible π)
    (hk : RingHom.ker (algebraMap A k) = maximalIdeal A) :
    letI : Algebra A (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower A k (AlgebraicClosure k) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
    (Ring (A := A) R F k (AlgebraicClosure k) π →ₐ[A] O) ≃
      (affine (A := A) O ⟶ affine (A := A) R) := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  exact {
    toFun := fun f => affineMap (f.comp (AffineDilatation.comparison A F R π
      (generators (A := A) R k (AlgebraicClosure k))))
    invFun := fun x => AffineDilatation.lift A F R π _ (coordinates R x)
      (etale_centerCondition (A := A) R k π hπ hk x)
    left_inv := fun f => by
      apply AffineDilatation.hom_ext A F R π _ hπ.ne_zero _ f
      exact (AffineDilatation.lift_comparison A F R π _ _ _).trans (coordinates_affineMap R _)
    right_inv := fun x => by
      apply (coordinatesEquiv R).injective
      change coordinates R (affineMap _) = coordinates R x
      rw [coordinates_affineMap]
      exact AffineDilatation.lift_comparison A F R π _ _ _ }

omit [Fintype k] in
/-- The exact whole point comparison commutes with every finite étale target map. -/
theorem etalePointsEquiv_natural {U : Type u} [CommRing U] [Algebra A U]
    [Module.Finite A U] [Algebra.Etale A U] (hπ : Irreducible π)
    (hk : RingHom.ker (algebraMap A k) = maximalIdeal A) (φ : O →ₐ[A] U) :
    letI : Algebra A (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower A k (AlgebraicClosure k) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
    ∀ f : Ring (A := A) R F k (AlgebraicClosure k) π →ₐ[A] O,
    etalePointsEquiv (A := A) R F k π hπ hk (φ.comp f) =
      AffineEtaleReduction.pointsMap R φ (etalePointsEquiv (A := A) R F k π hπ hk f) := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
  intro f
  change affineMap ((φ.comp f).comp _) = affineMap φ ≫ affineMap (f.comp _)
  rw [← affineMap_comp]
  rfl
end WholeEtalePoints

attribute [local instance] Over.cartesianMonoidalCategory
open CartesianMonoidalCategory MonoidalCategory Limits

/-- Spec of the existing finite-generator saturated ring. -/
def projection : Spec (CommRingCat.of (Ring (A := A) R F k K π)) ⟶ Base (A := A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Ring (A := A) R F k K π)))

omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Coordinate flatness derives flatness of the literal structure morphism. -/
theorem projection_flat : Flat (projection (A := A) R F k K π) := by
  apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

omit [IsFractionRing A F] in
omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- The internally derived finite family gives finite type. -/
theorem projection_locallyOfFiniteType : LocallyOfFiniteType (projection (A := A) R F k K π) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

omit [IsFractionRing A F] in
omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- The affine structure morphism is quasi-compact. -/
theorem projection_quasiCompact : QuasiCompact (projection (A := A) R F k K π) := by
  change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap A (Ring (A := A) R F k K π))))
  infer_instance

/-- Existing generic tensor maps, in the finite-coordinate universe. -/
def genericRingEquiv (hπ : π ≠ 0) :
    R ⊗[A] F ≃+* Ring (A := A) R F k K π ⊗[A] F := by
  letI : CommRing (Ring (A := A) R F k K π) := Ideal.Quotient.commRing _
  letI : CommRing (Ring (A := A) R F k K π ⊗[A] F) := Algebra.TensorProduct.instCommRing
  letI : CommRing (F ⊗[A] Ring (A := A) R F k K π) := Algebra.TensorProduct.instCommRing
  let left : R ⊗[A] F ≃+* F ⊗[A] R :=
    (Algebra.TensorProduct.comm A (R) F).toRingEquiv
  let middle : F ⊗[A] R ≃+* F ⊗[A] Ring (A := A) R F k K π :=
    (AffineDilatation.genericFiberEquiv A F (R) π
      (generators (A := A) R k K) hπ).symm.toRingEquiv
  let right : F ⊗[A] Ring (A := A) R F k K π ≃+* Ring (A := A) R F k K π ⊗[A] F :=
    (Algebra.TensorProduct.comm A F (Ring (A := A) R F k K π)).toRingEquiv
  exact left.trans (middle.trans right)

omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- The generic isomorphism is the literal comparison on pure coordinates. -/
@[simp] theorem genericRingEquiv_tmul (hπ : π ≠ 0) (r : R) (f : F) :
    genericRingEquiv (A := A) R F k K π hπ (r ⊗ₜ[A] f) =
      AffineDilatation.comparison A F (R) π (generators (A := A) R k K) r ⊗ₜ[A] f := rfl

/-- Generic Spec comparison, without changing finite generator coordinates. -/
def genericSchemeIso (hπ : π ≠ 0) :
    Limits.pullback (projection (A := A) R F k K π) (Spec.map (CommRingCat.ofHom (algebraMap A F))) ≅
    Limits.pullback ((affine (A := A) R).hom) (Spec.map (CommRingCat.ofHom (algebraMap A F))) := by
  letI : CommRing (Ring (A := A) R F k K π) := Ideal.Quotient.commRing _
  letI : CommRing (Ring (A := A) R F k K π ⊗[A] F) := Algebra.TensorProduct.instCommRing
  let e : CommRingCat.of (R ⊗[A] F) ≅ CommRingCat.of (Ring (A := A) R F k K π ⊗[A] F) :=
    (genericRingEquiv (A := A) R F k K π hπ).toCommRingCatIso
  exact pullbackSpecIso A (Ring (A := A) R F k K π) F ≪≫
    Scheme.Spec.mapIso e.op ≪≫ (pullbackSpecIso A (R) F).symm

/-- Flatness, not a group-center model certificate. -/
def testObject : LiftableReduction.DilatationGroup.FlatTest (A := A) :=
  ⟨Over.mk (projection (A := A) R F k K π),
    projection_flat (A := A) R F k K π⟩

attribute [local instance] LiftableReduction.DilatationGroup.flatSections

/-- The center divisibility subgroups on flat test schemes. -/
def pointPresheaf : (LiftableReduction.DilatationGroup.FlatTest (A := A))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (conditionPoints (A := A) R k K hk π hker (globalRing X.unop.obj))
  map f := GrpCat.ofHom (pointsMap (A := A) R k K hk π hker (globalPullback f.unop.hom))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap _ ≫ _) = coordinates R _
    rw [coordinates_comp]
    ext c
    simp [globalPullback] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap _ ≫ _) = coordinates R (affineMap _ ≫ affineMap _ ≫ _)
    rw [coordinates_comp, coordinates_comp, coordinates_comp]
    ext c
    simp [globalPullback] <;> rfl

/-- Exact saturated coordinates and global cancellation derive representation. -/
def schemeRepresented (hπ : π ≠ 0) :
    (pointPresheaf (A := A) R k K hk π hker ⋙ forget GrpCat).RepresentableBy
      (testObject (A := A) R F k K π) where
  homEquiv {X} := ((ObjectProperty.fullyFaithfulι (LiftableReduction.DilatationGroup.flatTest (A := A))).homEquiv).trans
    ((affineOverHomEquiv (Ring (A := A) R F k K π) X.obj).trans
      (pointsEquiv (A := A) R F k K hk π hker hπ))
  homEquiv_comp {X Y} f g := by
    apply Subtype.ext
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap _) = coordinates R
      (affineMap (globalPullback f.hom) ≫ affineMap _)
    rw [coordinates_affineMap, coordinates_comp, coordinates_affineMap]
    change (affineOverHomEquiv (Ring (A := A) R F k K π) _ (f.hom ≫ g.hom)).comp _ =
      (globalPullback f.hom).comp
        ((affineOverHomEquiv (Ring (A := A) R F k K π) _ g.hom).comp _)
    exact (congrArg (fun φ : Ring (A := A) R F k K π →ₐ[A] globalRing X.obj =>
      φ.comp (AffineDilatation.comparison A F R π (generators (A := A) R k K)))
        (affineOverHomEquiv_comp (Ring (A := A) R F k K π) f.hom g.hom)).trans (by rfl)

/-- Group diagrams on the dilatation in the flat test category. -/
def testGroupObject (hπ : π ≠ 0) : GrpObj (testObject (A := A) R F k K π) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf (A := A) R k K hk π hker)
    (schemeRepresented (A := A) R F k K hk π hker hπ)

/-- Monoidal inclusion gives the genuine affine dilatation group over Spec A. -/
def groupObject (hπ : π ≠ 0) :
    GrpObj (Over.mk (projection (A := A) R F k K π)) := by
  letI := testGroupObject (A := A) R F k K hk π hker hπ
  exact Functor.grpObjObj (F := (LiftableReduction.DilatationGroup.flatTest (A := A)).ι) (G := testObject (A := A) R F k K π)

open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-- The flat-test point law is the center-divisibility subgroup law. -/
def testPointsMulEquiv (hπ : π ≠ 0) (X : LiftableReduction.DilatationGroup.FlatTest (A := A)) :
    letI := testGroupObject (A := A) R F k K hk π hker hπ
    (X ⟶ testObject (A := A) R F k K π) ≃*
      conditionPoints (A := A) R k K hk π hker (globalRing X.obj) := by
  letI := testGroupObject (A := A) R F k K hk π hker hπ
  exact
    { toEquiv := (schemeRepresented (A := A) R F k K hk π hker hπ).homEquiv
      map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf (A := A) R k K hk π hker)
        (schemeRepresented (A := A) R F k K hk π hker hπ)).hom.app (op X)).hom.map_mul }

def pointsMulEquiv (hπ : π ≠ 0) (X : LiftableReduction.DilatationGroup.FlatTest (A := A)) :
    letI := groupObject (A := A) R F k K hk π hker hπ
    (X.obj ⟶ Over.mk (projection (A := A) R F k K π)) ≃*
      conditionPoints (A := A) R k K hk π hker (globalRing X.obj) := by
  letI := testGroupObject (A := A) R F k K hk π hker hπ
  letI := groupObject (A := A) R F k K hk π hker hπ
  exact (Functor.FullyFaithful.homMulEquiv
    (F := (LiftableReduction.DilatationGroup.flatTest (A := A)).ι) (ObjectProperty.fullyFaithfulι (LiftableReduction.DilatationGroup.flatTest (A := A)))
    (X := X) (M := testObject (A := A) R F k K π)).symm.trans
      (testPointsMulEquiv (A := A) R F k K hk π hker hπ X)


end Dilatation
end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
  (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
  (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
  (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
attribute [local instance] Over.cartesianMonoidalCategory
local instance secondBaseCommRing : CommRing (Ring H F k K π) := Ideal.Quotient.commRing _

/-- The first saturated algebra supplies a second subgroup step. -/
def secondGroupObject :
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
    GrpObj (AffineEtaleReduction.affine (A := A)
      (AffineEtaleReduction.Dilatation.Ring (A := A) (Ring H F k K π) F k K π)) := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
    groupObject H F k K hk π hker hπ
  exact AffineEtaleReduction.Dilatation.groupObject (A := A) (Ring H F k K π) F k K hk π hker hπ



end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal.FlatGroup.EtaleReduction
open IsLocalRing
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}

/-- Reduction and the first group derive the second step. -/
def geometricSecondCenterDilatationGroup (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    letI := Over.cartesianMonoidalCategory (Spec (.of A))
    letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
      Ideal.Quotient.commRing _
    letI : GrpObj (AffineEtaleReduction.affine (A := A)
      (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
        L.geometricFullCenterDilatationGroup D
    GrpObj (AffineEtaleReduction.affine (A := A)
      (AffineEtaleReduction.Dilatation.Ring (A := A)
        (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) F κ (AlgebraicClosure κ)
        D.uniformizer)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  letI := Over.cartesianMonoidalCategory (Spec (.of A))
  letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
    Ideal.Quotient.commRing _
  letI : GrpObj (AffineEtaleReduction.affine (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
      L.geometricFullCenterDilatationGroup D
  exact AffineEtaleReduction.Dilatation.groupObject (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) F κ (AlgebraicClosure κ)
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
end LocalDensityMass.BasedLattice
