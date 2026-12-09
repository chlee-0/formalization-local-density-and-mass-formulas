import LocalDensityMass.Foundations.FlatDescent.FlatClosure
import Mathlib.RingTheory.Etale.Basic

/-! Saturated affine dilatation coordinates. The equations π X_j = g_j are
followed by the literal torsion-free closure; smoothening is not assumed. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineDilatation
variable (A : Type*) [CommRing A]
variable (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
variable (R : Type*) [CommRing R] [Algebra A R]
variable (π : A) {σ : Type*} (g : σ → R)

def equation (j : σ) : MvPolynomial σ R :=
  MvPolynomial.C (algebraMap A R π) * MvPolynomial.X j - MvPolynomial.C (g j)
def ideal : Ideal (MvPolynomial σ R) := Ideal.span (Set.range (equation A R π g))
abbrev Presentation := MvPolynomial σ R ⧸ ideal A R π g

def quotient : MvPolynomial σ R →ₐ[A] Presentation A R π g :=
  Ideal.Quotient.mkₐ A (ideal A R π g)
def baseMap : R →ₐ[A] Presentation A R π g :=
  (quotient A R π g).comp (IsScalarTower.toAlgHom A R (MvPolynomial σ R))
def generator (j : σ) : Presentation A R π g :=
  quotient A R π g (MvPolynomial.X j)

/-- Literal defining equation, before saturation. -/
theorem generator_relation (j : σ) :
    algebraMap A (Presentation A R π g) π * generator A R π g j = baseMap A R π g (g j) := by
  have h : quotient A R π g (equation A R π g j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  have hc : quotient A R π g (MvPolynomial.C (algebraMap A R π)) =
      algebraMap A (Presentation A R π g) π := (quotient A R π g).commutes π
  have hh := (show quotient A R π g (MvPolynomial.C (algebraMap A R π)) *
      quotient A R π g (MvPolynomial.X j) = quotient A R π g (MvPolynomial.C (g j)) from
    by simpa only [equation, map_sub, map_mul, sub_eq_zero] using h)
  rw [hc] at hh
  exact hh

variable {T : Type*} [CommRing T] [Algebra A T]

/-- Coordinates and equations construct an algebra map. -/
def presentationLift (f : R →ₐ[A] T) (t : σ → T)
    (ht : ∀ j, algebraMap A T π * t j = f (g j)) : Presentation A R π g →ₐ[A] T :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aevalTower f t) (by
    have h : ideal A R π g ≤ RingHom.ker (MvPolynomial.aevalTower f t) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      simpa [equation, sub_eq_zero] using ht j
    exact fun _ hx => h hx)

@[simp] theorem presentationLift_baseMap (f : R →ₐ[A] T) (t : σ → T)
    (ht : ∀ j, algebraMap A T π * t j = f (g j)) :
    (presentationLift A R π g f t ht).comp (baseMap A R π g) = f := by
  ext r
  change MvPolynomial.aevalTower f t (MvPolynomial.C r) = f r
  exact MvPolynomial.aevalTower_C f t r

@[simp] theorem presentationLift_generator (f : R →ₐ[A] T) (t : σ → T)
    (ht : ∀ j, algebraMap A T π * t j = f (g j)) (j : σ) :
    presentationLift A R π g f t ht (generator A R π g j) = t j := by
  change MvPolynomial.aevalTower f t (MvPolynomial.X j) = t j
  exact MvPolynomial.aevalTower_X f t j

/-- Coefficients and divided generators determine every presentation map. -/
theorem presentation_hom_ext (f h : Presentation A R π g →ₐ[A] T)
    (hb : f.comp (baseMap A R π g) = h.comp (baseMap A R π g))
    (hv : ∀ j, f (generator A R π g j) = h (generator A R π g j)) : f = h := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext'
  · exact hb
  · exact hv

variable [IsDomain A]

/-- The saturated ring, not the raw equation quotient. -/
abbrev Ring := FlatClosure.Ring A F (Presentation A R π g)
def saturation : Presentation A R π g →ₐ[A] Ring A F R π g :=
  FlatClosure.quotientMap A F _
def comparison : R →ₐ[A] Ring A F R π g :=
  (saturation A F R π g).comp (baseMap A R π g)
def coordinate (j : σ) : Ring A F R π g := saturation A F R π g (generator A R π g j)

omit [IsDomain A] [IsFractionRing A F] in
theorem coordinate_relation (j : σ) :
    algebraMap A (Ring A F R π g) π * coordinate A F R π g j =
      comparison A F R π g (g j) := by
  have h := congrArg (saturation A F R π g) (generator_relation A R π g j)
  simpa [coordinate, comparison] using h

instance isTorsionFree : Module.IsTorsionFree A (Ring A F R π g) := inferInstance
instance flat [IsDedekindDomain A] : Module.Flat A (Ring A F R π g) := inferInstance

/-- Only finite coordinates and base finite type are required. -/
instance finiteType [Finite σ] [Algebra.FiniteType A R] :
    Algebra.FiniteType A (Ring A F R π g) := by
  letI : Algebra.FiniteType A (MvPolynomial σ R) := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType A R) inferInstance
  infer_instance

/-- Affine special-fiber factorization is literal divisibility of center generators. -/
def CenterCondition (f : R →ₐ[A] T) : Prop :=
  ∀ j, algebraMap A T π ∣ f (g j)

/-- The closed center in the special fiber, with no supplied ideal. -/
def centerIdeal : Ideal R :=
  Ideal.span (Set.range g) ⊔ Ideal.span ({algebraMap A R π} : Set R)

omit [IsDomain A] in
/-- The divisibility condition is exactly annihilation of the center after
literal reduction modulo π; it is not a proxy for a geometric certificate. -/
theorem centerCondition_iff_specialFiber (f : R →ₐ[A] T) :
    CenterCondition A R π g f ↔ centerIdeal A R π g ≤
      RingHom.ker ((Ideal.Quotient.mk (Ideal.span ({algebraMap A T π} : Set T))).comp
        f.toRingHom) := by
  rw [centerIdeal, sup_le_iff, Ideal.span_le, Ideal.span_le]
  constructor
  · intro hf
    constructor
    · rintro _ ⟨j, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hf j))
    · rintro _ rfl
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      simpa using Ideal.mem_span_singleton_self (algebraMap A T π)
  · rintro ⟨hf, _⟩ j
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hf ⟨j, rfl⟩))

variable [Module.IsTorsionFree A T]

/-- Divisibility supplies coordinates, then torsion-free closure gives
a dilatation factor. No factorization certificate is supplied. -/
def lift (f : R →ₐ[A] T) (hf : CenterCondition A R π g f) : Ring A F R π g →ₐ[A] T :=
  FlatClosure.lift A F _ (presentationLift A R π g f
    (fun j => (hf j).choose) (fun j => (hf j).choose_spec.symm))

@[simp] theorem lift_comparison (f : R →ₐ[A] T) (hf : CenterCondition A R π g f) :
    (lift A F R π g f hf).comp (comparison A F R π g) = f := by
  rw [comparison, ← AlgHom.comp_assoc]
  change ((FlatClosure.lift A F _ _).comp (FlatClosure.quotientMap A F _)).comp _ = _
  rw [FlatClosure.lift_quotientMap, presentationLift_baseMap]

omit [IsFractionRing A F] in
/-- Cancellation of π on a flat/torsion-free target makes the factor unique. -/
theorem hom_ext (hπ : π ≠ 0) (f h : Ring A F R π g →ₐ[A] T)
    (hb : f.comp (comparison A F R π g) = h.comp (comparison A F R π g)) : f = h := by
  have he : f.comp (saturation A F R π g) = h.comp (saturation A F R π g) := by
    apply presentation_hom_ext
    · exact hb
    · intro j
      change f (coordinate A F R π g j) = h (coordinate A F R π g j)
      apply (smul_right_injective T hπ)
      simp only [Algebra.smul_def]
      calc
        algebraMap A T π * f (coordinate A F R π g j) = f (comparison A F R π g (g j)) := by
          rw [← f.commutes π, ← map_mul, coordinate_relation]
        _ = h (comparison A F R π g (g j)) := AlgHom.congr_fun hb (g j)
        _ = algebraMap A T π * h (coordinate A F R π g j) := by
          rw [← h.commutes π, ← map_mul, coordinate_relation]
  ext c
  obtain ⟨r, rfl⟩ := FlatClosure.quotientMap_surjective A F (Presentation A R π g) c
  exact AlgHom.congr_fun he r

/-- Literal unique flat-target universal property. -/
theorem existsUnique_lift (hπ : π ≠ 0) (f : R →ₐ[A] T) (hf : CenterCondition A R π g f) :
    ∃! h : Ring A F R π g →ₐ[A] T, h.comp (comparison A F R π g) = f :=
  ⟨lift A F R π g f hf, lift_comparison A F R π g f hf,
    fun h hh => hom_ext A F R π g hπ h _ (hh.trans (lift_comparison A F R π g f hf).symm)⟩

omit [Module.IsTorsionFree A T] [IsDomain A] [IsFractionRing A F] in
/-- Every factor supplies the center condition, so the property is exact. -/
theorem centerCondition_of_factor (f : Ring A F R π g →ₐ[A] T) :
    CenterCondition A R π g (f.comp (comparison A F R π g)) := by
  intro j
  refine ⟨f (coordinate A F R π g j), ?_⟩
  have h := congrArg f (coordinate_relation A F R π g j)
  simpa using h.symm

/-- Natural exact representation on torsion-free targets. -/
def represented (hπ : π ≠ 0) : (Ring A F R π g →ₐ[A] T) ≃
    {f : R →ₐ[A] T // CenterCondition A R π g f} where
  toFun h := ⟨h.comp (comparison A F R π g), centerCondition_of_factor A F R π g h⟩
  invFun f := lift A F R π g f.val f.property
  left_inv _ := hom_ext A F R π g hπ _ _ (lift_comparison A F R π g _ _)
  right_inv _ := Subtype.ext (lift_comparison A F R π g _ _)

omit [Module.IsTorsionFree A T] [IsDomain A] in
/-- The center condition is preserved by every base-algebra homomorphism. -/
theorem centerCondition_map {U : Type*} [CommRing U] [Algebra A U]
    (f : R →ₐ[A] T) (hf : CenterCondition A R π g f) (φ : T →ₐ[A] U) :
    CenterCondition A R π g (φ.comp f) := by
  intro j
  obtain ⟨t, ht⟩ := hf j
  refine ⟨φ t, ?_⟩
  simpa using congrArg φ ht

/-- The unique factor commutes with all maps of torsion-free algebras. -/
theorem lift_natural (hπ : π ≠ 0) {U : Type*} [CommRing U] [Algebra A U]
    [Module.IsTorsionFree A U] (f : R →ₐ[A] T) (hf : CenterCondition A R π g f)
    (φ : T →ₐ[A] U) :
    lift A F R π g (φ.comp f) (centerCondition_map A R π g f hf φ) =
      φ.comp (lift A F R π g f hf) := by
  apply hom_ext A F R π g hπ
  rw [lift_comparison, AlgHom.comp_assoc, lift_comparison]

omit [Module.IsTorsionFree A T] in
/-- In particular every flat target has the literal unique factorization. -/
theorem existsUnique_lift_of_flat (hπ : π ≠ 0) [Module.Flat A T]
    (f : R →ₐ[A] T) (hf : CenterCondition A R π g f) :
    ∃! h : Ring A F R π g →ₐ[A] T, h.comp (comparison A F R π g) = f := by
  letI := FlatClosure.torsionFree_of_flat A (T := T)
  exact existsUnique_lift A F R π g hπ f hf

omit [Module.IsTorsionFree A T] [IsDomain A] in
/-- Inverting π makes every center condition automatic. -/
theorem centerCondition_of_unit (f : R →ₐ[A] T) (hπ : IsUnit (algebraMap A T π)) :
    CenterCondition A R π g f := by
  intro j
  refine ⟨(↑hπ.unit⁻¹ : T) * f (g j), ?_⟩
  rw [← mul_assoc, hπ.mul_val_inv, one_mul]

/-- On the source DVR, fraction-field saturation is exactly removal of
π-power torsion. The generic domain construction is not silently identified
with an arbitrary-base π-dilatation. -/
theorem mem_saturationIdeal_iff [IsDiscreteValuationRing A] (hπ : Irreducible π)
    (r : Presentation A R π g) : r ∈ FlatClosure.ideal A F (Presentation A R π g) ↔
      ∃ k : ℕ, π ^ k • r = 0 := by
  rw [FlatClosure.mem_ideal_iff]
  constructor
  · rintro ⟨a, ha, har⟩
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    rw [hu, mul_smul] at har
    refine ⟨k, ?_⟩
    have h := congrArg ((↑u⁻¹ : A) • ·) har
    simpa only [smul_smul, ← mul_assoc, Units.inv_mul, one_mul, smul_zero] using h
  · rintro ⟨k, hk⟩
    exact ⟨π ^ k, pow_ne_zero k hπ.ne_zero, hk⟩

omit [IsDomain A] in
/-- The generic scalar makes the center equations solvable, including zero R. -/
theorem generic_unit (hπ : π ≠ 0) : IsUnit (algebraMap A (F ⊗[A] R) π) := by
  have h : IsUnit (algebraMap A F π) :=
    isUnit_iff_ne_zero.mpr (by simpa only [map_zero] using (IsFractionRing.injective A F).ne hπ)
  simpa only [← IsScalarTower.algebraMap_apply A F (F ⊗[A] R)] using
    h.map (algebraMap F (F ⊗[A] R))

/-- Generic coordinates, obtained from the same universal property. -/
def genericCoordinateMap (hπ : π ≠ 0) : Ring A F R π g →ₐ[A] F ⊗[A] R :=
  lift A F R π g (FlatClosure.genericMap A F R)
    (centerCondition_of_unit A R π g _ (generic_unit A F R π hπ))

def genericFiberMap (hπ : π ≠ 0) : F ⊗[A] Ring A F R π g →ₐ[F] F ⊗[A] R :=
  Algebra.TensorProduct.lift (Algebra.ofId F _) (genericCoordinateMap A F R π g hπ)
    (fun _ _ => Commute.all _ _)

def genericFiberInv : F ⊗[A] R →ₐ[F] F ⊗[A] Ring A F R π g :=
  Algebra.TensorProduct.map (AlgHom.id F F) (comparison A F R π g)

@[simp] theorem genericCoordinateMap_comparison (hπ : π ≠ 0) :
    (genericCoordinateMap A F R π g hπ).comp (comparison A F R π g) =
      FlatClosure.genericMap A F R := lift_comparison A F R π g _ _

@[simp] theorem genericFiberMap_tmul (hπ : π ≠ 0) (f : F) (c : Ring A F R π g) :
    genericFiberMap A F R π g hπ (f ⊗ₜ[A] c) =
      algebraMap F _ f * genericCoordinateMap A F R π g hπ c := rfl

omit [IsDomain A] [IsFractionRing A F] in
@[simp] theorem genericFiberInv_tmul (f : F) (r : R) :
    genericFiberInv A F R π g (f ⊗ₜ[A] r) = f ⊗ₜ[A] comparison A F R π g r := rfl

/-- Comparison coordinates determine the generic inverse on every element. -/
@[simp] theorem genericFiberInv_coordinateMap (hπ : π ≠ 0) (c : Ring A F R π g) :
    genericFiberInv A F R π g (genericCoordinateMap A F R π g hπ c) = (1 : F) ⊗ₜ[A] c := by
  have he : ((genericFiberInv A F R π g).restrictScalars A).comp
      (genericCoordinateMap A F R π g hπ) =
        (Algebra.TensorProduct.includeRight : Ring A F R π g →ₐ[A] F ⊗[A] Ring A F R π g) := by
    apply hom_ext A F R π g hπ
    rw [AlgHom.comp_assoc, genericCoordinateMap_comparison]
    ext r
    rfl
  exact AlgHom.congr_fun he c

/-- Saturated dilatation preserves the literal generic-fiber tensor algebra. -/
def genericFiberEquiv (hπ : π ≠ 0) : F ⊗[A] Ring A F R π g ≃ₐ[F] F ⊗[A] R :=
  AlgEquiv.ofAlgHom (genericFiberMap A F R π g hπ) (genericFiberInv A F R π g)
    (by
      apply Algebra.TensorProduct.ext
      · ext
      · ext r
        have h := AlgHom.congr_fun (genericCoordinateMap_comparison A F R π g hπ) r
        simp only [AlgHom.comp_apply, FlatClosure.genericMap] at h
        simp [genericFiberMap_tmul, genericFiberInv_tmul, h])
    (by
      apply Algebra.TensorProduct.ext
      · ext
      · ext c
        simp [genericFiberMap_tmul, genericFiberInv_coordinateMap])
end LocalDensityMass.AffineDilatation

