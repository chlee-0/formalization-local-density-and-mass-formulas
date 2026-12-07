import LocalDensityMass.Foundations.CotangentTheory.IdentityDifferentialLength

/-! The identity differential module is the augmentation ideal modulo its
square. The equivalence is constructed from the given augmentation and universal
Kähler maps. No cotangent identification or permissibility witness is supplied. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R] (ε : R →ₐ[A] A)

/-- The literal augmentation ideal. -/
def augmentationIdeal : Ideal R := RingHom.ker ε.toRingHom

/-- A coordinate with its counit value subtracted. -/
def centered (r : R) : augmentationIdeal R ε :=
  ⟨r - algebraMap A R (ε r), by simp [augmentationIdeal, RingHom.mem_ker]⟩

/-- Its class in the augmentation ideal modulo its square. -/
def cotangentD (r : R) : (augmentationIdeal R ε).Cotangent :=
  Ideal.toCotangent _ (centered R ε r)

@[simp] theorem cotangentD_add (r s : R) :
    cotangentD R ε (r + s) = cotangentD R ε r + cotangentD R ε s := by
  unfold cotangentD
  rw [← map_add]
  congr 1
  apply Subtype.ext
  simp [centered, map_add, sub_add_sub_comm]

@[simp] theorem cotangentD_smul (a : A) (r : R) :
    cotangentD R ε (a • r) = a • cotangentD R ε r := by
  unfold cotangentD
  change _ = Ideal.toCotangent _ (a • centered R ε r)
  congr 1
  apply Subtype.ext
  simp [centered, Algebra.smul_def, map_mul, mul_sub]

@[simp] theorem cotangentD_algebraMap (a : A) :
    cotangentD R ε (algebraMap A R a) = 0 := by
  unfold cotangentD
  have h : centered R ε (algebraMap A R a) = 0 := by
    apply Subtype.ext
    simp [centered]
  rw [h, map_zero]

/-- The exact Leibniz equation uses the counit scalars. -/
theorem cotangentD_mul (r s : R) :
    cotangentD R ε (r * s) = ε r • cotangentD R ε s + ε s • cotangentD R ε r := by
  change Ideal.toCotangent _ (centered R ε (r * s)) =
    Ideal.toCotangent _ (ε r • centered R ε s) +
      Ideal.toCotangent _ (ε s • centered R ε r)
  rw [← map_add, Ideal.toCotangent_eq]
  have h := Ideal.mul_mem_mul (centered R ε r).property (centered R ε s).property
  rw [← pow_two] at h
  convert h using 1
  simp only [centered, Submodule.coe_add, Submodule.coe_smul_of_tower, Algebra.smul_def]
  change (r * s - algebraMap A R (ε (r * s))) -
    (algebraMap A R (ε r) * (s - algebraMap A R (ε s)) +
      algebraMap A R (ε s) * (r - algebraMap A R (ε r))) =
    (r - algebraMap A R (ε r)) * (s - algebraMap A R (ε s))
  rw [map_mul, map_mul]
  ring

/-- The standard conormal map, with only A scalars retained. -/
def fromCotangent : (augmentationIdeal R ε).Cotangent →ₗ[A] Module R ε := by
  letI := ε.toAlgebra
  exact (KaehlerDifferential.kerCotangentToTensor A R A).restrictScalars A

@[simp] theorem fromCotangent_toCotangent (x : augmentationIdeal R ε) :
    fromCotangent R ε (Ideal.toCotangent _ x) = d R ε x := rfl

/-- The inverse is the universal derivation of centered coordinate classes. -/
def toCotangent : Module R ε →ₗ[A] (augmentationIdeal R ε).Cotangent := by
  letI := ε.toAlgebra
  letI : _root_.Module R (augmentationIdeal R ε).Cotangent :=
    _root_.Module.compHom _ ε.toRingHom
  letI : SMul R (augmentationIdeal R ε).Cotangent := ⟨fun r x => ε r • x⟩
  letI : IsScalarTower R A (augmentationIdeal R ε).Cotangent := ⟨fun r a x => by
    change (ε r * a) • x = ε r • (a • x)
    exact mul_smul _ _ _⟩
  letI : IsScalarTower A R (augmentationIdeal R ε).Cotangent := ⟨fun a r x => by
    change ε (a • r) • x = a • (ε r • x)
    rw [map_smul, smul_eq_mul]
    exact mul_smul _ _ _⟩
  let δ : Derivation A R (augmentationIdeal R ε).Cotangent :=
    { toFun := cotangentD R ε
      map_add' := cotangentD_add R ε
      map_smul' := cotangentD_smul R ε
      map_one_eq_zero' := by simpa using cotangentD_algebraMap R ε 1
      leibniz' := cotangentD_mul R ε }
  exact (TensorProduct.isBaseChange R Ω[R⁄A] A).lift δ.liftKaehlerDifferential

@[simp] theorem toCotangent_d (r : R) :
    toCotangent R ε (d R ε r) = cotangentD R ε r := by
  letI := ε.toAlgebra
  letI : _root_.Module R (Module R ε) := by
    change _root_.Module R (A ⊗[R] Ω[R⁄A])
    infer_instance
  letI : IsScalarTower R A (Module R ε) := by
    change IsScalarTower R A (A ⊗[R] Ω[R⁄A])
    infer_instance
  letI : _root_.Module R (augmentationIdeal R ε).Cotangent :=
    _root_.Module.compHom _ ε.toRingHom
  letI : SMul R (augmentationIdeal R ε).Cotangent := ⟨fun r x => ε r • x⟩
  letI : IsScalarTower R A (augmentationIdeal R ε).Cotangent := ⟨fun r a x => by
    change (ε r * a) • x = ε r • (a • x)
    exact mul_smul _ _ _⟩
  letI : IsScalarTower A R (augmentationIdeal R ε).Cotangent := ⟨fun a r x => by
    change ε (a • r) • x = a • (ε r • x)
    rw [map_smul, smul_eq_mul]
    exact mul_smul _ _ _⟩
  let δ : Derivation A R (augmentationIdeal R ε).Cotangent :=
    { toFun := cotangentD R ε
      map_add' := cotangentD_add R ε
      map_smul' := cotangentD_smul R ε
      map_one_eq_zero' := by simpa using cotangentD_algebraMap R ε 1
      leibniz' := cotangentD_mul R ε }
  change (TensorProduct.isBaseChange R Ω[R⁄A] A).lift δ.liftKaehlerDifferential
    ((TensorProduct.mk R A Ω[R⁄A] 1) (KaehlerDifferential.D A R r)) = _
  exact ((TensorProduct.isBaseChange R Ω[R⁄A] A).lift_eq
    δ.liftKaehlerDifferential (KaehlerDifferential.D A R r)).trans
      (Derivation.liftKaehlerDifferential_comp_D δ r)

/-- All identity differential relations are precisely augmentation-square relations. -/
def cotangentEquiv : Module R ε ≃ₗ[A] (augmentationIdeal R ε).Cotangent :=
  LinearEquiv.ofLinear (toCotangent R ε) (fromCotangent R ε) (by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
    rw [LinearMap.comp_apply, fromCotangent_toCotangent, toCotangent_d]
    change cotangentD R ε x = Ideal.toCotangent _ x
    unfold cotangentD
    congr 1
    apply Subtype.ext
    have hx : ε x = 0 := x.property
    simp [centered, hx]) (by
    apply linearMap_ext R ε
    intro r
    rw [LinearMap.comp_apply, toCotangent_d, cotangentD, fromCotangent_toCotangent]
    change d R ε (r - algebraMap A R (ε r)) = d R ε r
    have h := (dLinear R ε).map_sub r (algebraMap A R (ε r))
    change d R ε (r - algebraMap A R (ε r)) =
      d R ε r - d R ε (algebraMap A R (ε r)) at h
    simpa only [d_algebraMap, sub_zero] using h)

@[simp] theorem cotangentEquiv_d (r : R) :
    cotangentEquiv R ε (d R ε r) = cotangentD R ε r := toCotangent_d R ε r

/-- A coordinate differential vanishes exactly when its centered coordinate is square. -/
theorem d_eq_zero_iff (r : R) :
    d R ε r = 0 ↔ (r - algebraMap A R (ε r)) ∈ augmentationIdeal R ε ^ 2 := by
  rw [← (cotangentEquiv R ε).map_eq_zero_iff, cotangentEquiv_d]
  exact Ideal.toCotangent_eq_zero _ _

/-- Arbitrary finite linear relations are exactly the literal ideal-square relations. -/
theorem sum_d_eq_zero_iff {ι : Type*} (s : Finset ι) (a : ι → A) (r : ι → R) :
    (∑ i ∈ s, a i • d R ε (r i)) = 0 ↔
      (∑ i ∈ s, algebraMap A R (a i) *
        (r i - algebraMap A R (ε (r i)))) ∈ augmentationIdeal R ε ^ 2 := by
  rw [← (cotangentEquiv R ε).map_eq_zero_iff]
  simp only [map_sum, map_smul, cotangentEquiv_d]
  change (∑ i ∈ s, a i • Ideal.toCotangent _ (centered R ε (r i))) = 0 ↔ _
  let q := (Ideal.toCotangent (augmentationIdeal R ε)).restrictScalars A
  have he : (∑ i ∈ s, a i • Ideal.toCotangent _ (centered R ε (r i))) =
      Ideal.toCotangent _ (∑ i ∈ s, a i • centered R ε (r i)) := by
    change (∑ i ∈ s, a i • q (centered R ε (r i))) = q _
    simp only [map_sum, map_smul]
  rw [he, Ideal.toCotangent_eq_zero]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, centered, Algebra.smul_def]

variable {U : Type u} [CommRing U] [Algebra A U]

/-- The augmentation-preserving map on ideal-square quotients. -/
def cotangentMap (εU : U →ₐ[A] A) (f : R →ₐ[A] U) (hf : εU.comp f = ε) :
    (augmentationIdeal R ε).Cotangent →ₗ[A] (augmentationIdeal U εU).Cotangent :=
  Ideal.mapCotangent _ _ f (by
    intro x hx
    change εU (f x) = 0
    have he : εU (f x) = ε x := DFunLike.congr_fun hf x
    rw [he]
    exact hx)

/-- The identification intertwines the literal differential and conormal maps. -/
theorem cotangentEquiv_natural (εU : U →ₐ[A] A) (f : R →ₐ[A] U)
    (hf : εU.comp f = ε) :
    (cotangentEquiv U εU).toLinearMap.comp (map R ε εU f hf) =
      (cotangentMap R ε εU f hf).comp (cotangentEquiv R ε).toLinearMap := by
  apply linearMap_ext R ε
  intro r
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_d, cotangentEquiv_d]
  unfold cotangentMap cotangentD
  rw [Ideal.mapCotangent_toCotangent]
  congr 1
  apply Subtype.ext
  change f r - algebraMap A U (εU (f r)) = f (r - algebraMap A R (ε r))
  have he : εU (f r) = ε r := DFunLike.congr_fun hf r
  rw [map_sub, f.commutes, he]

end LocalDensityMass.AffineEtaleReduction.IdentityDifferential

open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A : Type u} [CommRing A]

/-- The same bundled group's identity module, with its derived counit. -/
def GroupAlgebra.identityCotangentEquiv (G : GroupAlgebra A) :
    identityDifferential (A := A) G.carrier ≃ₗ[A]
      (IdentityDifferential.augmentationIdeal G.carrier (counit (A := A) G.carrier)).Cotangent :=
  IdentityDifferential.cotangentEquiv G.carrier (counit (A := A) G.carrier)

end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- Every stage has the augmentation-square identification. -/
def geometricDilatationStage_identityCotangentEquiv (L : BasedLattice A F n)
    (D : DyadicBase A κ) (m : ℕ) :
    AffineEtaleReduction.identityDifferential (A := A) (L.geometricDilatationStage D m).carrier ≃ₗ[A]
      (AffineEtaleReduction.IdentityDifferential.augmentationIdeal
        (L.geometricDilatationStage D m).carrier
        (AffineEtaleReduction.counit (A := A) (L.geometricDilatationStage D m).carrier)).Cotangent :=
  (L.geometricDilatationStage D m).identityCotangentEquiv

end LocalDensityMass.BasedLattice
