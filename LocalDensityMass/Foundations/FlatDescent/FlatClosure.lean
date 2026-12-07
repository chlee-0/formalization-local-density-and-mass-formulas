import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange

/-! The torsion-free affine closure of the generic fiber.
This is the flat-closure step of 469–480, not group smoothening. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FlatClosure
variable (A : Type*) [CommRing A] [IsDomain A]
variable (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
variable (R : Type*) [CommRing R] [Algebra A R]

/-- The literal coordinate map to the generic-fiber tensor algebra. -/
def genericMap : R →ₐ[A] F ⊗[A] R := Algebra.TensorProduct.includeRight

def ideal : Ideal R := RingHom.ker (genericMap A F R)
abbrev Ring := R ⧸ ideal A F R

def quotientMap : R →ₐ[A] Ring A F R := Ideal.Quotient.mkₐ A (ideal A F R)
def embedding : Ring A F R →ₐ[A] F ⊗[A] R := Ideal.kerLiftAlg (genericMap A F R)

omit [IsDomain A] [IsFractionRing A F] in
theorem embedding_injective : Function.Injective (embedding A F R) :=
  Ideal.kerLiftAlg_injective (genericMap A F R)

omit [IsDomain A] [IsFractionRing A F] in
@[simp] theorem embedding_quotientMap (r : R) :
    embedding A F R (quotientMap A F R r) = (1 : F) ⊗ₜ[A] r := rfl

/-- Kernel membership is exactly A-torsion, without a noetherian premise. -/
theorem mem_ideal_iff (r : R) : r ∈ ideal A F R ↔ ∃ a : A, a ≠ 0 ∧ a • r = 0 := by
  letI : Algebra R (F ⊗[A] R) := Algebra.TensorProduct.rightAlgebra
  change (1 : F) ⊗ₜ[A] r = 0 ↔ _
  change algebraMap R (F ⊗[A] R) r = 0 ↔ _
  rw [← map_zero (algebraMap R (F ⊗[A] R))]
  rw [IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid R (nonZeroDivisors A))]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a, ha, he⟩ := Submonoid.mem_map.mp c.property
    exact ⟨a, nonZeroDivisors.ne_zero ha, by
      simpa [Algebra.smul_def, ← he] using hc⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨⟨algebraMap A R a, Submonoid.mem_map.mpr
      ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha, rfl⟩⟩, ?_⟩
    simpa [Algebra.smul_def] using h

instance generic_isTorsionFree : Module.IsTorsionFree A (F ⊗[A] R) :=
  Module.IsTorsionFree.trans (R := F) (S := A)

instance isTorsionFree : Module.IsTorsionFree A (Ring A F R) :=
  (embedding_injective A F R).moduleIsTorsionFree (embedding A F R) (fun _ _ => map_smul _ _ _)

instance flat [IsDedekindDomain A] : Module.Flat A (Ring A F R) := inferInstance

instance finiteType [Algebra.FiniteType A R] : Algebra.FiniteType A (Ring A F R) :=
  inferInstance

/-- The forward generic-fiber comparison extends the literal closure embedding. -/
def genericFiberMap : F ⊗[A] Ring A F R →ₐ[F] F ⊗[A] R :=
  Algebra.TensorProduct.lift (Algebra.ofId F _) (embedding A F R)
    (fun _ _ => Commute.all _ _)

/-- Its inverse is the tensor extension of the quotient map. -/
def genericFiberInv : F ⊗[A] R →ₐ[F] F ⊗[A] Ring A F R :=
  Algebra.TensorProduct.map (AlgHom.id F F) (quotientMap A F R)

omit [IsDomain A] [IsFractionRing A F] in
@[simp] theorem genericFiberMap_tmul (f : F) (c : Ring A F R) :
    genericFiberMap A F R (f ⊗ₜ[A] c) = algebraMap F _ f * embedding A F R c := rfl

omit [IsDomain A] [IsFractionRing A F] in
@[simp] theorem genericFiberInv_tmul (f : F) (r : R) :
    genericFiberInv A F R (f ⊗ₜ[A] r) = f ⊗ₜ[A] quotientMap A F R r := rfl

omit [IsDomain A] [IsFractionRing A F] in
@[simp] theorem genericFiberInv_embedding (c : Ring A F R) :
    genericFiberInv A F R (embedding A F R c) = (1 : F) ⊗ₜ[A] c := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective A (ideal A F R) c
  rfl

/-- Removing A-torsion leaves the generic fiber unchanged. -/
def genericFiberEquiv : F ⊗[A] Ring A F R ≃ₐ[F] F ⊗[A] R :=
  AlgEquiv.ofAlgHom (genericFiberMap A F R) (genericFiberInv A F R)
    (by
      apply Algebra.TensorProduct.ext
      · ext
      · ext r
        simp [genericFiberMap_tmul, genericFiberInv_tmul])
    (by
      apply Algebra.TensorProduct.ext
      · ext
      · ext c
        simp [genericFiberMap_tmul, genericFiberInv_embedding])

variable {T : Type*} [CommRing T] [Algebra A T] [Module.IsTorsionFree A T]

theorem ideal_le_ker (f : R →ₐ[A] T) : ideal A F R ≤ RingHom.ker f := by
  intro r hr
  obtain ⟨a, ha, har⟩ := (mem_ideal_iff A F R r).mp hr
  change f r = 0
  apply (smul_eq_zero_iff_right ha).mp
  rw [← map_smul f, har, map_zero]

/-- Every map to a torsion-free algebra factors through the closure. -/
def lift (f : R →ₐ[A] T) : Ring A F R →ₐ[A] T :=
  Ideal.Quotient.liftₐ (ideal A F R) f (fun _ h => ideal_le_ker A F R f h)

@[simp] theorem lift_quotientMap (f : R →ₐ[A] T) :
    (lift A F R f).comp (quotientMap A F R) = f :=
  Ideal.Quotient.liftₐ_comp _ _ _

omit [IsDomain A] [IsFractionRing A F] in
theorem quotientMap_surjective : Function.Surjective (quotientMap A F R) :=
  Ideal.Quotient.mkₐ_surjective A _

/-- The flat-target universal property is a genuine equivalence of algebra maps. -/
def represented : (Ring A F R →ₐ[A] T) ≃ (R →ₐ[A] T) where
  toFun g := g.comp (quotientMap A F R)
  invFun := lift A F R
  left_inv g := by
    ext x
    obtain ⟨r, rfl⟩ := quotientMap_surjective A F R x
    rfl
  right_inv := lift_quotientMap A F R

variable {U : Type*} [CommRing U] [Algebra A U] [Module.IsTorsionFree A U]

/-- The factorization commutes with every map of torsion-free target algebras. -/
theorem lift_natural (f : R →ₐ[A] T) (g : T →ₐ[A] U) :
    lift A F R (g.comp f) = g.comp (lift A F R f) := by
  ext c
  obtain ⟨r, rfl⟩ := quotientMap_surjective A F R c
  rfl

omit [IsDomain A] [Module.IsTorsionFree A T] in
/-- Flat modules have no torsion; kept explicit to avoid a flat/torsion-free instance loop. -/
theorem torsionFree_of_flat [Module.Flat A T] : Module.IsTorsionFree A T where
  isSMulRegular _ hr := Module.Flat.isSMulRegular_of_isRegular hr

end LocalDensityMass.FlatClosure
