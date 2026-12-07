import LocalDensityMass.LocalDensity.Dyadic.DensityPointLifting
import LocalDensityMass.Foundations.FiniteGroups.FiniteAlgebraHom
import Mathlib.LinearAlgebra.Isomorphisms

/-! Coefficient module of consecutive reduction, with its A-action.
The whole kernel is counted via its A/(pi) equivalence. -/
noncomputable section
namespace LocalDensityMass
universe u
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
namespace DyadicBase
variable (D : DyadicBase A κ)

/-- Multiply the integral coefficient by pi^r in the whole kernel. -/
def densityKernelCoefficientMap (r : ℕ) :
    A →ₗ[A] (RingHom.ker (D.densityQuotientReduction r).toRingHom).restrictScalars A where
  toFun a := ⟨Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ (r+1)}) (D.uniformizer ^ r * a),by
    change D.densityQuotientReduction r (Ideal.Quotient.mk _ (D.uniformizer ^ r * a)) = 0
    rw [D.density_quotientReduction_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a,rfl⟩)⟩
  map_add' a b := by
    apply Subtype.ext
    change Ideal.Quotient.mk _ (D.uniformizer ^ r * (a+b)) =
      Ideal.Quotient.mk _ (D.uniformizer ^ r * a) + Ideal.Quotient.mk _ (D.uniformizer ^ r * b)
    rw [mul_add,map_add]
  map_smul' a b := by
    apply Subtype.ext
    change Ideal.Quotient.mk _ (D.uniformizer ^ r * (a*b)) =
      Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ (D.uniformizer ^ r * b)
    rw [←map_mul]
    congr 1
    ring

@[simp]
theorem density_kernelCoefficientMap_val (r : ℕ) (a : A) :
    (D.densityKernelCoefficientMap r a : CongruenceRing D.uniformizer (r+1)) =
      Ideal.Quotient.mk _ (D.uniformizer ^ r * a) := rfl

/-- Integral representatives give every element of the whole kernel. -/
theorem density_kernelCoefficientMap_surjective (r : ℕ) :
    Function.Surjective (D.densityKernelCoefficientMap r) := by
  intro x
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x : CongruenceRing D.uniformizer (r+1))
  have hz : D.densityQuotientReduction r (Ideal.Quotient.mk _ a) = 0 := by
    rw [ha]
    exact x.property
  rw [D.density_quotientReduction_mk] at hz
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  refine ⟨b,Subtype.ext ?_⟩
  change Ideal.Quotient.mk _ (D.uniformizer ^ r * b) = (x : CongruenceRing D.uniformizer (r+1))
  rw [←hb,ha]

/-- The coefficient map has exactly the pi ideal as kernel. -/
theorem density_kernelCoefficientMap_ker (r : ℕ) :
    LinearMap.ker (D.densityKernelCoefficientMap r) = Ideal.span {D.uniformizer} := by
  ext a
  change D.densityKernelCoefficientMap r a = 0 ↔ a ∈ Ideal.span {D.uniformizer}
  constructor
  · intro ha
    have hz : Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ (r+1)}) (D.uniformizer ^ r * a) = 0 :=
      congrArg Subtype.val ha
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨b,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero r D.uniformizer_irreducible.ne_zero)
    simpa only [pow_succ,mul_assoc] using hb
  · intro ha
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ha
    apply Subtype.ext
    change Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ (r+1)}) (D.uniformizer ^ r * a) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨b,?_⟩
    simp only [hb,pow_succ,mul_assoc]

/-- The entire coefficient kernel is A-linearly the A/(pi). -/
def densityKernelCoefficientEquiv (r : ℕ) :
    CongruenceRing D.uniformizer 1 ≃ₗ[A]
      (RingHom.ker (D.densityQuotientReduction r).toRingHom).restrictScalars A :=
  (Submodule.quotEquivOfEq (Ideal.span {D.uniformizer ^ 1})
    (LinearMap.ker (D.densityKernelCoefficientMap r))
    (by rw [pow_one,D.density_kernelCoefficientMap_ker])).trans
      ((D.densityKernelCoefficientMap r).quotKerEquivOfSurjective
        (D.density_kernelCoefficientMap_surjective r))

@[simp]
theorem density_kernelCoefficientEquiv_mk (r : ℕ) (a : A) :
    D.densityKernelCoefficientEquiv r (Ideal.Quotient.mk _ a) =
      D.densityKernelCoefficientMap r a := rfl

/-- Finiteness and the kernel cardinality are supplied internally. -/
theorem density_kernelCoefficient_card (r : ℕ) :
    Finite ((RingHom.ker (D.densityQuotientReduction r).toRingHom).restrictScalars A) ∧
      Nat.card ((RingHom.ker (D.densityQuotientReduction r).toRingHom).restrictScalars A) = Nat.card κ := by
  letI : Finite (CongruenceRing D.uniformizer 1) := D.quotient_finite 1
  have hfin := Finite.of_equiv (CongruenceRing D.uniformizer 1)
    (D.densityKernelCoefficientEquiv r).toEquiv
  let e : CongruenceRing D.uniformizer 1 ≃+* κ :=
    (Ideal.quotEquivOfEq (show Ideal.span {D.uniformizer ^ 1} = RingHom.ker D.reduction by
      rw [pow_one,D.reduction_kernel])).trans
        (D.reduction.quotientKerEquivOfSurjective D.reduction_surjective)
  exact ⟨hfin,Nat.card_congr ((D.densityKernelCoefficientEquiv r).toEquiv.symm.trans e.toEquiv)⟩
end DyadicBase

namespace BasedLattice
variable {F : Type u} [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The Cho point set at every coefficient level is internally finite. -/
theorem density_Point_finite (r : ℕ) :
    Finite (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) := by
  letI : Algebra.Smooth A (L.wholeRhoFibreRing D) := L.wholeRhoFibre_smooth D
  letI : Finite (CongruenceRing D.uniformizer r) := D.quotient_finite r
  exact FiniteAffinePoints.finiteAlgebraHom A (L.wholeRhoFibreRing D)
    (CongruenceRing D.uniformizer r)
end BasedLattice
end LocalDensityMass
