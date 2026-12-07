import LocalDensityMass.Lattice.LocalLattice
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Gram Smith-basis comparison for the signed volume
valuation calculation. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- The same integral Gram map is injective by its generic determinant. -/
theorem gramIntegral_injective : Function.Injective L.gram.mulVecLin := by
  let φ := algebraMap A F
  have hunit : IsUnit (L.gram.map φ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr L.generic_det_ne_zero)
  have hf := Matrix.mulVec_injective_of_isUnit hunit
  intro x y hxy
  have hF : (L.gram.map φ) *ᵥ (φ ∘ x) = (L.gram.map φ) *ᵥ (φ ∘ y) := by
    funext i
    rw [← RingHom.map_mulVec,← RingHom.map_mulVec]
    exact congrArg φ (congrFun hxy i)
  have h := hf hF
  funext i
  exact IsFractionRing.injective A F (congrFun h i)

variable [IsDiscreteValuationRing A]

/-- Construct both integral Smith bases and all nonzero factors.
No rank, image basis, Smith or denominator certificate is supplied by the caller. -/
theorem gramSmith_bases :
    ∃ (bdom bcod : Module.Basis (Fin n) A (Fin n → A)) (a : Fin n → A),
      (∀ i, L.gram.mulVecLin (bdom i) = a i • bcod i) ∧ ∀ i, a i ≠ 0 := by
  let f := L.gram.mulVecLin
  have hf : Function.Injective f := L.gramIntegral_injective
  have hr : Module.finrank A (LinearMap.range f) = Module.finrank A (Fin n → A) :=
    LinearMap.finrank_range_of_inj hf
  obtain ⟨bcod,a,bN,ha⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    (N:=LinearMap.range f) (Pi.basisFun A (Fin n)) hr
  let e := LinearEquiv.ofInjective f hf
  let bdom := bN.map e.symm
  have he (i : Fin n) : f (bdom i) = (bN i : Fin n → A) := by
    change (e (e.symm (bN i)) : Fin n → A) = _
    rw [e.apply_symm_apply]
  refine ⟨bdom,bcod,a,fun i => (he i).trans (ha i),?_⟩
  intro i hi
  have hz : (bN i : Fin n → A)=0 := by rw [ha i,hi,zero_smul]
  exact bN.ne_zero i (Subtype.ext hz)
end LocalDensityMass.BasedLattice
