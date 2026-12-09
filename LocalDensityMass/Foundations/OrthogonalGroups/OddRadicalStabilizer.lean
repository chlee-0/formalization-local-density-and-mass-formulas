import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticRadicalScalarAction
import LocalDensityMass.Geometry.Smoothening.QuadraticOrthogonalCotangent
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! A fixed-radical coordinate quotient of the full Q ring.
Its defining ideal lies in the nilradical. No replacement group/model. -/
noncomputable section
open Module Matrix CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {k V : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [Module.Free k V]
  {r : ℕ} (b : Basis (Fin r) k V) (Q : QuadraticForm k V) (r₀ : V)

/-- Forward-matrix equation for fixing the radical vector. -/
def fixedRadicalCoordinate (j : Fin r) : Ring b Q :=
  ∑ l, forwardCoordinate b Q j l * algebraMap k (Ring b Q) (b.repr r₀ l) -
    algebraMap k (Ring b Q) (b.repr r₀ j)

def fixedRadicalIdeal : Ideal (Ring b Q) :=
  Ideal.span (Set.range (fixedRadicalCoordinate b Q r₀))

/-- Every coordinate hom evaluates to its full forward matrix. -/
theorem represented_forwardCoordinate {T : Type u} [CommRing T] [Algebra k T]
    (f : Ring b Q →ₐ[k] T) (j l : Fin r) :
    (represented b Q f).val.matrix j l = f (forwardCoordinate b Q j l) := rfl

/-- Entire coordinate equation on every algebra, including zero/nilpotent tests. -/
theorem fixedRadicalCoordinate_evaluation {T : Type u} [CommRing T] [Algebra k T]
    (f : Ring b Q →ₐ[k] T) (j : Fin r) :
    f (fixedRadicalCoordinate b Q r₀ j) =
      (b.baseChange T).repr (NaiveOrthogonal.linearEquiv 0 (b.baseChange T)
        (represented b Q f).val (1 ⊗ₜ[k] r₀) - 1 ⊗ₜ[k] r₀) j := by
  rw [map_sub (b.baseChange T).repr, Finsupp.sub_apply]
  change f (fixedRadicalCoordinate b Q r₀ j) =
    (b.baseChange T).repr (Matrix.toLin (b.baseChange T) (b.baseChange T)
      (represented b Q f).val.matrix (1 ⊗ₜ[k] r₀)) j - (b.baseChange T).repr (1 ⊗ₜ[k] r₀) j
  rw [Matrix.repr_toLin]
  simp only [fixedRadicalCoordinate, map_sub, map_sum, map_mul, AlgHom.commutes,
    Basis.baseChange_repr_tmul, Matrix.mulVec, dotProduct, mul_one,
    represented_forwardCoordinate, Algebra.smul_def, mul_one]

/-- The defining ideal has the EXACT all-algebra fixed-vector condition. -/
theorem fixedRadicalIdeal_le_ker_iff {T : Type u} [CommRing T] [Algebra k T]
    (f : Ring b Q →ₐ[k] T) :
    fixedRadicalIdeal b Q r₀ ≤ RingHom.ker f.toRingHom ↔
      NaiveOrthogonal.linearEquiv 0 (b.baseChange T) (represented b Q f).val
        (1 ⊗ₜ[k] r₀) = 1 ⊗ₜ[k] r₀ := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply (b.baseChange T).repr.injective
    apply Finsupp.ext
    intro j
    have hz := h (Submodule.subset_span (Set.mem_range_self j))
    change f (fixedRadicalCoordinate b Q r₀ j) = 0 at hz
    simpa only [fixedRadicalCoordinate_evaluation, map_zero, Finsupp.zero_apply] using hz
  · intro h
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change f (fixedRadicalCoordinate b Q r₀ j) = 0
    rw [fixedRadicalCoordinate_evaluation, h, sub_self, map_zero, Finsupp.zero_apply]

variable (hQr : Q r₀ ≠ 0)
  (hker : LinearMap.ker Q.polarBilin = Submodule.span k {r₀})

include hQr hker in
/-- The reduced coordinate quotient forces every generator into nilradical. -/
theorem fixedRadicalCoordinate_mem_nilradical (j : Fin r) :
    fixedRadicalCoordinate b Q r₀ j ∈ nilradical (Ring b Q) := by
  let S := Ring b Q ⧸ nilradical (Ring b Q)
  let q := Ideal.Quotient.mkₐ k (nilradical (Ring b Q))
  have h := reducedUniversalPoint_fix_radical Q r₀ hQr hker b
  have hm : fixedRadicalIdeal b Q r₀ ≤ RingHom.ker q.toRingHom :=
    (fixedRadicalIdeal_le_ker_iff b Q r₀ q).mpr h
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (hm (Submodule.subset_span (Set.mem_range_self j)))

include hQr hker in
/-- Whole defining ideal is nilpotent pointwise. No radical is discarded. -/
theorem fixedRadicalIdeal_le_nilradical : fixedRadicalIdeal b Q r₀ ≤ nilradical (Ring b Q) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact fixedRadicalCoordinate_mem_nilradical b Q r₀ hQr hker j

abbrev FixedRadicalRing := Ring b Q ⧸ fixedRadicalIdeal b Q r₀

include hQr hker in
/-- Closed fixed-vector quotient maps homeomorphically onto the whole full target. -/
def fixedRadicalHomeo :
    Spec (CommRingCat.of (FixedRadicalRing b Q r₀)) ≃ₜ scheme b Q := by
  let f : Spec (CommRingCat.of (FixedRadicalRing b Q r₀)) ⟶ scheme b Q :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (fixedRadicalIdeal b Q r₀)))
  letI : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact f.isEmbedding.toHomeomorphOfSurjective
    (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical
      (fixedRadicalIdeal_le_nilradical b Q r₀ hQr hker)).2

include hQr hker in
/-- The forward topology map is the fixed-vector quotient inclusion. -/
theorem fixedRadicalHomeo_apply (x : Spec (CommRingCat.of (FixedRadicalRing b Q r₀))) :
    fixedRadicalHomeo b Q r₀ hQr hker x =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (fixedRadicalIdeal b Q r₀))) x := rfl

include hQr hker in
/-- Dimension reduction to an explicit fixed-vector ring, not a numerical certificate. -/
theorem fixedRadicalRing_krullDim_eq : ringKrullDim (FixedRadicalRing b Q r₀) =
    ringKrullDim (Ring b Q) :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans
    (((fixedRadicalHomeo b Q r₀ hQr hker).isHomeomorph.topologicalKrullDim_eq _).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _))
end LocalDensityMass.QuadraticOrthogonal
