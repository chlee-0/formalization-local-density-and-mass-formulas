import LocalDensityMass.Geometry.Smoothening.DeltaLieMap
import LocalDensityMass.Manuscript.Section06.ExteriorLatticeBasis
import LocalDensityMass.Lattice.AltExterior
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Length

noncomputable section
open scoped BigOperators Matrix
namespace LocalDensityMass.VolumeMatrices
private theorem originalBasisChange_unit
    {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype I] [DecidableEq I] (b c : Module.Basis I R M) :
    IsUnit (LinearMap.toMatrix b c (LinearMap.id : M →ₗ[R] M)).det := by
  have h : LinearMap.toMatrix b c (LinearMap.id : M →ₗ[R] M) *
      LinearMap.toMatrix c b (LinearMap.id : M →ₗ[R] M)=1 := by
    rw [← LinearMap.toMatrix_comp c b c,LinearMap.id_comp,LinearMap.toMatrix_id]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at hd
  exact isUnit_iff_dvd_one.mpr ⟨_,hd.symm⟩

private theorem originalPrincipal_length
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) (a : R) (ha : a≠0) :
    Module.length R (R ⧸ Ideal.span ({a} : Set R)) = IsDiscreteValuationRing.addVal R a := by
  obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  have hi : Ideal.span ({a} : Set R)=IsLocalRing.maximalIdeal R^k := by
    rw [hu,Ideal.span_singleton_mul_left_unit u.isUnit,hπ.maximalIdeal_eq,Ideal.span_singleton_pow]
  rw [hi,IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    IsDiscreteValuationRing.addVal_def a u hπ k hu]

private theorem originalSmith_length_det
    {R M N I : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Fintype I] [DecidableEq I] (π : R) (hπ : Irreducible π)
    (bM : Module.Basis I R M) (bN : Module.Basis I R N)
    (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Module.length R (N ⧸ LinearMap.range f)=
      IsDiscreteValuationRing.addVal R (LinearMap.toMatrix bM bN f).det ∧
      (LinearMap.toMatrix bM bN f).det≠0 := by
  classical
  letI := Module.Free.of_basis bM
  letI := Module.Finite.of_basis bM
  letI := Module.Free.of_basis bN
  letI := Module.Finite.of_basis bN
  let S := LinearMap.range f
  have hr : Module.finrank R S=Module.finrank R N := by
    calc
      Module.finrank R S=Module.finrank R M := LinearMap.finrank_range_of_inj hf
      _=Fintype.card I := Module.finrank_eq_card_basis bM
      _=Module.finrank R N := (Module.finrank_eq_card_basis bN).symm
  let a := S.smithNormalFormCoeffs bN hr
  let bc := S.smithNormalFormTopBasis bN hr
  let bs := S.smithNormalFormBotBasis bN hr
  let e := LinearEquiv.ofInjective f hf
  let bd := bs.map e.symm
  have hai (i : I) : a i≠0 := S.smithNormalFormCoeffs_ne_zero bN hr i
  have hfi (i : I) : f (bd i)=a i • bc i := by
    have he : f (bd i)=(bs i : N) := by
      change (e (e.symm (bs i)) : N)=_
      rw [e.apply_symm_apply]
    exact he.trans (S.smithNormalFormBotBasis_def bN hr i)
  have hd : LinearMap.toMatrix bd bc f=Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply,hfi j,map_smul,Finsupp.smul_apply,Module.Basis.repr_self]
    simp only [Finsupp.single_apply,Matrix.diagonal_apply,smul_eq_mul]
    by_cases h : j=i
    · subst j
      simp
    · have hi : i≠j := Ne.symm h
      simp [h,hi]
  let P := LinearMap.toMatrix bd bM (LinearMap.id : M →ₗ[R] M)
  let Q := LinearMap.toMatrix bc bN (LinearMap.id : N →ₗ[R] N)
  have hfac : LinearMap.toMatrix bM bN f*P=Q*Matrix.diagonal a := by
    rw [← hd]
    change LinearMap.toMatrix bM bN f * LinearMap.toMatrix bd bM LinearMap.id =
      LinearMap.toMatrix bc bN LinearMap.id * LinearMap.toMatrix bd bc f
    rw [← LinearMap.toMatrix_comp bd bM bN,LinearMap.comp_id,
      ← LinearMap.toMatrix_comp bd bc bN,LinearMap.id_comp]
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal] at hdet
  have hp : IsUnit P.det := originalBasisChange_unit bd bM
  have hq : IsUnit Q.det := originalBasisChange_unit bc bN
  have hn : (LinearMap.toMatrix bM bN f).det≠0 := by
    intro hzero
    have hz : Q.det*(∏ i,a i)=0 := by simpa [hzero] using hdet.symm
    exact (mul_ne_zero hq.ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hai i))) hz
  have hval := congrArg (IsDiscreteValuationRing.addVal R) hdet
  rw [IsDiscreteValuationRing.addVal_mul,IsDiscreteValuationRing.addVal_mul,
    (IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hp),
    (IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hq),add_zero,zero_add] at hval
  have hprod (s : Finset I) : IsDiscreteValuationRing.addVal R (∏ i∈s,a i)=
      ∑ i∈s,IsDiscreteValuationRing.addVal R (a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,IsDiscreteValuationRing.addVal_mul,ih]
  refine ⟨?_,hn⟩
  calc
    Module.length R (N ⧸ S)=∑ i,Module.length R (R ⧸ Ideal.span ({a i} : Set R)) := by
      rw [(S.quotientEquivPiSpan bN hr).length_eq,Module.length_pi_of_fintype]
    _=∑ i,IsDiscreteValuationRing.addVal R (a i) :=
      Finset.sum_congr rfl (fun i _ => originalPrincipal_length π hπ (a i) (hai i))
    _=IsDiscreteValuationRing.addVal R (∏ i,a i) := (hprod Finset.univ).symm
    _=IsDiscreteValuationRing.addVal R (LinearMap.toMatrix bM bN f).det := hval.symm
/-- Reuse the Smith quotient proof through the same bases and map.
The uniformizer exists internally. The caller supplies no valuation certificate. -/
theorem smith_length_det
    {R M N I : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Fintype I] [DecidableEq I]
    (bM : Module.Basis I R M) (bN : Module.Basis I R N)
    (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Module.length R (N ⧸ LinearMap.range f)=
      IsDiscreteValuationRing.addVal R (LinearMap.toMatrix bM bN f).det ∧
      (LinearMap.toMatrix bM bN f).det≠0 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact originalSmith_length_det π hπ bM bN f hf

end LocalDensityMass.VolumeMatrices

namespace LocalDensityMass.VolumeMatrices
private def originalVolumeIndexEquiv (n : ℕ) :
    Fin (n*(n-1)/2) ≃ Set.powersetCard (Fin n) 2 := by
  classical
  exact (Fintype.equivFinOfCardEq (α:=Set.powersetCard (Fin n) 2) (by
    simp only [Fintype.card_eq_nat_card,Set.powersetCard.card,Nat.card_fin,Nat.choose_two_right])).symm

def altVolumeBasis (A : Type*) [CommRing A] [IsDomain A] [CharZero A] (n : ℕ) :
    Module.Basis (Set.powersetCard (Fin n) 2) A (LinearMap.ker (symMap A n)) :=
  ((Pi.basisFun A (Fin n)).exteriorPower 2).map (integralAltExteriorEquiv A n)
end LocalDensityMass.VolumeMatrices

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

def jlVolumeBasis : Module.Basis (Set.powersetCard (Fin n) 2) A
    (L.integralExteriorLattice D) :=
  (L.integralExteriorBasis D (L.geometricDilatationStage_identityDefect D 0)
    (le_refl _)).reindex (VolumeMatrices.originalVolumeIndexEquiv n)

/-- DeltaLie matrix between OWN JL and integral Alt bases. -/
def deltaLieCoordinateMatrix :
    Matrix (Set.powersetCard (Fin n) 2) (Set.powersetCard (Fin n) 2) A :=
  LinearMap.toMatrix (L.jlVolumeBasis D)
    (VolumeMatrices.altVolumeBasis A n) (L.deltaLieMap D)

/-- Whole integral quotient length is the valuation of its map determinant. -/
theorem deltaLieCoordinateMatrix_length :
    Module.length A ((LinearMap.ker (VolumeMatrices.symMap A n)) ⧸
      LinearMap.range (L.deltaLieMap D)) =
        IsDiscreteValuationRing.addVal A (L.deltaLieCoordinateMatrix D).det := by
  have h := VolumeMatrices.originalSmith_length_det
    (R:=A) (M:=L.integralExteriorLattice D)
    (N:=LinearMap.ker (VolumeMatrices.symMap A n))
    (I:=Set.powersetCard (Fin n) 2) D.uniformizer D.uniformizer_irreducible
    (L.jlVolumeBasis D) (VolumeMatrices.altVolumeBasis A n)
    (L.deltaLieMap D) (L.deltaLieMap_injective D)
  change Module.length A ((LinearMap.ker (VolumeMatrices.symMap A n)) ⧸
    LinearMap.range (L.deltaLieMap D)) = IsDiscreteValuationRing.addVal A
      (LinearMap.toMatrix (L.jlVolumeBasis D)
        (VolumeMatrices.altVolumeBasis A n) (L.deltaLieMap D)).det
  exact h.1

/-- Source injection gives nonzero determinant internally,including rank1 empty matrix. -/
theorem deltaLieCoordinateMatrix_det_ne_zero :
    (L.deltaLieCoordinateMatrix D).det≠0 := by
  have h := VolumeMatrices.originalSmith_length_det
    (R:=A) (M:=L.integralExteriorLattice D)
    (N:=LinearMap.ker (VolumeMatrices.symMap A n))
    (I:=Set.powersetCard (Fin n) 2) D.uniformizer D.uniformizer_irreducible
    (L.jlVolumeBasis D) (VolumeMatrices.altVolumeBasis A n)
    (L.deltaLieMap D) (L.deltaLieMap_injective D)
  change (LinearMap.toMatrix (L.jlVolumeBasis D)
    (VolumeMatrices.altVolumeBasis A n) (L.deltaLieMap D)).det≠0
  exact h.2
end LocalDensityMass.BasedLattice
