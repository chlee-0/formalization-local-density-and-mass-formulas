import LocalDensityMass.Foundations.OrthogonalGroups.IntegralIsometry
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Rank-two normal-form existence from unimodularity and
weight 2A. No Hensel, best-error or completeness input is used. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Matrix Classical
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}

variable [IsDiscreteValuationRing A]

/-- A represented nonzero norm generator is primitive in the integral coordinates. -/
theorem normGenerator_unit_coordinate (L : BasedLattice A F n) (π : A) (hπ : Irreducible π)
    (v : Fin n → A) (hv : L.IsNormGenerator ⊤ (L.Q v)) (hv0 : L.Q v ≠ 0) :
    ∃ j, IsUnit (v j) := by
  by_contra hn
  push_neg at hn
  have hd (j : Fin n) : π ∣ v j := by
    apply Ideal.mem_span_singleton.mp
    rw [← hπ.maximalIdeal_eq]
    by_contra hx
    exact hn j (IsLocalRing.notMem_maximalIdeal.mp hx)
  choose w hw using hd
  have he : v = π • w := by
    ext j
    exact hw j
  have hq : L.Q w ∈ Ideal.span {L.Q v} := by
    rw [hv.2]
    exact L.norm_mem_normIdeal ⊤ ⟨w,by simp⟩
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hq
  have hh : L.Q v = L.Q v*(π^2*c) := by
    conv_lhs => rw [he,QuadraticMap.map_smul]
    simp only [smul_eq_mul]
    rw [hc]
    ring
  have hp : (1 : A) = π^2*c := mul_left_cancel₀ hv0 (by simpa using hh)
  apply hπ.not_isUnit
  exact isUnit_iff_dvd_one.mpr ⟨π*c,by simpa [pow_two,mul_assoc] using hp⟩

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- A primitive binary vector has an integral companion with unit coordinate determinant. -/
theorem binary_companion {v : Fin 2 → A} (hv : ∃ j, IsUnit (v j)) :
    ∃ w : Fin 2 → A, IsUnit (!![v 0,w 0;v 1,w 1]).det := by
  obtain ⟨j,hj⟩ := hv
  fin_cases j
  · exact ⟨![0,1],by simpa [Matrix.det_fin_two] using hj⟩
  · exact ⟨![1,0],by simpa [Matrix.det_fin_two] using hj.neg⟩

omit [IsDiscreteValuationRing A] in
/-- Invertible integral coordinates, with no supplied inverse. -/
def binaryCoordinates (v w : Fin 2 → A)
    (hp : IsUnit (!![v 0,w 0;v 1,w 1]).det) : (Fin 2 → A) ≃ₗ[A] (Fin 2 → A) :=
  Matrix.toLinearEquiv' !![v 0,w 0;v 1,w 1]
    ((Matrix.isUnit_iff_isUnit_det _).mpr hp).invertible

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem binaryCoordinates_apply (v w : Fin 2 → A)
    (hp : IsUnit (!![v 0,w 0;v 1,w 1]).det) (x : Fin 2 → A) :
    binaryCoordinates v w hp x = x 0 • v+x 1 • w := by
  change (!![v 0,w 0;v 1,w 1] *ᵥ x) = _
  ext j
  fin_cases j <;> simp [Matrix.mulVec,Matrix.vecHead,Matrix.vecTail,smul_eq_mul] <;> ring

omit [IsDiscreteValuationRing A] in
/-- H expansion in the derived integral basis. -/
theorem binaryCoordinates_pairing (L : BasedLattice A F 2) (v w : Fin 2 → A)
    (hp : IsUnit (!![v 0,w 0;v 1,w 1]).det) (x y : Fin 2 → A) :
    L.h (binaryCoordinates v w hp x) (binaryCoordinates v w hp y) =
      L.Q v*x 0*y 0+L.h v w*x 0*y 1+L.h v w*x 1*y 0+L.Q w*x 1*y 1 := by
  rw [binaryCoordinates_apply,binaryCoordinates_apply]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [L.h_symmetric.eq w v]
  change _ = L.h v v*x 0*y 0+_+_+L.h w w*x 1*y 1
  ring

omit [IsDiscreteValuationRing A] in
/-- The Gram congruence is derived from coordinates. -/
theorem binaryCoordinates_gram (L : BasedLattice A F 2) (v w : Fin 2 → A)
    (hp : IsUnit (!![v 0,w 0;v 1,w 1]).det) :
    !![L.Q v,L.h v w;L.h v w,L.Q w] =
      !![v 0,w 0;v 1,w 1]ᵀ * L.gram * !![v 0,w 0;v 1,w 1] := by
  let e := binaryCoordinates v w hp
  have he : L.h.comp e.toLinearMap e.toLinearMap =
      (Matrix.toBilin' !![L.Q v,L.h v w;L.h v w,L.Q w]) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change L.h (e x) (e y) = _
    rw [binaryCoordinates_pairing]
    simp [Matrix.toBilin'_apply,Fin.sum_univ_two]
    ring
  have hh := congrArg LinearMap.BilinForm.toMatrix' he
  rw [LinearMap.BilinForm.toMatrix'_comp,LinearMap.BilinForm.toMatrix'_toBilin'] at hh
  have hm : LinearMap.toMatrix' e.toLinearMap = !![v 0,w 0;v 1,w 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e,LinearMap.toMatrix'_apply,binaryCoordinates_apply]
  rw [hm,h,LinearMap.BilinForm.toMatrix'_toBilin'] at hh
  exact hh.symm

variable {κ : Type*} [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
variable (L : BasedLattice A F 2) (D : DyadicBase A κ)

/-- Norm-group decomposition adjusts a companion, preserving its integral basis. -/
theorem binary_even_companion (v : Fin 2 → A)
    (hv : L.IsNormGenerator ⊤ (L.Q v)) (hv0 : L.Q v ≠ 0)
    (hW : L.weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)}) :
    ∃ w : Fin 2 → A, ∃ d : A,
      IsUnit (!![v 0,w 0;v 1,w 1]).det ∧ L.Q w=2*d := by
  obtain ⟨w,hw⟩ := binary_companion (L.normGenerator_unit_coordinate
    D.uniformizer D.uniformizer_irreducible v hv hv0)
  have hq : L.Q w ∈ L.normGroup ⊤ := ⟨⟨w,by simp⟩,0,by simp,by simp⟩
  obtain ⟨t,b,hb,he⟩ := (L.normGroupDecomposition_of_generator ⊤ D hv (L.Q w)).mp hq
  rw [hW] at hb
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hb
  refine ⟨w-t • v,d+L.Q v*t^2-t*L.h v w,?_,?_⟩
  · have hh : (!![v 0,(w-t • v) 0;v 1,(w-t • v) 1]).det =
        (!![v 0,w 0;v 1,w 1]).det := by
      simp [Matrix.det_fin_two,Pi.sub_apply,smul_eq_mul]
      ring
    rwa [hh]
  · change L.h (w-t • v) (w-t • v) = _
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [L.h_symmetric.eq w v]
    change L.Q w-t*L.h v w-t*(L.h v w-t*L.Q v) = _
    rw [he,hd]
    ring

/-- A unit binary Gram with an even second diagonal has a unit cross pairing. -/
theorem binary_cross_isUnit (v w : Fin 2 → A)
    (hp : IsUnit (!![v 0,w 0;v 1,w 1]).det)
    (hM : L.IsModular D.uniformizer 0) (d : A) (hw : L.Q w=2*d) :
    IsUnit (L.h v w) := by
  have hu : IsUnit L.gram := hM.factor_isUnit D.uniformizer_irreducible.ne_zero
    L.gram (by simp)
  have hk : IsUnit (!![L.Q v,L.h v w;L.h v w,L.Q w]).det := by
    rw [L.binaryCoordinates_gram v w hp,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact (hp.mul ((Matrix.isUnit_iff_isUnit_det _).mp hu)).mul hp
  rw [← IsLocalRing.notMem_maximalIdeal,D.uniformizer_irreducible.maximalIdeal_eq,
    ← D.reduction_kernel]
  change D.reduction (L.h v w) ≠ 0
  intro hc
  have hh := (hk.map D.reduction).ne_zero
  apply hh
  rw [Matrix.det_fin_two]
  change D.reduction (L.Q v*L.Q w-L.h v w*L.h v w)=0
  rw [hw,map_sub,map_mul,map_mul,map_mul,map_ofNat,hc]
  have h2 : (2 : κ)=0 := CharP.cast_eq_zero κ 2
  simp [h2]

/-- The binary normal-form coordinates are constructed from a represented generator. -/
theorem binary_normal_coordinates (v : Fin 2 → A)
    (hv : L.IsNormGenerator ⊤ (L.Q v)) (hv0 : L.Q v ≠ 0)
    (hM : L.IsModular D.uniformizer 0)
    (hW : L.weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)}) :
    ∃ w : Fin 2 → A, ∃ d : A, ∃ _hp : IsUnit (!![v 0,w 0;v 1,w 1]).det,
      L.h v w=1 ∧ L.Q w=2*d := by
  obtain ⟨w,d,hp,hw⟩ := L.binary_even_companion D v hv hv0 hW
  obtain ⟨u,hu⟩ := L.binary_cross_isUnit D v w hp hM d hw
  refine ⟨(↑u⁻¹ : A) • w,(↑u⁻¹ : A)^2*d,?_,?_,?_⟩
  · have hh : (!![v 0,((↑u⁻¹ : A) • w) 0;v 1,((↑u⁻¹ : A) • w) 1]).det =
        (↑u⁻¹ : A)*(!![v 0,w 0;v 1,w 1]).det := by
      simp [Matrix.det_fin_two,smul_eq_mul]
      ring
    rw [hh]
    exact u⁻¹.isUnit.mul hp
  · simp only [map_smul,smul_eq_mul,← hu]
    exact Units.inv_mul u
  · rw [QuadraticMap.map_smul,hw]
    simp only [smul_eq_mul]
    ring

/-- Binary lattice with h-Gram A(a,2d), with determinant nonzero derived. -/
def binaryNormalLattice (a d : A) : BasedLattice A F 2 where
  rank_pos := by decide
  gram := !![a,1;1,2*d]
  gram_symmetric := by ext i j; fin_cases i <;> fin_cases j <;> simp
  generic_det_ne_zero := by
    change ((algebraMap A F).mapMatrix (!![a,1;1,2*d])).det ≠ 0
    rw [← RingHom.map_det]
    have hu : IsUnit (!![a,1;1,2*d]).det := by
      rw [← IsLocalRing.notMem_maximalIdeal,D.uniformizer_irreducible.maximalIdeal_eq,
        ← D.reduction_kernel]
      change D.reduction (!![a,1;1,2*d]).det ≠ 0
      rw [Matrix.det_fin_two]
      change D.reduction (a*(2*d)-1*1) ≠ 0
      simp only [map_sub,map_mul,map_ofNat,map_one]
      have h2 : (2 : κ)=0 := CharP.cast_eq_zero κ 2
      simp [h2]
    exact (hu.map (algebraMap A F)).ne_zero

/-- Constructed integral normal-form isometry; no inverse or form certificate is supplied. -/
def binaryNormalIsometry (v w : Fin 2 → A) (d : A)
    (hp : IsUnit (!![v 0,w 0;v 1,w 1]).det)
    (hc : L.h v w=1) (hw : L.Q w=2*d) :
    (binaryNormalLattice D (L.Q v) d).IntegralIsometry L where
  toLinearEquiv := binaryCoordinates v w hp
  map_app' := by
    intro x
    change L.h (binaryCoordinates v w hp x) (binaryCoordinates v w hp x) = _
    rw [L.binaryCoordinates_pairing v w hp,hc,hw]
    change _ = (Matrix.toBilin' !![L.Q v,1;1,2*d]) x x
    simp [Matrix.toBilin'_apply,Fin.sum_univ_two]
    ring

/-- Source weight exponent e is the ideal 2A on the unimodular carrier. -/
theorem binary_weightIdeal_of_exponent {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex) :
    L.weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)} := by
  have hz : L.pairingLattice D.uniformizer 0 = ⊤ := by ext x; simp [pairingLattice]
  rw [← hz,L.canonicalWeightIdeal_eq D.uniformizer D.uniformizer_irreducible,hω,
    D.two_eq,Ideal.span_singleton_mul_left_unit D.twoUnit.isUnit]

/-- Rank-two normal-form existence, with its represented generator and valuation.
No normal-form, primitive-vector, basis, inverse or completeness certificate is an input. -/
theorem exists_binaryNormalForm (hM : L.IsModular D.uniformizer 0)
    (hW : L.weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)}) :
    ∃ a d : A, L.IsNormGenerator ⊤ a ∧
      IsDiscreteValuationRing.addVal A a =
        (L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 : ℕ∞) ∧
      Nonempty (L.IntegralIsometry (binaryNormalLattice D a d)) := by
  have hz : L.pairingLattice D.uniformizer 0 = ⊤ := by ext x; simp [pairingLattice]
  obtain ⟨v,hv⟩ := L.pairingLattice_exists_represented_normGenerator
    D.uniformizer D.uniformizer_irreducible 0
  have hv0 : L.Q v ≠ 0 := hv.ne_zero L _
    (L.pairingLattice_normIdeal_ne_bot D.uniformizer_irreducible.ne_zero 0)
  have hval := hv.valuation L _ D.uniformizer D.uniformizer_irreducible
  rw [← L.canonicalNormExponent_spec] at hval
  let v₀ : Fin 2 → A := v
  have hv₀ : L.IsNormGenerator ⊤ (L.Q v₀) := by
    rw [← hz]
    exact hv
  obtain ⟨w,d,hp,hc,hw⟩ := L.binary_normal_coordinates D v₀ hv₀ hv0 hM hW
  exact ⟨L.Q v₀,d,hv₀,hval,⟨(L.binaryNormalIsometry D v₀ w d hp hc hw).symm⟩⟩

/-- Rank-two even part of lem:beta-intrinsic-radical, using constructed normal forms. -/
theorem intrinsicRadical_binary_odd_iff_defect (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1) :
    Odd (L.residualDimension D 0) ↔
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        (algebraMap A F (-L.gram.det)) =
          ((D.ramificationIndex+L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 : ℕ) : ℕ∞) := by
  obtain ⟨a,d,_,ha,⟨e⟩⟩ := L.exists_binaryNormalForm D hM
    (L.binary_weightIdeal_of_exponent D hω)
  exact binary_isometry_odd_iff_defect D e a d rfl _ ha hν ho

/-- The exact rank-two residual alternatives, with no supplied normal form. -/
theorem intrinsicRadical_binary_dimension (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1) :
    L.residualDimension D 0 = 0 ∨ L.residualDimension D 0 = 1 := by
  obtain ⟨a,d,_,ha,⟨e⟩⟩ := L.exists_binaryNormalForm D hM
    (L.binary_weightIdeal_of_exponent D hω)
  rw [binary_isometry_residualDimension D e a d rfl _ ha hν ho]
  split_ifs <;> simp

end LocalDensityMass.BasedLattice
