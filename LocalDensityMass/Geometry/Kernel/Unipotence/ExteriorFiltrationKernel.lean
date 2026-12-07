import LocalDensityMass.Lattice.ExteriorFiltration
import LocalDensityMass.Foundations.LatticeTheory.ModularIteration
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! The norm kernel and stabilization in `lem:N-exterior-filtration`.
The kernel argument uses the surjective exterior step map. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance high] exteriorAmbientAddCommGroup

local notation "π" => D.uniformizer
local notation "sₜ" => L.modularScaleBound π D.uniformizer_irreducible

/-- B_(i+1) intersect πA_i, inside the B_(i+1). -/
def piPairingStep (i : ℕ) : Submodule A (L.normLattice π (i+1)) :=
  (L.scalarLattice (L.pairingLattice π i) π).comap (L.normLattice π (i+1)).subtype

theorem mem_piPairingStep (i : ℕ) (x : L.normLattice π (i+1)) :
    x ∈ L.piPairingStep D i ↔
      ∃ y ∈ L.pairingLattice π i, π • y = (x : Fin n → A) :=
  L.mem_scalarLattice (L.pairingLattice π i) π x

/-- A_(i+1) intersect πL = πA_i, by cancellation in the pairing. -/
theorem pairingLattice_succ_mem_pi_iff (i : ℕ) {x : Fin n → A}
    (hx : x ∈ L.pairingLattice π (i+1)) :
    x ∈ L.scalarLattice ⊤ π ↔ x ∈ L.scalarLattice (L.pairingLattice π i) π := by
  rw [L.mem_scalarLattice, L.mem_scalarLattice]
  constructor
  · rintro ⟨y, _, he⟩
    refine ⟨y, ?_, he⟩
    intro z
    obtain ⟨a, ha⟩ := hx z
    refine ⟨a, ?_⟩
    apply mul_left_cancel₀ D.uniformizer_irreducible.ne_zero
    calc
      π * L.h y z = L.h (π • y) z := by simp
      _ = L.h x z := by rw [he]
      _ = π ^ (i+1) * a := ha
      _ = π * (π ^ i * a) := by rw [pow_succ']; ring
  · rintro ⟨y, _, he⟩
    exact ⟨y, Submodule.mem_top, he⟩

private theorem normStep_le_piPairingStep (i : ℕ) :
    L.normLatticeStep D i ≤ L.piPairingStep D i := by
  intro x hx
  obtain ⟨y, hy, he⟩ := (L.mem_normLatticeStep D i x).mp hx
  exact (L.mem_piPairingStep D i x).mpr ⟨y, hy.1, he⟩

private theorem normStep_scalar (i : ℕ) (a : A) (x : L.NormStepQuotient D i) :
    letI := L.normStepModule D i; (D.reduction a) • x = a • x :=
  ResidueScalars.module_map_smul D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.normLatticeStep D i) (L.pi_smul_mem_normLatticeStep D i)) a x

/-- The image (B_(i+1) intersect πA_i)/πB_i, with descended κ-scalars. -/
def normStepKernel (i : ℕ) :
    letI := L.normStepModule D i; Submodule κ (L.NormStepQuotient D i) := by
  letI := L.normStepModule D i
  let S := (L.piPairingStep D i).map (L.normLatticeStep D i).mkQ
  refine { carrier := S
           zero_mem' := S.zero_mem
           add_mem' := S.add_mem
           smul_mem' := ?_ }
  intro a x hx
  obtain ⟨b, rfl⟩ := D.reduction_surjective a
  rw [L.normStep_scalar D i]
  exact S.smul_mem b hx

theorem mem_normStepKernel_mk (i : ℕ) (x : L.normLattice π (i+1)) :
    letI := L.normStepModule D i
    Submodule.Quotient.mk x ∈ L.normStepKernel D i ↔ x ∈ L.piPairingStep D i := by
  letI := L.normStepModule D i
  change (Submodule.Quotient.mk x : L.NormStepQuotient D i) ∈
    (L.piPairingStep D i).map (L.normLatticeStep D i).mkQ ↔ _
  constructor
  · rintro ⟨y, hy, he⟩
    have hd : y - x ∈ L.normLatticeStep D i :=
      (Submodule.Quotient.eq (L.normLatticeStep D i)).mp he
    have hm := (L.piPairingStep D i).sub_mem hy (L.normStep_le_piPairingStep D i hd)
    have hcancel : y - (y - x) = x := by abel
    exact hcancel ▸ hm
  · intro hx
    exact ⟨x, hx, rfl⟩

private theorem kernel_representative (i : ℕ) :
    letI := L.normStepModule D i
    ∀ u : L.normStepKernel D i, ∃ x : L.normLattice π (i+1),
      ∃ hx : x ∈ L.piPairingStep D i,
        (Submodule.Quotient.mk x : L.NormStepQuotient D i) = u.val := by
  letI := L.normStepModule D i
  intro u
  rcases u.property with ⟨x, hx, he⟩
  exact ⟨x, hx, he⟩

private theorem reduction_zero_iff (a : A) : D.reduction a = 0 ↔ π ∣ a := by
  change a ∈ RingHom.ker D.reduction ↔ _
  rw [D.reduction_kernel, Ideal.mem_span_singleton]

private theorem two_ne_zero : (2 : A) ≠ 0 := by
  exact_mod_cast (by decide : (2 : ℕ) ≠ 0)

private theorem integralQValue_pi (i : ℕ) (b : L.normLattice π i)
    (x : L.normLattice π (i+1)) (hx : x.val = π • b.val) :
    L.integralQValue π (i+1) x = π * L.integralQValue π i b := by
  apply mul_left_cancel₀
    (mul_ne_zero (two_ne_zero (A := A)) (pow_ne_zero (i+1) D.uniformizer_irreducible.ne_zero))
  rw [L.integralQValue_spec]
  change L.Q x.val = (2 * π ^ (i+1)) * (π * L.integralQValue π i b)
  rw [hx, QuadraticMap.map_smul]
  change (π * π) * L.Q b.val = _
  rw [← L.integralQValue_spec π i b, pow_succ]
  ring

private theorem reduced_polar_zero (i : ℕ) (x y : L.normLattice π (i+1))
    (hxy : π ^ (i+2) ∣ L.h x.val y.val) :
    D.reduction (QuadraticMap.polar (L.integralQValue π (i+1)) x y) = 0 := by
  obtain ⟨a, ha⟩ := hxy
  have hp : QuadraticMap.polar (L.integralQValue π (i+1)) x y = π * a := by
    apply mul_left_cancel₀ (pow_ne_zero (i+1) D.uniformizer_irreducible.ne_zero)
    rw [L.integralQValue_polar_spec, ha]
    simp only [pow_add, pow_one, pow_two]
    ring
  rw [hp, map_mul, D.reduction_uniformizer, zero_mul]

private theorem normStep_le_reducedRadical (i : ℕ) :
    letI := Module.compHom κ D.reduction
    L.normLatticeStep D i ≤ Quadratic.radical (L.reducedIntegralQuadratic D (i+1)) := by
  letI := Module.compHom κ D.reduction
  intro x hx
  obtain ⟨b, hb, he⟩ := (L.mem_normLatticeStep D i x).mp hx
  constructor
  · change D.reduction (L.integralQValue π (i+1) x) = 0
    rw [L.integralQValue_pi D i ⟨b, hb⟩ x he.symm,
      map_mul, D.reduction_uniformizer, zero_mul]
  · intro y
    change D.reduction (L.integralQValue π (i+1) (x+y)) -
      D.reduction (L.integralQValue π (i+1) x) -
      D.reduction (L.integralQValue π (i+1) y) = 0
    rw [← map_sub, ← map_sub]
    apply L.reduced_polar_zero D i x y
    obtain ⟨a, ha⟩ := y.property.1 b
    refine ⟨a, ?_⟩
    change L.h x.val y.val = π ^ (i+2) * a
    rw [← he]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [L.h_symmetric.eq b y.val, ha]
    simp only [pow_add, pow_one, pow_two]
    ring

-- The same normalized norm descends on representatives before restriction to D_i.
-- Quadratic.quotientValue proves independence of representatives internally.
private def stepQuadraticA (i : ℕ) :
    letI := Module.compHom κ D.reduction
    QuadraticMap A (L.NormStepQuotient D i) κ := by
  letI := Module.compHom κ D.reduction
  exact Quadratic.quotient (L.reducedIntegralQuadratic D (i+1))
    (L.normLatticeStep D i) (L.normStep_le_reducedRadical D i)

private def stepQuadratic (i : ℕ) :
    letI := L.normStepModule D i; QuadraticForm κ (L.NormStepQuotient D i) :=
  ResidueScalars.quadratic D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.normLatticeStep D i) (L.pi_smul_mem_normLatticeStep D i))
    (L.stepQuadraticA D i)

/-- The author's normalized norm residue, independent of the lift to πA_i. -/
def normStepKernelValue (i : ℕ) :
    letI := L.normStepModule D i; L.normStepKernel D i → κ := by
  letI := L.normStepModule D i
  exact fun u => L.stepQuadratic D i u.val

theorem normStepKernelValue_mk (i : ℕ) (x : L.normLattice π (i+1))
    (hx : x ∈ L.piPairingStep D i) :
    letI := L.normStepModule D i
    L.normStepKernelValue D i
      ⟨Submodule.Quotient.mk x, (L.mem_normStepKernel_mk D i x).mpr hx⟩ =
        D.reduction (L.integralQValue π (i+1) x) := rfl

private theorem piPairing_polar_zero (i : ℕ) (x y : L.normLattice π (i+1))
    (hx : x ∈ L.piPairingStep D i) (hy : y ∈ L.piPairingStep D i) :
    letI := L.normStepModule D i
    QuadraticMap.polar (L.stepQuadratic D i)
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = 0 := by
  letI := L.normStepModule D i
  change D.reduction (L.integralQValue π (i+1) (x+y)) -
    D.reduction (L.integralQValue π (i+1) x) -
    D.reduction (L.integralQValue π (i+1) y) = 0
  rw [← map_sub, ← map_sub]
  apply L.reduced_polar_zero D i x y
  obtain ⟨v, hv, he⟩ := (L.mem_piPairingStep D i x).mp hx
  obtain ⟨w, _, he'⟩ := (L.mem_piPairingStep D i y).mp hy
  obtain ⟨a, ha⟩ := hv w
  refine ⟨a, ?_⟩
  change L.h x.val y.val = π ^ (i+2) * a
  rw [← he, ← he']
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [ha, pow_add]
  ring

theorem normStepKernelValue_add (i : ℕ) :
    letI := L.normStepModule D i
    ∀ u v : L.normStepKernel D i,
      L.normStepKernelValue D i (u+v) =
        L.normStepKernelValue D i u + L.normStepKernelValue D i v := by
  letI := L.normStepModule D i
  intro u v
  obtain ⟨x, hx, hxu⟩ := L.kernel_representative D i u
  obtain ⟨y, hy, hyv⟩ := L.kernel_representative D i v
  have hp := L.piPairing_polar_zero D i x y hx hy
  rw [hxu, hyv] at hp
  change L.stepQuadratic D i (u.val + v.val) -
    L.stepQuadratic D i u.val - L.stepQuadratic D i v.val = 0 at hp
  change L.stepQuadratic D i (u.val + v.val) =
    L.stepQuadratic D i u.val + L.stepQuadratic D i v.val
  linear_combination hp

theorem normStepKernelValue_smul (i : ℕ) :
    letI := L.normStepModule D i
    ∀ (a : κ) (u : L.normStepKernel D i),
      L.normStepKernelValue D i (a • u) = a^2 * L.normStepKernelValue D i u := by
  letI := L.normStepModule D i
  intro a u
  change L.stepQuadratic D i (a • u.val) = a^2 * L.stepQuadratic D i u.val
  simpa only [pow_two, smul_eq_mul] using (L.stepQuadratic D i).map_smul a u.val

private theorem kernel_value_zero_iff (i : ℕ) (x : L.normLattice π (i+1))
    (y : Fin n → A) (hy : y ∈ L.pairingLattice π i) (he : π • y = x.val) :
    D.reduction (L.integralQValue π (i+1) x) = 0 ↔ y ∈ L.normLattice π i := by
  rw [reduction_zero_iff D]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨hy, ⟨a, ?_⟩⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 D.uniformizer_irreducible.ne_zero)
    calc
      π^2 * L.Q y = L.Q x.val := by rw [← he, QuadraticMap.map_smul]; simp [pow_two, smul_eq_mul]
      _ = (2 * π ^ (i+1)) * L.integralQValue π (i+1) x :=
        (L.integralQValue_spec π (i+1) x).symm
      _ = π^2 * ((2 * π^i) * a) := by rw [ha, pow_succ]; ring
  · intro hyn
    refine ⟨L.integralQValue π i ⟨y, hyn⟩, ?_⟩
    exact L.integralQValue_pi D i ⟨y, hyn⟩ x he.symm

theorem normStepKernelValue_eq_zero_iff (i : ℕ) :
    letI := L.normStepModule D i
    ∀ u : L.normStepKernel D i, L.normStepKernelValue D i u = 0 ↔ u = 0 := by
  letI := L.normStepModule D i
  intro u
  constructor
  · intro hu
    obtain ⟨x, hx, he⟩ := L.kernel_representative D i u
    obtain ⟨y, hy, hyx⟩ := (L.mem_piPairingStep D i x).mp hx
    have hval : D.reduction (L.integralQValue π (i+1) x) = 0 := by
      change L.stepQuadratic D i (Submodule.Quotient.mk x) = 0
      rw [he]
      exact hu
    have hyn := (L.kernel_value_zero_iff D i x y hy hyx).mp hval
    apply Subtype.ext
    change u.val = 0
    rw [← he]
    exact (Submodule.Quotient.mk_eq_zero (L.normLatticeStep D i)).mpr
      ((L.mem_normLatticeStep D i x).mpr ⟨y, hyn, hyx⟩)
  · rintro rfl
    change L.stepQuadratic D i 0 = 0
    exact map_zero (L.stepQuadratic D i)

/-- Perfectness of the finite residue field linearizes the same norm value. -/
def normStepKernelLinear (i : ℕ) :
    letI := L.normStepModule D i; (L.normStepKernel D i) →ₗ[κ] κ := by
  letI := L.normStepModule D i
  refine { toFun := fun u => (frobeniusEquiv κ 2).symm (L.normStepKernelValue D i u)
           map_add' := ?_
           map_smul' := ?_ }
  · intro u v
    rw [L.normStepKernelValue_add, map_add]
  · intro a u
    change (frobeniusEquiv κ 2).symm (L.normStepKernelValue D i (a • u)) =
      a * (frobeniusEquiv κ 2).symm (L.normStepKernelValue D i u)
    rw [L.normStepKernelValue_smul, ← frobeniusEquiv_def κ 2 a,
      map_mul, RingEquiv.symm_apply_apply]

theorem normStepKernelLinear_injective (i : ℕ) :
    letI := L.normStepModule D i; Function.Injective (L.normStepKernelLinear D i) := by
  letI := L.normStepModule D i
  intro u v h
  have hz : L.normStepKernelLinear D i (u-v) = 0 := by rw [map_sub, h, sub_self]
  have hv : L.normStepKernelValue D i (u-v) = 0 := by
    apply (frobeniusEquiv κ 2).symm.injective
    change (frobeniusEquiv κ 2).symm (L.normStepKernelValue D i (u-v)) = 0 at hz
    simpa only [map_zero] using hz
  exact sub_eq_zero.mp ((L.normStepKernelValue_eq_zero_iff D i (u-v)).mp hv)

private theorem normStep_finite (i : ℕ) :
    letI := L.normStepModule D i; Module.Finite κ (L.NormStepQuotient D i) :=
  ResidueScalars.finiteModule D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.normLatticeStep D i) (L.pi_smul_mem_normLatticeStep D i))

theorem normStepKernel_finrank_le_one (i : ℕ) :
    letI := L.normStepModule D i; Module.finrank κ (L.normStepKernel D i) ≤ 1 := by
  letI := L.normStepModule D i
  letI := L.normStep_finite D i
  simpa using LinearMap.finrank_le_finrank_of_injective
    (L.normStepKernelLinear_injective D i)

/-- Above the largest constructed modular scale, the A_i lies in πL. -/
theorem pairingLattice_le_pi_of_modularScaleBound_lt {i : ℕ} (hi : sₜ < i) :
    L.pairingLattice π i ≤ L.scalarLattice ⊤ π := by
  let J := L.finiteModularAssembly π D.uniformizer_irreducible
  rw [L.pairingLattice_finiteModular π D.uniformizer_irreducible i]
  apply iSup_le
  intro j
  intro x hx
  obtain ⟨y, _, he⟩ := (L.mem_scalarLattice
    (J.decomposition.blockRange j) (π ^ (i-J.scale j)) x).mp hx
  rw [← he]
  apply (L.mem_scalarLattice ⊤ π _).mpr
  refine ⟨π ^ (i-J.scale j-1) • y, Submodule.mem_top, ?_⟩
  have hj : J.scale j ≤ sₜ := J.decomposition.scale_le_largest J.scale j
  calc
    π • (π ^ (i-J.scale j-1) • y) = π ^ ((i-J.scale j-1)+1) • y := by
      rw [smul_smul, pow_succ']
    _ = π ^ (i-J.scale j) • y := by
      have hk : (i-J.scale j-1)+1 = i-J.scale j := by omega
      rw [hk]

theorem normStepKernel_eq_top_of_modularScaleBound_le {i : ℕ} (hi : sₜ ≤ i) :
    letI := L.normStepModule D i; L.normStepKernel D i = ⊤ := by
  letI := L.normStepModule D i
  apply top_unique
  intro z _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (L.normLatticeStep D i) z
  apply (L.mem_normStepKernel_mk D i x).mpr
  change x.val ∈ L.scalarLattice (L.pairingLattice π i) π
  apply (L.pairingLattice_succ_mem_pi_iff D i x.property.1).mp
  exact L.pairingLattice_le_pi_of_modularScaleBound_lt D (by omega) x.property.1

theorem normStepQuotient_finrank_le_one_of_modularScaleBound_le {i : ℕ}
    (hi : sₜ ≤ i) :
    letI := L.normStepModule D i; Module.finrank κ (L.NormStepQuotient D i) ≤ 1 := by
  letI := L.normStepModule D i
  letI := L.normStep_finite D i
  have h := L.normStepKernel_finrank_le_one D i
  rw [L.normStepKernel_eq_top_of_modularScaleBound_le D hi, finrank_top] at h
  exact h

/-- The source stabilization step uses only the already constructed surjection. -/
theorem exteriorFiltration_succ_eq_of_modularScaleBound_le {i : ℕ} (hi : sₜ ≤ i) :
    L.exteriorFiltration D (i+1) = L.exteriorFiltration D i := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  letI := L.normStep_finite D i
  have hdim := L.normStepQuotient_finrank_le_one_of_modularScaleBound_le D hi
  have hw : Module.finrank κ (⋀[κ]^2 (L.NormStepQuotient D i)) = 0 := by
    rw [exteriorPower.finrank_eq]
    exact Nat.choose_eq_zero_of_lt (by omega)
  letI : Subsingleton (⋀[κ]^2 (L.NormStepQuotient D i)) :=
    (Module.finrank_zero_iff).mp hw
  have hz : ∀ z : L.ExteriorStepQuotient D i, z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := L.exteriorStepMap_surjective D i z
    rw [Subsingleton.elim w 0, map_zero]
  apply le_antisymm
  · intro x hx
    exact (Submodule.Quotient.mk_eq_zero (L.exteriorFiltrationStep D i)).mp
      (hz (Submodule.Quotient.mk ⟨x, hx⟩))
  · exact L.exteriorFiltration_mono D (by omega)

/-- The second clause of `lem:N-exterior-filtration` at the stated scale bound. -/
theorem exteriorFiltration_eq_of_modularScaleBound_le {i : ℕ} (hi : sₜ ≤ i) :
    L.exteriorFiltration D i = L.exteriorFiltration D sₜ := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    exact (L.exteriorFiltration_succ_eq_of_modularScaleBound_le D hi).trans ih

end LocalDensityMass.BasedLattice
