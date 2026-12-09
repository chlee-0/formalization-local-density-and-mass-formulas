import LocalDensityMass.Geometry.Kernel.SchemeKernel.QuadraticKernelDivisibilityBasic
import LocalDensityMass.Lattice.UnramifiedLatticeBasic

/-! Coefficients of the quadratic AND polar kernel over a local finite etale algebra. The squared basis and scalar injection are derived
from that algebra. The integral scale is cancelled before basis detection. -/
noncomputable section
open Module TensorProduct IsLocalRing
namespace LocalDensityMass
variable {A O ι : Type*} [CommRing A] [CommRing O] [IsDomain O]
  [Algebra A O] [Fintype ι]

/-- A regular integral scale can be cancelled BEFORE detecting every basis
coefficient. No cancellation in a residue ring is used. -/
theorem basis_dvd_of_scaled_sum (b : Basis ι A O) (d a : A)
    (hd : algebraMap A O d ≠ 0) (q : ι → A)
    (h : algebraMap A O (d*a) ∣ algebraMap A O d * ∑ j, q j • b j) :
    ∀ j, a ∣ q j := by
  classical
  have hs : algebraMap A O a ∣ ∑ j, q j • b j := by
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    apply mul_left_cancel₀ hd
    simpa only [map_mul, mul_assoc] using ht
  intro j
  have hj := (basis_scalar_dvd_iff b a _).mp hs j
  simpa [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply, eq_comm] using hj
end LocalDensityMass

universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O] [IsLocalRing O]
  {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Both deeper divisibility conditions imply that every integral-basis coefficient is in the same Z_i. The squared basis and
injection are constructed from the local finite etale algebra itself. -/
theorem localEtale_kernel_coefficients {ι : Type*} [Fintype ι]
    (b : Basis ι A O) (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    let native := L.localEtaleLattice (O := O)
    ∀ x : native.normLattice (algebraMap A O D.uniformizer) i,
      (2*(algebraMap A O D.uniformizer)^(i+1)) ∣ native.Q x →
      (∀ y : L.normLattice D.uniformizer i,
        (algebraMap A O D.uniformizer)^(i+1) ∣
          native.h x (fun k => algebraMap A O (y.val k))) →
      ∀ j, ∃ hmem : L.scalarCoefficient b x.val j ∈ L.normLattice D.uniformizer i,
        (⟨L.scalarCoefficient b x.val j, hmem⟩ : L.normLattice D.uniformizer i) ∈
          L.quadraticKernel D i := by
  classical
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : Finite (ResidueField A) := D.canonicalResidueFinite
  letI : CharP (ResidueField A) 2 := D.canonicalResidueCharP
  let hinj := LocalEtaleLattice.scalarInjective (A := A) (O := O)
  let native := L.localEtaleLattice (O := O)
  let c := EtaleSquareBasis.squareBasis b
  have hc : ∀ j, c j = b j ^ 2 := EtaleSquareBasis.squareBasis_apply b
  intro native' x hq hp
  change (2*(algebraMap A O D.uniformizer)^(i+1)) ∣
    (L.receivingLattice (E := FractionRing O) hinj).Q x at hq
  let v : ι → L.normLattice D.uniformizer i := fun j =>
    ⟨L.scalarCoefficient b x.val j, L.scalarCoefficient_norm_mem (E := FractionRing O) hinj b c hc
      D.uniformizer D.uniformizer_irreducible.ne_zero i x j⟩
  have hv (j : ι) (y : L.normLattice D.uniformizer i) :
      D.uniformizer^(i+1) ∣ L.h (v j) y := L.scalarCoefficient_kernel_pairing (E := FractionRing O) D hinj b i x hp j y
  let z : ι → Fin n → O := fun j => b j • (fun k => algebraMap A O ((v j).val k))
  have hz : (∑ j, z j) = x.val := by
    ext k
    simpa [z, v, scalarCoefficient, Algebra.smul_def, mul_comm] using b.sum_repr (x.val k)
  have hpairs (j k : ι) : (algebraMap A O D.uniformizer)^(i+1) ∣
      (L.receivingLattice (E := FractionRing O) hinj).h (z j) (z k) := by
    have hd := map_dvd (algebraMap A O) (hv j (v k))
    change (algebraMap A O D.uniformizer)^(i+1) ∣
      (L.receivingLattice (E := FractionRing O) hinj).h
        (b j • (fun l => algebraMap A O ((v j).val l)))
        (b k • (fun l => algebraMap A O ((v k).val l)))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [L.receivingLattice_h_map]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by simpa only [map_pow] using hd) _) _
  have hcross := (L.receivingLattice (E := FractionRing O) hinj).quadratic_sum_pairing_congruence
    ((algebraMap A O D.uniformizer)^(i+1)) Finset.univ z (fun j _ k _ => hpairs j k)
  rw [hz] at hcross
  have hsum : (2*(algebraMap A O D.uniformizer)^(i+1)) ∣
      ∑ j, (L.receivingLattice (E := FractionRing O) hinj).Q (z j) := by
    convert dvd_sub hq hcross using 1
    ring
  let q : ι → A := fun j => L.integralQValue D.uniformizer i (v j)
  have hdiag (j : ι) : (L.receivingLattice (E := FractionRing O) hinj).Q (z j) =
      algebraMap A O (2*D.uniformizer^i) * (q j • c j) := by
    change (L.receivingLattice (E := FractionRing O) hinj).Q
      (b j • (fun k => algebraMap A O ((v j).val k))) = _
    rw [QuadraticMap.map_smul, L.receivingLattice_Q_map, ← L.integralQValue_spec D.uniformizer i (v j), hc]
    simp only [map_mul, Algebra.smul_def, Algebra.algebraMap_self_apply, pow_two, q]
    ring
  have hscaled : algebraMap A O ((2*D.uniformizer^i)*D.uniformizer) ∣
      algebraMap A O (2*D.uniformizer^i) * ∑ j, q j • c j := by
    have he : algebraMap A O ((2*D.uniformizer^i)*D.uniformizer) =
        2*(algebraMap A O D.uniformizer)^(i+1) := by
      rw [map_mul, map_mul, map_ofNat, map_pow, pow_succ]
      ring
    rw [he, Finset.mul_sum]
    simpa only [hdiag] using hsum
  have hd : algebraMap A O (2*D.uniformizer^i) ≠ 0 := fun h =>
    (mul_ne_zero (two_ne_zero : (2:A) ≠ 0)
      (pow_ne_zero i D.uniformizer_irreducible.ne_zero)) (hinj (h.trans (map_zero _).symm))
  have hcoeff := basis_dvd_of_scaled_sum c (2*D.uniformizer^i) D.uniformizer hd q hscaled
  intro j
  refine ⟨(v j).property, (L.quadraticKernel_mem_iff_divisibility D i (v j)).mpr ⟨?_, hv j⟩⟩
  obtain ⟨a, ha⟩ := hcoeff j
  refine ⟨a, ?_⟩
  rw [← L.integralQValue_spec D.uniformizer i (v j)]
  change (2*D.uniformizer^i)*q j = _
  rw [ha, pow_succ]
  ring
end LocalDensityMass.BasedLattice
