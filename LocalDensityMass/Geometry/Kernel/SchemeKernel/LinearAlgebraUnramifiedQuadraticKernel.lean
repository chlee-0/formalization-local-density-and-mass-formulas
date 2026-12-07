import LocalDensityMass.Lattice.UnramifiedLatticeBasic
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.IntegralReflection
import LocalDensityMass.Geometry.Kernel.SchemeKernel.QuadraticKernelDivisibilityBasic

/-! Complete divisibility prefix is in Basic. All imports
and the later squared-basis proof are retained without mathematical edits. -/
noncomputable section
open Module TensorProduct IsLocalRing
namespace LocalDensityMass.BasedLattice
variable {A F κ O E : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    [CommRing O] [IsDomain O] [Algebra A O]
    [Field E] [Algebra O E] [IsFractionRing O E] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable (hinj : Function.Injective (algebraMap A O))

/-- The squared basis detects both full kernel conditions in every coefficient. -/
theorem scalarCoefficient_kernel_mem {ι : Type*} [Fintype ι]
    (b c : Basis ι A O) (hc : ∀ j, c j = b j ^ 2) (i : ℕ)
    (x : (L.receivingLattice (E := E) hinj).normLattice (algebraMap A O D.uniformizer) i)
    (hq : (2*(algebraMap A O D.uniformizer)^(i+1)) ∣ (L.receivingLattice (E := E) hinj).Q x)
    (hp : ∀ y : L.normLattice D.uniformizer i,
      (algebraMap A O D.uniformizer)^(i+1) ∣
        (L.receivingLattice (E := E) hinj).h x (fun k => algebraMap A O (y.val k))) :
    ∀ j, ∃ hmem : L.scalarCoefficient b x.val j ∈ L.normLattice D.uniformizer i,
      (⟨L.scalarCoefficient b x.val j, hmem⟩ : L.normLattice D.uniformizer i) ∈ L.quadraticKernel D i := by
  classical
  let v : ι → L.normLattice D.uniformizer i := fun j =>
    ⟨L.scalarCoefficient b x.val j, L.scalarCoefficient_norm_mem hinj b c hc
      D.uniformizer D.uniformizer_irreducible.ne_zero i x j⟩
  have hv (j : ι) (y : L.normLattice D.uniformizer i) :
      D.uniformizer^(i+1) ∣ L.h (v j) y := L.scalarCoefficient_kernel_pairing D hinj b i x hp j y
  let z : ι → Fin n → O := fun j => b j • (fun k => algebraMap A O ((v j).val k))
  have hz : (∑ j, z j) = x.val := by
    ext k
    simpa [z, v, scalarCoefficient, Algebra.smul_def, mul_comm] using b.sum_repr (x.val k)
  have hpairs (j k : ι) : (algebraMap A O D.uniformizer)^(i+1) ∣
      (L.receivingLattice (E := E) hinj).h (z j) (z k) := by
    have hd := map_dvd (algebraMap A O) (hv j (v k))
    change (algebraMap A O D.uniformizer)^(i+1) ∣
      (L.receivingLattice (E := E) hinj).h
        (b j • (fun l => algebraMap A O ((v j).val l)))
        (b k • (fun l => algebraMap A O ((v k).val l)))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [L.receivingLattice_h_map]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by simpa only [map_pow] using hd) _) _
  have hcross := (L.receivingLattice (E := E) hinj).quadratic_sum_pairing_congruence
    ((algebraMap A O D.uniformizer)^(i+1)) Finset.univ z (fun j _ k _ => hpairs j k)
  rw [hz] at hcross
  have hsum : (2*(algebraMap A O D.uniformizer)^(i+1)) ∣
      ∑ j, (L.receivingLattice (E := E) hinj).Q (z j) := by
    convert dvd_sub hq hcross using 1
    ring
  let q : ι → A := fun j => L.integralQValue D.uniformizer i (v j)
  have hdiag (j : ι) : (L.receivingLattice (E := E) hinj).Q (z j) =
      algebraMap A O (2*D.uniformizer^i) * (q j • c j) := by
    change (L.receivingLattice (E := E) hinj).Q
      (b j • (fun k => algebraMap A O ((v j).val k))) = _
    rw [QuadraticMap.map_smul, L.receivingLattice_Q_map, ← L.integralQValue_spec D.uniformizer i (v j), hc]
    simp only [map_mul, Algebra.smul_def, Algebra.algebraMap_self_apply, pow_two, q]
    ring
  obtain ⟨a, ha⟩ := hsum
  have he : ∑ j, q j • c j = algebraMap A O D.uniformizer * a := by
    apply mul_left_cancel₀ (show algebraMap A O (2*D.uniformizer^i) ≠ 0 from
      fun h => (mul_ne_zero (two_ne_zero : (2:A) ≠ 0)
        (pow_ne_zero i D.uniformizer_irreducible.ne_zero)) (hinj (h.trans (map_zero _).symm)))
    calc
      algebraMap A O (2*D.uniformizer^i) * (∑ j, q j • c j) =
          ∑ j, (L.receivingLattice (E := E) hinj).Q (z j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => (hdiag j).symm)
      _ = (2*(algebraMap A O D.uniformizer)^(i+1))*a := ha
      _ = algebraMap A O (2*D.uniformizer^i) * (algebraMap A O D.uniformizer*a) := by
        rw [map_mul, map_ofNat, map_pow, pow_succ]; ring
  intro j
  refine ⟨(v j).property, (L.quadraticKernel_mem_iff_divisibility D i (v j)).mpr ⟨?_, hv j⟩⟩
  have hcoeff : q j = D.uniformizer * c.repr a j := by
    have h := congrArg (fun w => c.repr w j) he
    have hleft : c.repr (∑ k, q k • c k) j = q j := by
      simp [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, eq_comm]
    rw [hleft] at h
    have hr : algebraMap A O D.uniformizer * a = D.uniformizer • a := (Algebra.smul_def _ _).symm
    simpa only [hr, map_smul, Finsupp.smul_apply, smul_eq_mul] using h
  refine ⟨c.repr a j, ?_⟩
  rw [← L.integralQValue_spec D.uniformizer i (v j)]
  change (2*D.uniformizer^i)*q j = _
  rw [hcoeff, pow_succ]; ring
end LocalDensityMass.BasedLattice
