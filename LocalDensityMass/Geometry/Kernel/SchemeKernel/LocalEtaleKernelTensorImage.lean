import LocalDensityMass.Geometry.Kernel.SchemeKernel.QuadraticKernelAmbientBasic
import LocalDensityMass.Geometry.Kernel.SchemeKernel.LocalEtaleKernelCoefficients

/-! Exact local-etale kernel tensor images, using norm equivalence
and the both-condition coefficient theorem. No old kernel action,
range proof, scalar alias or carrier formulation is imported. -/
noncomputable section
open Module TensorProduct IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Both kernel conditions survive in the receiving kernel.
Every receiving polar test is reached through the whole norm equivalence. -/
theorem localEtale_kernel_mapped_mem (i : ℕ) (v : L.normLattice D.uniformizer i)
    (hv : v ∈ L.quadraticKernel D i) :
    (fun k => algebraMap A O (v.val k)) ∈ L.localEtaleQuadraticKernelAmbient D (O := O) i := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  let hinj := LocalEtaleLattice.scalarInjective (A := A) (O := O)
  let vO : native.normLattice dn.uniformizer i :=
    ⟨fun k => algebraMap A O (v.val k),
      L.receivingLattice_norm_map_mem (E := FractionRing O) hinj D.uniformizer i v⟩
  change vO.val ∈ native.quadraticKernelAmbient dn i
  refine ⟨vO, ?_, rfl⟩
  apply (native.quadraticKernel_mem_iff_divisibility dn i vO).mpr
  obtain ⟨hq, hp⟩ := (L.quadraticKernel_mem_iff_divisibility D i v).mp hv
  constructor
  · have h := map_dvd (algebraMap A O) hq
    change (2*(algebraMap A O D.uniformizer)^(i+1)) ∣
      (L.receivingLattice (E := FractionRing O) hinj).Q
        (fun k => algebraMap A O (v.val k))
    rw [L.receivingLattice_Q_map (E := FractionRing O) hinj]
    simpa only [map_mul, map_ofNat, map_pow] using h
  · have hall : ∀ w : O ⊗[A] L.normLattice D.uniformizer i,
        (algebraMap A O D.uniformizer)^(i+1) ∣
          native.h vO.val (L.scalarSubmoduleMap _ w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w z hw hz =>
        simpa only [map_add] using dvd_add hw hz
      | tmul a y =>
        have h := map_dvd (algebraMap A O) (hp y)
        have hvec : L.scalarSubmoduleMap _ (a ⊗ₜ[A] y) =
            a • (fun k => algebraMap A O (y.val k)) := by
          ext k
          simp only [scalarSubmoduleMap_tmul, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hvec, map_smul]
        change (algebraMap A O D.uniformizer)^(i+1) ∣
          a * (L.receivingLattice (E := FractionRing O) hinj).h
            (fun k => algebraMap A O (v.val k)) (fun k => algebraMap A O (y.val k))
        rw [L.receivingLattice_h_map (E := FractionRing O) hinj]
        exact dvd_mul_of_dvd_right (by simpa only [map_pow] using h) a
    intro y
    obtain ⟨w, hw⟩ := (L.localEtaleNormEquiv D (O := O) i).surjective y
    have hw' : L.scalarSubmoduleMap (O := O) (L.normLattice D.uniformizer i) w = y.val :=
      congrArg Subtype.val hw
    change (algebraMap A O D.uniformizer)^(i+1) ∣ native.h vO.val y.val
    rw [← hw']
    exact hall w

/-- Both inclusions give the same unsaturated tensor image for every
index, using coefficients rather than a received kernel certificate. -/
theorem localEtale_kernel_tensor_range (i : ℕ) :
    LinearMap.range (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)) =
      L.localEtaleQuadraticKernelAmbient D (O := O) i := by
  classical
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  letI : Module.Free A O := inferInstance
  letI : Fintype (Module.Free.ChooseBasisIndex A O) := Fintype.ofFinite _
  let b := Module.Free.chooseBasis A O
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  let hinj := LocalEtaleLattice.scalarInjective (A := A) (O := O)
  apply le_antisymm
  · rintro x ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using (L.localEtaleQuadraticKernelAmbient D (O := O) i).zero_mem
    | add w z hw hz => simpa only [map_add] using (L.localEtaleQuadraticKernelAmbient D (O := O) i).add_mem hw hz
    | tmul a v =>
      rw [L.scalarSubmoduleMap_tmul]
      have hs : (fun k => algebraMap A O (v.val k) * a) =
          a • (fun k => algebraMap A O (v.val k)) := by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hs]
      apply (L.localEtaleQuadraticKernelAmbient D (O := O) i).smul_mem a
      obtain ⟨v0, hv0, he⟩ := v.property
      change v0.val = v.val at he
      rw [← he]
      exact L.localEtale_kernel_mapped_mem D i v0 hv0
  · intro x hx
    change x ∈ native.quadraticKernelAmbient dn i at hx
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨hq, hp⟩ := (native.quadraticKernel_mem_iff_divisibility dn i v).mp hv
    have hp0 (y : L.normLattice D.uniformizer i) :
        (algebraMap A O D.uniformizer)^(i+1) ∣
          native.h v (fun k => algebraMap A O (y.val k)) :=
      hp ⟨fun k => algebraMap A O (y.val k),
        L.receivingLattice_norm_map_mem (E := FractionRing O) hinj D.uniformizer i y⟩
    have hd := L.localEtale_kernel_coefficients D b i v hq hp0
    choose hmem hkernel using hd
    let z : Module.Free.ChooseBasisIndex A O → L.quadraticKernelAmbient D i :=
      fun j => ⟨L.scalarCoefficient b v.val j, ⟨⟨_, hmem j⟩, hkernel j, rfl⟩⟩
    refine ⟨∑ j, b j ⊗ₜ[A] z j, ?_⟩
    ext k
    simp only [map_sum, scalarSubmoduleMap_tmul, Finset.sum_apply, z, scalarCoefficient]
    simpa [Algebra.smul_def] using b.sum_repr (v.val k)
end LocalDensityMass.BasedLattice
