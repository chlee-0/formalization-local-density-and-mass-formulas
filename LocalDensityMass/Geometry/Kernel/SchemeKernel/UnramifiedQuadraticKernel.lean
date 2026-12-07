import LocalDensityMass.Geometry.Kernel.SchemeKernel.LinearAlgebraUnramifiedQuadraticKernel
import LocalDensityMass.Geometry.Kernel.SchemeKernel.QuadraticKernelAmbientBasic

/-! The same Z_i has its exact unsaturated unramified tensor image.
Local fields, residue structures and squared bases are constructed. -/
noncomputable section
open Module TensorProduct IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

variable {O : Type u} [CommRing O] [Algebra A O] [IsLocalRing O]
    [Module.Finite A O] [Algebra.Etale A O]

/-- Both kernel conditions imply both receiving conditions. -/
theorem localEtale_quadraticKernel_map_mem (i : ℕ) (v : L.normLattice D.uniformizer i)
    (hv : v ∈ L.quadraticKernel D i) :
    (fun k => algebraMap A O (v.val k)) ∈ L.localEtaleQuadraticKernelAmbient D (O := O) i := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  letI : Module.Free A O := inferInstance
  letI : Fintype (Module.Free.ChooseBasisIndex A O) := Fintype.ofFinite _
  letI : Finite (ResidueField A) := D.canonicalResidueFinite
  letI : CharP (ResidueField A) 2 := D.canonicalResidueCharP
  let b := Module.Free.chooseBasis A O
  let c := EtaleSquareBasis.squareBasis b
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  let vO : native.normLattice dn.uniformizer i :=
    ⟨fun k => algebraMap A O (v.val k),
      L.receivingLattice_norm_map_mem (E := FractionRing O) LocalEtaleLattice.scalarInjective D.uniformizer i v⟩
  change vO.val ∈ native.quadraticKernelAmbient dn i
  refine ⟨vO, ?_, rfl⟩
  apply (native.quadraticKernel_mem_iff_divisibility dn i vO).mpr
  obtain ⟨hq, hp⟩ := (L.quadraticKernel_mem_iff_divisibility D i v).mp hv
  constructor
  · have h := map_dvd (algebraMap A O) hq
    change (2*(algebraMap A O D.uniformizer)^(i+1)) ∣
      (L.receivingLattice (E := FractionRing O) LocalEtaleLattice.scalarInjective).Q
        (fun k => algebraMap A O (v.val k))
    rw [L.receivingLattice_Q_map (E := FractionRing O) LocalEtaleLattice.scalarInjective]
    simpa only [map_mul, map_ofNat, map_pow] using h
  · intro y
    change (algebraMap A O D.uniformizer)^(i+1) ∣ native.h vO y
    rw [native.h_symmetric.eq]
    rw [← map_pow]
    apply (basis_scalar_dvd_iff b (D.uniformizer^(i+1)) _).mpr
    intro j
    change D.uniformizer^(i+1) ∣ b.repr
      ((L.receivingLattice (E := FractionRing O) LocalEtaleLattice.scalarInjective).h y
        (fun k => algebraMap A O (v.val k))) j
    rw [L.scalarCoefficient_pairing (E := FractionRing O) LocalEtaleLattice.scalarInjective b y v j]
    rw [L.h_symmetric.eq]
    exact hp ⟨L.scalarCoefficient b y.val j,
      L.scalarCoefficient_norm_mem (E := FractionRing O) LocalEtaleLattice.scalarInjective b c
        (EtaleSquareBasis.squareBasis_apply b) D.uniformizer D.uniformizer_irreducible.ne_zero i y j⟩

/-- Exact Z_i′=image(O tensor_A Z_i) for every index. No saturation. -/
theorem localEtale_quadraticKernel_range (i : ℕ) :
    LinearMap.range (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)) =
      L.localEtaleQuadraticKernelAmbient D (O := O) i := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  letI : Module.Free A O := inferInstance
  letI : Fintype (Module.Free.ChooseBasisIndex A O) := Fintype.ofFinite _
  letI : Finite (ResidueField A) := D.canonicalResidueFinite
  letI : CharP (ResidueField A) 2 := D.canonicalResidueCharP
  let b := Module.Free.chooseBasis A O
  let c := EtaleSquareBasis.squareBasis b
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  apply le_antisymm
  · intro x hx
    obtain ⟨w, rfl⟩ := hx
    induction w using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using (L.localEtaleQuadraticKernelAmbient D (O := O) i).zero_mem
    | add w z hw hz => simpa only [map_add] using (L.localEtaleQuadraticKernelAmbient D (O := O) i).add_mem hw hz
    | tmul a v =>
      rw [L.scalarSubmoduleMap_tmul]
      have hs : (fun k => algebraMap A O (v.val k) * a) =
          a • (fun k => algebraMap A O (v.val k)) := by
        ext k
        simp [Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hs]
      apply (L.localEtaleQuadraticKernelAmbient D (O := O) i).smul_mem a
      obtain ⟨v0, hv0, he⟩ := v.property
      change v0.val = v.val at he
      rw [← he]
      exact L.localEtale_quadraticKernel_map_mem D i v0 hv0
  · intro x hx
    change x ∈ native.quadraticKernelAmbient dn i at hx
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨hq, hp⟩ := (native.quadraticKernel_mem_iff_divisibility dn i v).mp hv
    have hp0 (y : L.normLattice D.uniformizer i) :
        (algebraMap A O D.uniformizer)^(i+1) ∣
          native.h v (fun k => algebraMap A O (y.val k)) :=
      hp ⟨fun k => algebraMap A O (y.val k),
        L.receivingLattice_norm_map_mem (E := FractionRing O) LocalEtaleLattice.scalarInjective D.uniformizer i y⟩
    have hd := L.scalarCoefficient_kernel_mem D (E := FractionRing O)
      LocalEtaleLattice.scalarInjective b c (EtaleSquareBasis.squareBasis_apply b) i v hq hp0
    choose hmem hkernel using hd
    let z : Module.Free.ChooseBasisIndex A O → L.quadraticKernelAmbient D i :=
      fun j => ⟨L.scalarCoefficient b v.val j, ⟨⟨_, hmem j⟩, hkernel j, rfl⟩⟩
    refine ⟨∑ j, b j ⊗ₜ[A] z j, ?_⟩
    ext k
    simp only [map_sum, scalarSubmoduleMap_tmul, Finset.sum_apply, z, scalarCoefficient]
    simpa [Algebra.smul_def] using b.sum_repr (v.val k)

/-- The whole tensor kernel and the receiving kernel are genuinely linearly equivalent. -/
def localEtaleQuadraticKernelEquiv (i : ℕ) :
    O ⊗[A] L.quadraticKernelAmbient D i ≃ₗ[O] L.localEtaleQuadraticKernelAmbient D (O := O) i := by
  let f := (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)).codRestrict
    (L.localEtaleQuadraticKernelAmbient D (O := O) i) (fun w => by
      rw [← L.localEtale_quadraticKernel_range D i]
      exact ⟨w, rfl⟩)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact L.scalarSubmoduleMap_injective (L.quadraticKernelAmbient D i) (congrArg Subtype.val h)
  · intro x
    have hx : x.val ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)) := by
      simpa only [L.localEtale_quadraticKernel_range D i] using x.property
    obtain ⟨w, hw⟩ := hx
    exact ⟨w, Subtype.ext hw⟩

/-- All kernel tensor vectors have their integral matrix coordinates. -/
theorem localEtaleQuadraticKernelEquiv_coordinates (i : ℕ)
    (w : O ⊗[A] L.quadraticKernelAmbient D i) :
    (L.localEtaleQuadraticKernelEquiv D (O := O) i w).val =
      L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i) w := rfl
end LocalDensityMass.BasedLattice
