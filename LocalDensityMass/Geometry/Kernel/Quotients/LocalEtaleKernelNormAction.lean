import LocalDensityMass.Geometry.Kernel.SchemeKernel.LocalEtaleKernelTensorImage
import LocalDensityMass.Foundations.LatticeTheory.NormImageTransport

/-! Restrict the same norm action to the exact tensor image of the
intrinsic quadratic kernel. Both Q and polar conditions are retained
through the integral-isometry kernel map; both matrices remain. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Ambient Z_i inclusion into the same B_i. -/
def kernelAmbientToNorm (i : ℕ) :
    L.quadraticKernelAmbient D i →ₗ[A] L.normLattice D.uniformizer i where
  toFun z := ⟨z.val, by
    obtain ⟨v, hv, he⟩ := z.property
    change v.val = z.val at he
    exact he ▸ v.property⟩
  map_add' x y := Subtype.ext rfl
  map_smul' a x := Subtype.ext rfl

variable {O : Type u} [CommRing O] [Algebra A O] [Module.Finite A O]
  [Algebra.Etale A O] [IsLocalRing O]

/-- Exact image of the kernel inclusion after scalar extension. -/
def tensorKernelNormImage (i : ℕ) : Submodule O (O ⊗[A] L.normLattice D.uniformizer i) :=
  LinearMap.range ((L.kernelAmbientToNorm D i).baseChange O)

/-- The whole inclusion square commutes on every tensor. -/
theorem tensorKernelNormImage_coordinates (i : ℕ)
    (w : O ⊗[A] L.quadraticKernelAmbient D i) :
    L.scalarSubmoduleMap (O := O) (L.normLattice D.uniformizer i)
        ((L.kernelAmbientToNorm D i).baseChange O w) =
      L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => simp only [map_add, hw, hz]
  | tmul a z =>
    rw [LinearMap.baseChange_tmul, scalarSubmoduleMap_tmul, scalarSubmoduleMap_tmul]
    rfl

/-- flatness/injectivity compares the exact image in B_i with its entire
ambient coordinate image. No supplied equality or preservation certificate. -/
theorem tensorKernelNormImage_mem_iff_coordinates (i : ℕ)
    (w : O ⊗[A] L.normLattice D.uniformizer i) :
    w ∈ L.tensorKernelNormImage D (O := O) i ↔
      L.scalarSubmoduleMap (O := O) (L.normLattice D.uniformizer i) w ∈
        LinearMap.range (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, (L.tensorKernelNormImage_coordinates D i z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
    exact (L.tensorKernelNormImage_coordinates D i z).trans hz

/-- A local-etale point preserves the entire intrinsic kernel
image, using both quadratic/polar conditions and the isometry. -/
theorem localEtalePoint_kernel_image (i : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (v : Fin n → O)
    (hv : v ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i))) :
    p.matrix *ᵥ v ∈ LinearMap.range
      (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  let q := L.localEtalePointEquiv (O := O) p
  let e := native.originalPointIsometry q
  rw [L.localEtale_kernel_tensor_range D i] at hv ⊢
  change v ∈ native.quadraticKernelAmbient dn i at hv
  change p.matrix *ᵥ v ∈ native.quadraticKernelAmbient dn i
  obtain ⟨v0, hv0, rfl⟩ := hv
  refine ⟨e.normEquiv dn.uniformizer i v0, ?_, ?_⟩
  · rw [← e.quadraticKernel dn i]
    exact ⟨v0, hv0, rfl⟩
  · change native.originalPointIsometry q v0.val = p.matrix *ᵥ v0.val
    rw [native.originalPointIsometry_apply]
    exact congrArg (fun M => M *ᵥ v0.val) (L.localEtalePointEquiv_coordinates (O := O) p).1

/-- Both inverse matrices identify the same entire kernel image. -/
theorem localEtalePoint_kernel_image_iff (i : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (v : Fin n → O) :
    p.matrix *ᵥ v ∈ LinearMap.range
        (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)) ↔
      v ∈ LinearMap.range (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)) := by
  constructor
  · intro h
    have h' := L.localEtalePoint_kernel_image D i p⁻¹ (p.matrix *ᵥ v) h
    change p.inverse *ᵥ (p.matrix *ᵥ v) ∈ _ at h'
    rw [Matrix.mulVec_mulVec, p.inverse_mul, Matrix.one_mulVec] at h'
    exact h'
  · exact L.localEtalePoint_kernel_image D i p v

/-- Same norm action preserves and reflects exact tensor-kernel membership. -/
theorem localEtaleNormPointAction_kernel_iff (i : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (w : O ⊗[A] L.normLattice D.uniformizer i) :
    L.localEtaleNormPointAction D i p w ∈ L.tensorKernelNormImage D i ↔
      w ∈ L.tensorKernelNormImage D i := by
  simp only [L.tensorKernelNormImage_mem_iff_coordinates D i,
    L.localEtaleNormPointAction_coordinates D i p]
  exact L.localEtalePoint_kernel_image_iff D i p _

/-- The inverse of that same norm action retains the exact tensor kernel. -/
theorem localEtaleNormPointAction_symm_kernel_iff (i : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (w : O ⊗[A] L.normLattice D.uniformizer i) :
    (L.localEtaleNormPointAction D i p).symm w ∈ L.tensorKernelNormImage D i ↔
      w ∈ L.tensorKernelNormImage D i := by
  have h := L.localEtaleNormPointAction_kernel_iff D i p
    ((L.localEtaleNormPointAction D i p).symm w)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The linear restriction of the same norm action to its exact kernel
image. Its inverse is the inverse norm action, not a received model. -/
def localEtaleKernelNormAction (i : ℕ) (p : NaiveOrthogonal.Point L.gram O) :
    L.tensorKernelNormImage D (O := O) i ≃ₗ[O] L.tensorKernelNormImage D (O := O) i := by
  let f := L.localEtaleNormPointAction D i p
  exact
    { toFun := fun w => ⟨f w, (L.localEtaleNormPointAction_kernel_iff D i p w).mpr w.property⟩
      invFun := fun w => ⟨f.symm w, (L.localEtaleNormPointAction_symm_kernel_iff D i p w).mpr w.property⟩
      left_inv := fun w => Subtype.ext (f.symm_apply_apply w)
      right_inv := fun w => Subtype.ext (f.apply_symm_apply w)
      map_add' := fun x y => Subtype.ext (f.map_add x y)
      map_smul' := fun a x => Subtype.ext (f.map_smul a x) }

/-- Both entire coordinate laws of the restricted action are the same
forward/inverse matrices on every tensor-kernel vector. -/
theorem localEtaleKernelNormAction_coordinates (i : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (w : L.tensorKernelNormImage D (O := O) i) :
    L.scalarSubmoduleMap (L.normLattice D.uniformizer i)
        (L.localEtaleKernelNormAction D i p w).val =
        p.matrix *ᵥ L.scalarSubmoduleMap (L.normLattice D.uniformizer i) w.val ∧
      L.scalarSubmoduleMap (L.normLattice D.uniformizer i)
        ((L.localEtaleKernelNormAction D i p).symm w).val =
        p.inverse *ᵥ L.scalarSubmoduleMap (L.normLattice D.uniformizer i) w.val := by
  exact ⟨L.localEtaleNormPointAction_coordinates D i p w.val,
    L.localEtaleNormPointAction_symm_coordinates D i p w.val⟩
end LocalDensityMass.BasedLattice
