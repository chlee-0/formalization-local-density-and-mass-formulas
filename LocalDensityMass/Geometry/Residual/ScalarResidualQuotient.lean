import LocalDensityMass.Geometry.Kernel.SchemeKernel.UnramifiedQuadraticKernel
import LocalDensityMass.Geometry.Residual.ScalarResidualQuotientBasic

/-! Exact quotient transport through the scalar norm and kernel maps.
The quotient remains the whole quadratic kernel quotient, without saturation. -/
noncomputable section
open TensorProduct
namespace LocalDensityMass
universe u
namespace ScalarResidualQuotient
variable {A O M N : Type u} [CommRing A] [CommRing O] [Algebra A O]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module O N]
    [Module A N] [IsScalarTower A O N]
variable (Z : Submodule A M) (Z' : Submodule O N) (e : O ⊗[A] M ≃ₗ[O] N)
    (hZ : LinearMap.range (e.toLinearMap.comp (Z.subtype.baseChange O)) = Z')





end ScalarResidualQuotient
end LocalDensityMass

namespace LocalDensityMass.BasedLattice
open Module IsLocalRing
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
    {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)


/-- All intrinsic kernel tensor coefficients agree in the whole scalar lattice. -/
theorem localEtale_kernel_tensor_coordinates (i : ℕ)
    (w : O ⊗[A] L.quadraticKernel D i) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    (L.localEtaleNormEquiv D (O := O) i
      (((L.quadraticKernel D i).subtype.baseChange O) w)).val =
      L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i)
        ((L.quadraticKernelAmbientEquiv D i).baseChange A O _ _ w) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  induction w using TensorProduct.induction_on with
  | zero =>
    rw [LinearMap.map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    rfl
  | add w z hw hz =>
    rw [LinearMap.map_add, LinearEquiv.map_add, LinearEquiv.map_add, LinearMap.map_add]
    exact congrArg₂ (· + ·) hw hz
  | tmul a z => rfl

/-- Exact transport of the intrinsic quadratic kernel through the true norm equivalence. -/
theorem localEtale_kernel_norm_range (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    LinearMap.range ((L.localEtaleNormEquiv D (O := O) i).toLinearMap.comp
      ((L.quadraticKernel D i).subtype.baseChange O)) =
      (L.localEtaleLattice (O := O)).quadraticKernel (D.localEtaleBase O) i := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  let native := L.localEtaleLattice (O := O)
  let dn := D.localEtaleBase O
  let k := (L.quadraticKernelAmbientEquiv D i).baseChange A O _ _
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    have hx : (L.localEtaleNormEquiv D i (((L.quadraticKernel D i).subtype.baseChange O) w)).val ∈
        L.localEtaleQuadraticKernelAmbient D (O := O) i := by
      rw [L.localEtale_kernel_tensor_coordinates, ← L.localEtale_quadraticKernel_range]
      exact ⟨k w, rfl⟩
    obtain ⟨v, hv, he⟩ := hx
    exact (Subtype.ext he : v = _ ) ▸ hv
  · intro hx
    have ha : x.val ∈ L.localEtaleQuadraticKernelAmbient D (O := O) i := ⟨x, hx, rfl⟩
    rw [← L.localEtale_quadraticKernel_range] at ha
    obtain ⟨z, hz⟩ := ha
    refine ⟨k.symm z, Subtype.ext ?_⟩
    change (L.localEtaleNormEquiv D i (((L.quadraticKernel D i).subtype.baseChange O) (k.symm z))).val = x.val
    rw [L.localEtale_kernel_tensor_coordinates]
    exact (congrArg (L.scalarSubmoduleMap (O := O) (L.quadraticKernelAmbient D i))
      (k.apply_symm_apply z)).trans hz

/-- The same residual quotient has its full receiving integral tensor equivalence. -/
def localEtaleIntegralResidualEquiv (i : ℕ) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    O ⊗[A] L.Residual D i ≃ₗ[O]
      (L.localEtaleLattice (O := O)).Residual (D.localEtaleBase O) i := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : CharZero O := LocalEtaleLattice.charZero (A := A)
  letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
  exact ScalarResidualQuotient.quotientEquiv (L.quadraticKernel D i)
    ((L.localEtaleLattice (O := O)).quadraticKernel (D.localEtaleBase O) i)
    (L.localEtaleNormEquiv D i) (L.localEtale_kernel_norm_range D i)

/-- Every integral tensor representative retains the norm map. -/
theorem localEtaleIntegralResidualEquiv_tmul_mk (i : ℕ) (a : O) (x : L.normLattice D.uniformizer i) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
    letI : CharZero O := LocalEtaleLattice.charZero (A := A)
    letI : Finite (ResidueField O) := D.localEtaleResidueFinite O
    letI : Fintype (ResidueField O) := Fintype.ofFinite _
    letI : CharP (ResidueField O) 2 := D.localEtaleResidueCharP O
    L.localEtaleIntegralResidualEquiv D (O := O) i (a ⊗ₜ[A] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (L.localEtaleNormEquiv D (O := O) i (a ⊗ₜ[A] x)) := rfl
end LocalDensityMass.BasedLattice
