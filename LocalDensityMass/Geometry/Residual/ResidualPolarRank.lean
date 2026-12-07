import LocalDensityMass.Geometry.Residual.ResidualImage

/-! The polar-rank comparison in Proposition 7.3. The two reduced
pairings pull back to the same form on B_i/πB_i, including at a vertex. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "π" => D.uniformizer
local instance polarRankPairingModule : Module κ (L.PairingNondegenerateQuotient π i) :=
  L.pairingNondegenerateModule π i D.reduction D.reduction_kernel D.reduction_surjective
local instance polarRankNormImageModule : Module κ (L.NormImageQuotient D i) := L.normImageQuotientModule D i
local instance polarRankResidualModule : Module κ (L.Residual D i) := L.residualModule D i
local instance polarRankPreResidualModule : Module κ (L.PreResidual D i) := L.preResidualModule D i

private def preToResidual : L.PreResidual D i →ₗ[κ] L.Residual D i :=
  ResidueScalars.linear D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.piMultiple D i) (L.pi_smul_mem D i))
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.quadraticKernel D i)
      (fun x => L.piMultiple_le_quadraticKernel D i (L.pi_smul_mem D i x)))
    ((L.piMultiple D i).mapQ (L.quadraticKernel D i) LinearMap.id
      (L.piMultiple_le_quadraticKernel D i))

private def preToNormImage : L.PreResidual D i →ₗ[κ] L.NormImage D i :=
  (L.normImageEquiv D i).toLinearMap.comp
    (ResidueScalars.linear D.reduction D.reduction_surjective
      (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
        (L.piMultiple D i) (L.pi_smul_mem D i))
      (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
        (L.radicalNormIntersection D i)
        (fun x => L.piMultiple_le_radicalNormIntersection D i (L.pi_smul_mem D i x)))
      ((L.piMultiple D i).mapQ (L.radicalNormIntersection D i) LinearMap.id
        (L.piMultiple_le_radicalNormIntersection D i)))

private theorem preToResidual_surjective : Function.Surjective (L.preToResidual D i) := by
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) z
  exact ⟨Submodule.Quotient.mk x, rfl⟩

private theorem preToNormImage_surjective : Function.Surjective (L.preToNormImage D i) := by
  intro w
  obtain ⟨z, rfl⟩ := (L.normImageEquiv D i).surjective w
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (L.radicalNormIntersection D i) z
  exact ⟨Submodule.Quotient.mk x, rfl⟩

private theorem prePolar_pullback (x y : L.PreResidual D i) :
    (L.residualQuadratic D i).polarBilin (L.preToResidual D i x) (L.preToResidual D i y) =
      L.normImagePairing D i (L.preToNormImage D i x) (L.preToNormImage D i y) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (L.piMultiple D i) x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (L.piMultiple D i) y
  change QuadraticMap.polar (L.residualQuadratic D i) (Submodule.Quotient.mk a)
    (Submodule.Quotient.mk b) = D.reduction (L.integralPairingValue π i
      ⟨a.val, a.property.1⟩ ⟨b.val, b.property.1⟩)
  rw [L.residualQuadratic_polar_mk]
  congr 1
  apply mul_left_cancel₀ (pow_ne_zero i D.uniformizer_irreducible.ne_zero)
  rw [L.integralQuadratic_polar_spec, L.integralPairingValue_spec]

/-- The two genuine radical quotients, with no negative-vertex assumption. -/
def residualPolarQuotientEquivNormImage :
    (L.Residual D i ⧸ LinearMap.ker (L.residualQuadratic D i).polarBilin) ≃ₗ[κ]
      (L.NormImage D i ⧸ LinearMap.ker (L.normImagePairing D i)) := by
  let f := L.preToResidual D i
  let g := L.preToNormImage D i
  let B := (L.residualQuadratic D i).polarBilin
  let C := L.normImagePairing D i
  let p := B.ker.mkQ.comp f
  let q := C.ker.mkQ.comp g
  have hf := L.preToResidual_surjective D i
  have hg := L.preToNormImage_surjective D i
  have hp : Function.Surjective p := B.ker.mkQ_surjective.comp hf
  have hq : Function.Surjective q := C.ker.mkQ_surjective.comp hg
  have hk : p.ker = q.ker := by
    change (B.ker.mkQ.comp f).ker = (C.ker.mkQ.comp g).ker
    rw [LinearMap.ker_comp, LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.ker_mkQ]
    ext x
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
    constructor
    · intro hx z
      obtain ⟨y, rfl⟩ := hg z
      exact (L.prePolar_pullback D i x y).symm.trans (hx (f y))
    · intro hx z
      obtain ⟨y, rfl⟩ := hf z
      exact (L.prePolar_pullback D i x y).trans (hx (g y))
  exact (p.quotKerEquivOfSurjective hp).symm.trans
    ((Submodule.quotEquivOfEq p.ker q.ker hk).trans (q.quotKerEquivOfSurjective hq))

end LocalDensityMass.BasedLattice
