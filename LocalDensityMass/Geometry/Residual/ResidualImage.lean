import LocalDensityMass.Invariants.VertexParity

/-! The image W of B_i in A_i/X_i and its quadratic radical quotient.
Normalize Q by 2*pi^i and h by pi^i before reduction. The negative vertex
condition is retained exactly where quadratic descent requires it. -/
noncomputable section

namespace LocalDensityMass.ResidueScalars
variable {A κ M N : Type*} [CommRing A] [CommRing κ]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]

/-- Upgrade an A-linear map between residue-descended modules. -/
def linear (ρ : A →+* κ) (hρ : Function.Surjective ρ)
    (hkM : ∀ a : A, ρ a = 0 → ∀ x : M, a • x = 0)
    (hkN : ∀ a : A, ρ a = 0 → ∀ x : N, a • x = 0) (f : M →ₗ[A] N) :
    letI := module ρ hρ hkM;
    letI := module ρ hρ hkN;
    M →ₗ[κ] N := by
  letI := module ρ hρ hkM
  letI := module ρ hρ hkN
  refine { toFun := f, map_add' := f.map_add, map_smul' := ?_ }
  intro a x
  obtain ⟨c,rfl⟩ := hρ a
  change f (ρ c • x) = ρ c • f x
  rw [show ρ c • x = c • x from module_map_smul ρ hρ hkM c x,
    show ρ c • f x = c • f x from module_map_smul ρ hρ hkN c (f x)]
  exact f.map_smul c x

end LocalDensityMass.ResidueScalars

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)

abbrev NormImageQuotient := (L.normLattice D.uniformizer i) ⧸ L.radicalNormIntersection D i

def normImageQuotientModule : Module κ (L.NormImageQuotient D i) :=
  ResidueScalars.module D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (L.radicalNormIntersection D i)
      (fun x => L.piMultiple_le_radicalNormIntersection D i (L.pi_smul_mem D i x)))

/-- Integral inclusion induces the quotient map with its denominator. -/
def normImageInclusionA : L.NormImageQuotient D i →ₗ[A]
    L.PairingNondegenerateQuotient D.uniformizer i :=
  (L.radicalNormIntersection D i).mapQ
    ((L.pairingRadicalLattice D.uniformizer i).comap (L.pairingLattice D.uniformizer i).subtype)
    (Submodule.inclusion (L.normLattice_le_pairingLattice D.uniformizer i))
    (by intro x hx; exact hx)

def normImageInclusion :
    letI := L.normImageQuotientModule D i;
    letI := L.pairingNondegenerateModule D.uniformizer i D.reduction
      D.reduction_kernel D.reduction_surjective;
    L.NormImageQuotient D i →ₗ[κ] L.PairingNondegenerateQuotient D.uniformizer i :=
  ResidueScalars.linear D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (L.radicalNormIntersection D i)
      (fun x => L.piMultiple_le_radicalNormIntersection D i (L.pi_smul_mem D i x)))
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      ((L.pairingRadicalLattice D.uniformizer i).comap (L.pairingLattice D.uniformizer i).subtype)
      (fun x => L.pairingPiMultiple_le_X D.uniformizer i ⟨x,rfl⟩)) (L.normImageInclusionA D i)

@[simp] theorem normImageInclusion_mk (x : L.normLattice D.uniformizer i) :
    L.normImageInclusion D i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨x.val,x.property.1⟩ : L.pairingLattice D.uniformizer i) := rfl

theorem normImageInclusion_injective : Function.Injective (L.normImageInclusion D i) := by
  change Function.Injective (L.normImageInclusionA D i)
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro z hz
  change z = 0
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.radicalNormIntersection D i) z
  change Submodule.Quotient.mk
    (⟨x.val,x.property.1⟩ : L.pairingLattice D.uniformizer i) = 0 at hz
  have hx := (Submodule.Quotient.mk_eq_zero
    ((L.pairingRadicalLattice D.uniformizer i).comap (L.pairingLattice D.uniformizer i).subtype)).mp hz
  change x.val ∈ L.pairingRadicalLattice D.uniformizer i at hx
  exact (Submodule.Quotient.mk_eq_zero (L.radicalNormIntersection D i)).mpr hx

local instance : Module κ (L.NormImageQuotient D i) := L.normImageQuotientModule D i
local instance : Module κ (L.PairingNondegenerateQuotient D.uniformizer i) :=
  L.pairingNondegenerateModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective

/-- The κ-linear image W in A_i/X_i, without a vertex hypothesis. -/
def normImage : Submodule κ (L.PairingNondegenerateQuotient D.uniformizer i) :=
  LinearMap.range (L.normImageInclusion D i)

abbrev NormImage := ↥(L.normImage D i)

/-- The image quotient has exactly the image coordinates. -/
def normImageEquiv : L.NormImageQuotient D i ≃ₗ[κ] L.NormImage D i :=
  LinearEquiv.ofInjective (L.normImageInclusion D i) (L.normImageInclusion_injective D i)

@[simp] theorem normImageEquiv_coe (x : L.NormImageQuotient D i) :
    (L.normImageEquiv D i x : L.PairingNondegenerateQuotient D.uniformizer i) =
      L.normImageInclusion D i x := rfl

/-- The descended Q is κ-quadratic with residue scalars. -/
def noVertexQuadratic (hi : ¬ L.VertexCondition D i) :
    QuadraticForm κ (L.NormImageQuotient D i) :=
  ResidueScalars.quadratic D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (L.radicalNormIntersection D i)
      (fun x => L.piMultiple_le_radicalNormIntersection D i (L.pi_smul_mem D i x))) (L.noVertexQuadraticA D i hi)

@[simp] theorem noVertexQuadratic_mk (hi : ¬ L.VertexCondition D i)
    (x : L.normLattice D.uniformizer i) :
    L.noVertexQuadratic D i hi (Submodule.Quotient.mk x) =
      D.reduction (L.integralQValue D.uniformizer i x) := rfl

/-- The quadratic form on W, retaining the negative vertex condition. -/
def normImageQuadratic (hi : ¬ L.VertexCondition D i) : QuadraticForm κ (L.NormImage D i) :=
  (L.noVertexQuadratic D i hi).comp (L.normImageEquiv D i).symm.toLinearMap

@[simp] theorem normImageQuadratic_equiv (hi : ¬ L.VertexCondition D i)
    (x : L.NormImageQuotient D i) :
    L.normImageQuadratic D i hi (L.normImageEquiv D i x) = L.noVertexQuadratic D i hi x := by
  simp [normImageQuadratic]

/-- Source W inherits the normalized h pairing. -/
def normImagePairing : LinearMap.BilinForm κ (L.NormImage D i) :=
  (L.pairingNondegenerateForm D.uniformizer i D.reduction D.reduction_kernel
    D.reduction_surjective D.uniformizer_irreducible.ne_zero).restrict (L.normImage D i)

/-- This is the quadratic polar, not a separately supplied form. -/
theorem normImagePairing_eq_polar (hi : ¬ L.VertexCondition D i) :
    ∀ x y, L.normImagePairing D i x y =
      QuadraticMap.polar (L.normImageQuadratic D i hi) x y := by
  intro x y
  obtain ⟨x,rfl⟩ := (L.normImageEquiv D i).surjective x
  obtain ⟨y,rfl⟩ := (L.normImageEquiv D i).surjective y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.radicalNormIntersection D i) x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (L.radicalNormIntersection D i) y
  have heq : L.integralPairingValue D.uniformizer i ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩ =
      (L.integralQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero).polarBilin x y := by
    apply mul_left_cancel₀ (pow_ne_zero i D.uniformizer_irreducible.ne_zero)
    rw [L.integralPairingValue_spec, L.integralQuadratic_polar_spec]
  change D.reduction (L.integralPairingValue D.uniformizer i
    ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩) = _
  rw [heq]
  simp only [QuadraticMap.polar, ← map_add, ← Submodule.Quotient.mk_add, normImageQuadratic_equiv,
    noVertexQuadratic_mk, QuadraticMap.polarBilin_apply_apply, integralQuadratic_apply,
    map_sub]

/-- Quotient map to B_i/Z_i, initially retaining A scalars. -/
def imageToResidualA (hi : ¬ L.VertexCondition D i) :
    L.NormImageQuotient D i →ₗ[A] L.Residual D i :=
  (L.radicalNormIntersection D i).mapQ (L.quadraticKernel D i) LinearMap.id
    (L.radicalNormIntersection_le_quadraticKernel D i hi)

local instance : Module κ (L.Residual D i) := L.residualModule D i

def imageToResidual (hi : ¬ L.VertexCondition D i) :
    L.NormImageQuotient D i →ₗ[κ] L.Residual D i :=
  ResidueScalars.linear D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (L.radicalNormIntersection D i)
      (fun x => L.piMultiple_le_radicalNormIntersection D i (L.pi_smul_mem D i x)))
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (L.quadraticKernel D i)
      (fun x => L.piMultiple_le_quadraticKernel D i (L.pi_smul_mem D i x))) (L.imageToResidualA D i hi)

@[simp] theorem imageToResidual_mk (hi : ¬ L.VertexCondition D i)
    (x : L.normLattice D.uniformizer i) :
    L.imageToResidual D i hi (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

theorem imageToResidual_surjective (hi : ¬ L.VertexCondition D i) :
    Function.Surjective (L.imageToResidual D i hi) := by
  intro z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) z
  exact ⟨Submodule.Quotient.mk x,rfl⟩

theorem noVertex_mem_radical_iff (hi : ¬ L.VertexCondition D i)
    (x : L.normLattice D.uniformizer i) :
    Submodule.Quotient.mk x ∈ Quadratic.radical (L.noVertexQuadratic D i hi) ↔
      x ∈ L.quadraticKernel D i := by
  letI := Module.compHom κ D.reduction
  change Submodule.Quotient.mk x ∈ Quadratic.radical (L.noVertexQuadraticA D i hi) ↔ _
  change x ∈ (Quadratic.radical (L.noVertexQuadraticA D i hi)).comap
    (L.radicalNormIntersection D i).mkQ ↔ _
  rw [show (Quadratic.radical (L.noVertexQuadraticA D i hi)).comap
    (L.radicalNormIntersection D i).mkQ = L.quadraticKernel D i from
      Quadratic.radical_quotient_comap _ _ _]

theorem imageToResidual_ker (hi : ¬ L.VertexCondition D i) :
    LinearMap.ker (L.imageToResidual D i hi) = Quadratic.radical (L.noVertexQuadratic D i hi) := by
  ext z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.radicalNormIntersection D i) z
  simp only [LinearMap.mem_ker, imageToResidual_mk, Submodule.Quotient.mk_eq_zero,
    L.noVertex_mem_radical_iff D i hi]

/-- The image-to-residual map, not a supplied quotient identification. -/
def normImageToResidual (hi : ¬ L.VertexCondition D i) :
    L.NormImage D i →ₗ[κ] L.Residual D i :=
  (L.imageToResidual D i hi).comp (L.normImageEquiv D i).symm.toLinearMap

theorem normImageToResidual_surjective (hi : ¬ L.VertexCondition D i) :
    Function.Surjective (L.normImageToResidual D i hi) :=
  (L.imageToResidual_surjective D i hi).comp (L.normImageEquiv D i).symm.surjective

theorem normImageQuadratic_polar (hi : ¬ L.VertexCondition D i) (x y : L.NormImage D i) :
    QuadraticMap.polar (L.normImageQuadratic D i hi) x y =
      QuadraticMap.polar (L.noVertexQuadratic D i hi)
        ((L.normImageEquiv D i).symm x) ((L.normImageEquiv D i).symm y) := by
  simp only [normImageQuadratic, QuadraticMap.polar, QuadraticMap.comp_apply,
    LinearEquiv.coe_coe, map_add]

theorem normImageToResidual_ker (hi : ¬ L.VertexCondition D i) :
    LinearMap.ker (L.normImageToResidual D i hi) =
      Quadratic.radical (L.normImageQuadratic D i hi) := by
  ext x
  change L.imageToResidual D i hi ((L.normImageEquiv D i).symm x) = 0 ↔ _
  rw [← LinearMap.mem_ker, L.imageToResidual_ker D i hi]
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    intro y
    rw [L.normImageQuadratic_polar D i hi]
    exact hx.2 _
  · intro hx
    refine ⟨hx.1,?_⟩
    intro y
    have hh := hx.2 (L.normImageEquiv D i y)
    rw [L.normImageQuadratic_polar D i hi] at hh
    simpa only [LinearEquiv.symm_apply_apply] using hh

/-- The source radical quotient of W is genuinely κ-linearly equivalent to V_i. -/
def normImageRadicalEquivResidual (hi : ¬ L.VertexCondition D i) :
    (L.NormImage D i ⧸ Quadratic.radical (L.normImageQuadratic D i hi)) ≃ₗ[κ]
      L.Residual D i :=
  (Submodule.quotEquivOfEq _ _ (L.normImageToResidual_ker D i hi).symm).trans
    ((L.normImageToResidual D i hi).quotKerEquivOfSurjective
      (L.normImageToResidual_surjective D i hi))

@[simp] theorem normImageRadicalEquivResidual_mk (hi : ¬ L.VertexCondition D i)
    (x : L.NormImage D i) :
    L.normImageRadicalEquivResidual D i hi (Submodule.Quotient.mk x) =
      L.normImageToResidual D i hi x := rfl

/-- The equivalence preserves the normalized quadratic forms. -/
theorem normImageRadicalEquivResidual_quadratic (hi : ¬ L.VertexCondition D i) :
    ∀ z, L.residualQuadratic D i (L.normImageRadicalEquivResidual D i hi z) =
      Quadratic.quotient (L.normImageQuadratic D i hi)
        (Quadratic.radical (L.normImageQuadratic D i hi)) le_rfl z := by
  intro z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨x,rfl⟩ := (L.normImageEquiv D i).surjective x
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.radicalNormIntersection D i) x
  simp only [normImageRadicalEquivResidual_mk, normImageToResidual, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, imageToResidual_mk,
    L.residualQuadratic_mk, Quadratic.quotient_mk, normImageQuadratic_equiv,
    noVertexQuadratic_mk]

theorem normImage_finiteDimensional : FiniteDimensional κ (L.NormImage D i) := by
  letI := L.pairingNondegenerate_finiteDimensional i D
  infer_instance

/-- If the image fills A_i/X_i, its restricted pairing is nondegenerate. -/
theorem normImagePairing_nondegenerate_of_eq_top (hW : L.normImage D i = ⊤) :
    (L.normImagePairing D i).Nondegenerate := by
  let b := L.pairingNondegenerateForm D.uniformizer i D.reduction D.reduction_kernel
    D.reduction_surjective D.uniformizer_irreducible.ne_zero
  have hnd := L.pairingNondegenerateForm_nondegenerate D.uniformizer i D.reduction
    D.reduction_kernel D.reduction_surjective D.uniformizer_irreducible.ne_zero
  refine ⟨?_,?_⟩
  · intro x hx
    apply Subtype.ext
    apply hnd.1 x.val
    intro y
    have hy : y ∈ L.normImage D i := by rw [hW]; trivial
    exact hx ⟨y,hy⟩
  · intro y hy
    apply Subtype.ext
    apply hnd.2 y.val
    intro x
    have hx : x ∈ L.normImage D i := by rw [hW]; trivial
    exact hy ⟨x,hx⟩

theorem normImageQuadratic_radical_eq_bot_of_eq_top (hi : ¬ L.VertexCondition D i)
    (hW : L.normImage D i = ⊤) : Quadratic.radical (L.normImageQuadratic D i hi) = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply (L.normImagePairing_nondegenerate_of_eq_top D i hW).1 x
  intro y
  rw [L.normImagePairing_eq_polar D i hi]
  exact hx.2 y

/-- Full-image residuals have exactly the intrinsic constituent rank. -/
theorem residualDimension_eq_jordanRank_of_normImage_eq_top (hi : ¬ L.VertexCondition D i)
    (hW : L.normImage D i = ⊤) : L.residualDimension D i = L.jordanRank D i := by
  let e := (L.normImageRadicalEquivResidual D i hi).symm.trans
    ((Quadratic.radical (L.normImageQuadratic D i hi)).quotEquivOfEqBot
      (L.normImageQuadratic_radical_eq_bot_of_eq_top D i hi hW))
  have he := (e.trans (LinearEquiv.ofTop (L.normImage D i) hW)).finrank_eq
  exact he.trans (L.canonicalPairingQuotient_finrank i D)

theorem normImage_eq_top_of_canonicalNorm_bound
    (hbound : D.ramificationIndex+i ≤
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    L.normImage D i = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective
    ((L.pairingRadicalLattice D.uniformizer i).comap (L.pairingLattice D.uniformizer i).subtype) z
  have hx : x.val ∈ L.normLattice D.uniformizer i := by
    rw [L.normLattice_eq_pairing_of_canonicalNorm_bound D i hbound]
    exact x.property
  refine ⟨Submodule.Quotient.mk ⟨x.val,hx⟩,?_⟩
  rw [L.normImageInclusion_mk]

/-- Source high-norm negative-vertex branch: dim V_i = n_i. -/
theorem residualDimension_eq_jordanRank_of_canonicalNorm_bound
    (hbound : D.ramificationIndex+i ≤
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i)
    (hi : ¬ L.VertexCondition D i) : L.residualDimension D i = L.jordanRank D i :=
  L.residualDimension_eq_jordanRank_of_normImage_eq_top D i hi
    (L.normImage_eq_top_of_canonicalNorm_bound D i hbound)

end LocalDensityMass.BasedLattice
