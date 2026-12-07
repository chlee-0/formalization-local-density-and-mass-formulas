import LocalDensityMass.Invariants.LowNormParity

/-! The strict primed-norm branch has a codimension-one residue image.
The Q/pi^nu reduction supplies its square-root linear functional;
norm-group decomposition supplies kernel representatives in B_i. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {κ M : Type*} [Field κ] [Fintype κ] [CharP κ 2]
    [AddCommGroup M] [Module κ M]

/-- Finite characteristic-two scalars derive the square-root automorphism. -/
def squareRootEquiv : κ ≃+* κ :=
  (RingEquiv.ofBijective (frobenius κ 2)
    ⟨frobenius_inj κ 2,Finite.surjective_of_injective (frobenius_inj κ 2)⟩).symm

@[simp] theorem squareRootEquiv_sq (x : κ) :
    (squareRootEquiv x)^2 = x :=
  (RingEquiv.ofBijective (frobenius κ 2)
    ⟨frobenius_inj κ 2,Finite.surjective_of_injective (frobenius_inj κ 2)⟩).apply_symm_apply x

end LocalDensityMass.Quadratic

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)

/-- Integral value of Q/pi^nu on A_i, with norm divisibility derived. -/
def normLayerValue (x : L.pairingLattice D.uniformizer i) : A :=
  Classical.choose (Ideal.mem_span_singleton.mp
    (L.canonicalNormIdeal_eq D.uniformizer D.uniformizer_irreducible i ▸
      L.norm_mem_normIdeal (L.pairingLattice D.uniformizer i) x))

theorem normLayerValue_spec (x : L.pairingLattice D.uniformizer i) :
    D.uniformizer^(L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i)*
      L.normLayerValue D i x = L.Q x :=
  (Classical.choose_spec (Ideal.mem_span_singleton.mp
    (L.canonicalNormIdeal_eq D.uniformizer D.uniformizer_irreducible i ▸
      L.norm_mem_normIdeal (L.pairingLattice D.uniformizer i) x))).symm

theorem normLayerValue_reduction_zero_iff (x : L.pairingLattice D.uniformizer i) :
    D.reduction (L.normLayerValue D i x) = 0 ↔
      D.uniformizer^(L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i+1) ∣ L.Q x := by
  rw [← RingHom.mem_ker, D.reduction_kernel, Ideal.mem_span_singleton]
  rw [← L.normLayerValue_spec D i x, pow_succ]
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ D.uniformizer_irreducible.ne_zero)).symm

theorem normLayerValue_reduction_add
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (x y : L.pairingLattice D.uniformizer i) :
    D.reduction (L.normLayerValue D i (x+y)) =
      D.reduction (L.normLayerValue D i x)+D.reduction (L.normLayerValue D i y) := by
  have hp : D.uniformizer^(L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i+1) ∣
      2*L.h x y := by
    have ht : D.uniformizer^(D.ramificationIndex+i) ∣ 2*D.uniformizer^i := by
      refine ⟨(D.twoUnit : A),?_⟩
      rw [D.two_eq,pow_add]
      ring
    exact (pow_dvd_pow _ (by omega)).trans (ht.trans (mul_dvd_mul_left 2 (x.property y.val)))
  obtain ⟨c,hc⟩ := hp
  have he : L.normLayerValue D i (x+y)-L.normLayerValue D i x-L.normLayerValue D i y = D.uniformizer*c := by
    apply mul_left_cancel₀ (pow_ne_zero _ D.uniformizer_irreducible.ne_zero)
    rw [mul_sub,mul_sub,L.normLayerValue_spec,L.normLayerValue_spec,L.normLayerValue_spec]
    have hq := L.Q_polar x y
    change L.Q (x+y)-L.Q x-L.Q y = 2*L.h x y at hq
    change L.Q (x.val+y.val)-L.Q x-L.Q y = _
    rw [hq,hc,pow_succ,mul_assoc]
  have hz : D.reduction (L.normLayerValue D i (x+y)-L.normLayerValue D i x-L.normLayerValue D i y) = 0 := by
    rw [he,map_mul,D.reduction_uniformizer,zero_mul]
  simp only [map_sub] at hz
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hz)).trans (add_comm _ _)

theorem normLayerValue_smul (a : A) (x : L.pairingLattice D.uniformizer i) :
    L.normLayerValue D i (a • x) = a^2*L.normLayerValue D i x := by
  apply mul_left_cancel₀ (pow_ne_zero _ D.uniformizer_irreducible.ne_zero)
  rw [L.normLayerValue_spec]
  change L.Q (a • x.val) = _
  rw [L.Q.map_smul,smul_eq_mul,← L.normLayerValue_spec D i x]
  ring

/-- Square-root of norm-layer reduction, initially A-linear. -/
def normLayerLinearA
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i) :
    letI := Module.compHom κ D.reduction;
    L.pairingLattice D.uniformizer i →ₗ[A] κ := by
  letI := Module.compHom κ D.reduction
  refine {
    toFun := fun x => Quadratic.squareRootEquiv (D.reduction (L.normLayerValue D i x))
    map_add' := ?_
    map_smul' := ?_ }
  · intro x y
    rw [L.normLayerValue_reduction_add D i hν,map_add]
  · intro a x
    apply frobenius_inj κ 2
    change (Quadratic.squareRootEquiv (D.reduction (L.normLayerValue D i (a • x))))^2 =
      (D.reduction a * Quadratic.squareRootEquiv (D.reduction (L.normLayerValue D i x)))^2
    rw [mul_pow,Quadratic.squareRootEquiv_sq,Quadratic.squareRootEquiv_sq,
      L.normLayerValue_smul,map_mul,map_pow]

@[simp] theorem normLayerLinearA_sq
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (x : L.pairingLattice D.uniformizer i) :
    (L.normLayerLinearA D i hν x)^2 = D.reduction (L.normLayerValue D i x) :=
  Quadratic.squareRootEquiv_sq _



local instance : Module κ (L.PairingNondegenerateQuotient D.uniformizer i) :=
  L.pairingNondegenerateModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective

/-- Strict primed norm makes the norm-layer functional vanish on X_i. -/
theorem normLayerLinearA_radical_zero
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i)
    (x : L.pairingRadicalLattice D.uniformizer i) :
    L.normLayerLinearA D i hν ⟨x.val,x.property.1⟩ = 0 := by
  apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
  rw [L.normLayerLinearA_sq,L.normLayerValue_reduction_zero_iff]
  have hx := L.norm_mem_normIdeal (L.pairingRadicalLattice D.uniformizer i) x
  rw [L.radicalNormIdeal_eq D.uniformizer D.uniformizer_irreducible i,Ideal.mem_span_singleton] at hx
  exact (pow_dvd_pow _ (by omega)).trans hx

/-- A-linear descent, before restoring the canonical κ scalars. -/
def normLayerFunctionalA
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    letI := Module.compHom κ D.reduction;
    L.PairingNondegenerateQuotient D.uniformizer i →ₗ[A] κ := by
  letI := Module.compHom κ D.reduction
  exact ((L.pairingRadicalLattice D.uniformizer i).comap (L.pairingLattice D.uniformizer i).subtype).liftQ
    (L.normLayerLinearA D i hν)
    (by intro x hx; exact L.normLayerLinearA_radical_zero D i hν hstrict ⟨x.val,hx⟩)

/-- Genuine κ-linear norm-layer functional on A_i/X_i. -/
def normLayerFunctional
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    L.PairingNondegenerateQuotient D.uniformizer i →ₗ[κ] κ := by
  letI := Module.compHom κ D.reduction
  let f := L.normLayerFunctionalA D i hν hstrict
  refine { toFun := f, map_add' := f.map_add, map_smul' := ?_ }
  intro a z
  obtain ⟨b,rfl⟩ := D.reduction_surjective a
  change f (D.reduction b • z) = D.reduction b * f z
  rw [show D.reduction b • z = b • z from ResidueScalars.module_map_smul
    D.reduction D.reduction_surjective
      (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
        ((L.pairingRadicalLattice D.uniformizer i).comap (L.pairingLattice D.uniformizer i).subtype)
        (fun x => L.pairingPiMultiple_le_X D.uniformizer i ⟨x,rfl⟩)) b z]
  exact f.map_smul b z

@[simp] theorem normLayerFunctional_sq_mk
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i)
    (x : L.pairingLattice D.uniformizer i) :
    (L.normLayerFunctional D i hν hstrict (Submodule.Quotient.mk x))^2 =
      D.reduction (L.normLayerValue D i x) := L.normLayerLinearA_sq D i hν x

theorem normLayerFunctional_surjective
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    Function.Surjective (L.normLayerFunctional D i hν hstrict) := by
  obtain ⟨g,hg⟩ := L.pairingLattice_exists_represented_normGenerator D.uniformizer D.uniformizer_irreducible i
  have hv := hg.valuation L _ D.uniformizer D.uniformizer_irreducible
  rw [← L.canonicalNormExponent_spec] at hv
  let z : L.PairingNondegenerateQuotient D.uniformizer i := Submodule.Quotient.mk g
  have hz : L.normLayerFunctional D i hν hstrict z ≠ 0 := by
    intro he
    have hq : D.reduction (L.normLayerValue D i g) = 0 := by
      rw [← L.normLayerFunctional_sq_mk D i hν hstrict g]
      rw [show L.normLayerFunctional D i hν hstrict (Submodule.Quotient.mk g) = 0 from he]
      simp
    have hd := (L.normLayerValue_reduction_zero_iff D i g).mp hq
    have hb := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
    rw [D.uniformizer_irreducible.addVal_pow,hv] at hb
    have : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i+1 ≤
        L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i := by exact_mod_cast hb
    omega
  intro a
  refine ⟨(a/L.normLayerFunctional D i hν hstrict z) • z,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hz]

/-- A vanishing norm layer forces the square coefficient into pi A. -/
theorem normGroup_squareCoefficient_pi_dvd
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (g x : L.pairingLattice D.uniformizer i)
    (hg : L.IsNormGenerator (L.pairingLattice D.uniformizer i) (L.Q g))
    (hx : D.uniformizer^(L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i+1) ∣ L.Q x)
    (t w : A) (hwdiv : 2*D.uniformizer^i ∣ w) (heq : L.Q x=L.Q g*t^2+w) :
    D.uniformizer ∣ t := by
  have hwt : D.uniformizer^(L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i+1) ∣ w := by
    have hd : D.uniformizer^(D.ramificationIndex+i) ∣ 2*D.uniformizer^i := by
      refine ⟨(D.twoUnit : A),?_⟩
      rw [D.two_eq,pow_add]
      ring
    exact (pow_dvd_pow _ (by omega)).trans (hd.trans hwdiv)
  have hgt : D.uniformizer^(L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i+1) ∣ L.Q g*t^2 := by
    rw [← sub_eq_iff_eq_add.mpr heq]
    exact dvd_sub hx hwt
  have hv := hg.valuation L _ D.uniformizer D.uniformizer_irreducible
  rw [← L.canonicalNormExponent_spec] at hv
  have hb := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hgt
  rw [D.uniformizer_irreducible.addVal_pow,IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_pow,hv] at hb
  by_contra hn
  have ht0 : IsDiscreteValuationRing.addVal A t = 0 := by
    apply ENat.lt_one_iff_eq_zero.mp
    apply lt_of_not_ge
    intro ht
    apply hn
    apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
    rwa [IsDiscreteValuationRing.addVal_uniformizer D.uniformizer_irreducible]
  simp only [ht0,nsmul_zero,add_zero] at hb
  have : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i+1 ≤
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i := by exact_mod_cast hb
  omega

/-- Image equals the norm-layer hyperplane; approximation inputs are derived. -/
theorem normImage_eq_normLayerFunctional_ker
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i)
    (hW : L.weightIdeal (L.pairingLattice D.uniformizer i) D.uniformizer = Ideal.span {2*D.uniformizer^i}) :
    L.normImage D i = LinearMap.ker (L.normLayerFunctional D i hν hstrict) := by
  apply le_antisymm
  · rintro z ⟨b,rfl⟩
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.radicalNormIntersection D i) b
    rw [L.normImageInclusion_mk]
    apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
    rw [L.normLayerFunctional_sq_mk,L.normLayerValue_reduction_zero_iff]
    have ht : D.uniformizer^(D.ramificationIndex+i) ∣ 2*D.uniformizer^i := by
      refine ⟨(D.twoUnit : A),?_⟩
      rw [D.two_eq,pow_add]
      ring
    exact (pow_dvd_pow _ (by omega)).trans (ht.trans x.property.2)
  · intro z hz
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective
      ((L.pairingRadicalLattice D.uniformizer i).comap (L.pairingLattice D.uniformizer i).subtype) z
    have hq : D.reduction (L.normLayerValue D i x) = 0 := by
      rw [← L.normLayerFunctional_sq_mk D i hν hstrict x]
      rw [LinearMap.mem_ker.mp hz]
      simp
    have hx := (L.normLayerValue_reduction_zero_iff D i x).mp hq
    obtain ⟨g,hg⟩ := L.pairingLattice_exists_represented_normGenerator D.uniformizer D.uniformizer_irreducible i
    obtain ⟨t,w,hw,heq⟩ :=
      (L.normGroupDecomposition_of_generator (L.pairingLattice D.uniformizer i) D hg (L.Q x)).mp
        ⟨x,0,by simp,by simp⟩
    have hwdiv := Ideal.mem_span_singleton.mp (hW ▸ hw)
    have htdiv : D.uniformizer ∣ t :=
      L.normGroup_squareCoefficient_pi_dvd D i hν g x hg hx t w hwdiv heq
    let y : L.pairingLattice D.uniformizer i := t • g
    have hyX : y.val ∈ L.pairingRadicalLattice D.uniformizer i := by
      obtain ⟨c,rfl⟩ := htdiv
      simpa [y,mul_smul] using L.pairingRadicalLattice_smul_mem D.uniformizer i (c • g)
    have hyQ : L.Q y = L.Q g*t^2 := by
      change L.Q (t • g.val) = _
      rw [L.Q.map_smul,smul_eq_mul]
      ring
    have hsum : L.Q (x.val+y.val) = 2*L.Q x-w+2*L.h x y := by
      rw [QuadraticMap.map_add L.Q,L.Q_polar,hyQ]
      rw [heq]
      ring
    have hB : x.val+y.val ∈ L.normLattice D.uniformizer i := by
      refine ⟨(L.pairingLattice D.uniformizer i).add_mem x.property y.property,?_⟩
      rw [hsum]
      exact dvd_add (dvd_sub (mul_dvd_mul_left 2 (x.property x.val)) hwdiv)
        (mul_dvd_mul_left 2 (x.property y.val))
    refine ⟨Submodule.Quotient.mk ⟨x.val+y.val,hB⟩,?_⟩
    rw [L.normImageInclusion_mk]
    apply (Submodule.Quotient.eq _).mpr
    change x.val+y.val-x.val ∈ L.pairingRadicalLattice D.uniformizer i
    simpa only [add_sub_cancel_left] using hyX



/-- The strict negative-vertex image is a genuine hyperplane, including rank one. -/
theorem strictNormImage_finrank_add_one (hi : ¬ L.VertexCondition D i)
    (hocc : i ∈ L.jordanScales D)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    Module.finrank κ (L.NormImage D i)+1 = L.jordanRank D i := by
  letI := L.pairingNondegenerate_finiteDimensional i D
  have hW : L.weightIdeal (L.pairingLattice D.uniformizer i) D.uniformizer =
      Ideal.span {2*D.uniformizer^i} := by
    rw [L.lowNorm_noVertex_weight_eq_two_scale D i hi hocc hν,
      L.scaleIdeal_eq_of_jordanScale D i hocc,Ideal.span_singleton_mul_span_singleton]
  have hk := L.normImage_eq_normLayerFunctional_ker D i hν hstrict hW
  have hf := (L.normLayerFunctional D i hν hstrict).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (L.normLayerFunctional_surjective D i hν hstrict),
    finrank_top,Module.finrank_self,← hk,L.canonicalPairingQuotient_finrank i D] at hf
  change Module.finrank κ ↥(L.normImage D i)+1 = L.jordanRank D i
  omega

local instance : Module κ (L.Residual D i) := L.residualModule D i

/-- The residual dimension loss is the quadratic-radical dimension. -/
theorem residualDimension_add_normImageRadical (hi : ¬ L.VertexCondition D i) :
    L.residualDimension D i+Module.finrank κ (Quadratic.radical (L.normImageQuadratic D i hi)) =
      Module.finrank κ (L.NormImage D i) := by
  letI := L.normImage_finiteDimensional D i
  have hf := (Quadratic.radical (L.normImageQuadratic D i hi)).finrank_quotient_add_finrank
  rw [(L.normImageRadicalEquivResidual D i hi).finrank_eq] at hf
  exact hf

end LocalDensityMass.BasedLattice

namespace LocalDensityMass.Quadratic
variable {κ V : Type*} [Field κ] [Fintype κ] [CharP κ 2]
    [AddCommGroup V] [Module κ V] [FiniteDimensional κ V]
variable (B : LinearMap.BilinForm κ V) (W : Submodule κ V) (Q : QuadraticForm κ W)

/-- The polar radical embeds in the ambient orthogonal space. -/
def polarIntoOrthogonal (hs : B.IsSymm)
    (hp : ∀ x y : W, B x.val y.val = QuadraticMap.polar Q x y) :
    polarRadical Q →ₗ[κ] B.orthogonal W where
  toFun x := ⟨x.val.val,by
    intro y hy
    change B y x.val.val = 0
    rw [hs.eq y x.val.val,hp x.val ⟨y,hy⟩]
    exact LinearMap.congr_fun x.property ⟨y,hy⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype κ] [CharP κ 2] [FiniteDimensional κ V] in
theorem polarIntoOrthogonal_injective (hs : B.IsSymm)
    (hp : ∀ x y : W, B x.val y.val = QuadraticMap.polar Q x y) :
    Function.Injective (polarIntoOrthogonal B W Q hs hp) := by
  intro x y h
  have he : x.val.val = y.val.val := congrArg (fun z : B.orthogonal W => z.val) h
  exact Subtype.ext (Subtype.ext he)

omit [Fintype κ] [CharP κ 2] in
/-- A hyperplane's restricted polar has dimension at most one in its kernel. -/
theorem polarRadical_finrank_le_one_of_hyperplane
    (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hp : ∀ x y : W, B x.val y.val = QuadraticMap.polar Q x y)
    (hW : Module.finrank κ W+1 = Module.finrank κ V) :
    Module.finrank κ (polarRadical Q) ≤ 1 := by
  have hl := LinearMap.finrank_le_finrank_of_injective
    (polarIntoOrthogonal_injective B W Q hs hp)
  have hd := B.finrank_orthogonal hB W
  have ho : Module.finrank κ (B.orthogonal W) = 1 := by omega
  rwa [ho] at hl

omit [Fintype κ] in
/-- Even-dimensional hyperplanes have nondegenerate alternating restriction. -/
theorem radical_eq_bot_of_hyperplane_even
    (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hp : ∀ x y : W, B x.val y.val = QuadraticMap.polar Q x y)
    (hW : Module.finrank κ W+1 = Module.finrank κ V)
    (heven : Even (Module.finrank κ W)) : radical Q = ⊥ := by
  have hl := polarRadical_finrank_le_one_of_hyperplane B W Q hB hs hp hW
  obtain ⟨C,hC⟩ := (polarRadical Q).exists_isCompl
  have he := Alternating.even_finrank_of_isCompl_ker (polar_isAlt Q) hC.symm
  have hd := Submodule.finrank_add_eq_of_isCompl hC
  obtain ⟨a,ha⟩ := heven
  obtain ⟨c,hc⟩ := he
  have hz : Module.finrank κ (polarRadical Q) = 0 := by omega
  have hr : polarRadical Q = ⊥ := Submodule.finrank_eq_zero.mp hz
  apply bot_unique
  intro x hx
  have hp0 : x ∈ polarRadical Q := LinearMap.mem_ker.mpr (LinearMap.ext hx.2)
  rw [hr] at hp0
  exact hp0

end LocalDensityMass.Quadratic

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local instance : Module κ (L.PairingNondegenerateQuotient D.uniformizer i) :=
  L.pairingNondegenerateModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective
local instance : Module κ (L.Residual D i) := L.residualModule D i

/-- The strict-branch polar kernel has dimension at most one, without asserting it is zero. -/
theorem strictNormImage_polarRadical_finrank_le_one (hi : ¬ L.VertexCondition D i)
    (hocc : i ∈ L.jordanScales D)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    Module.finrank κ (Quadratic.polarRadical (L.normImageQuadratic D i hi)) ≤ 1 := by
  letI := L.pairingNondegenerate_finiteDimensional i D
  let B := L.pairingNondegenerateForm D.uniformizer i D.reduction D.reduction_kernel
    D.reduction_surjective D.uniformizer_irreducible.ne_zero
  have hs : B.IsSymm := L.quotientPairing_symmetric D.uniformizer i D.reduction
    D.reduction_kernel D.reduction_surjective D.uniformizer_irreducible.ne_zero _ le_rfl _
  exact Quadratic.polarRadical_finrank_le_one_of_hyperplane B (L.normImage D i)
    (L.normImageQuadratic D i hi)
    (L.pairingNondegenerateForm_nondegenerate D.uniformizer i D.reduction D.reduction_kernel
      D.reduction_surjective D.uniformizer_irreducible.ne_zero) hs
    (L.normImagePairing_eq_polar D i hi)
    (by rw [L.canonicalPairingQuotient_finrank i D]
        exact L.strictNormImage_finrank_add_one D i hi hocc hν hstrict)

/-- The strict branch loses either one or two dimensions; no determinant criterion is assumed. -/
theorem strictNormImage_residualDimension_alternatives (hi : ¬ L.VertexCondition D i)
    (hocc : i ∈ L.jordanScales D)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    L.residualDimension D i+1 = L.jordanRank D i ∨
      L.residualDimension D i+2 = L.jordanRank D i := by
  letI := L.normImage_finiteDimensional D i
  have hle : Quadratic.radical (L.normImageQuadratic D i hi) ≤
      Quadratic.polarRadical (L.normImageQuadratic D i hi) := by
    intro x hx
    exact LinearMap.mem_ker.mpr (LinearMap.ext hx.2)
  have hl := (Submodule.finrank_mono hle).trans
    (L.strictNormImage_polarRadical_finrank_le_one D i hi hocc hν hstrict)
  have hd := L.residualDimension_add_normImageRadical D i hi
  have hw := L.strictNormImage_finrank_add_one D i hi hocc hν hstrict
  change Module.finrank κ (Quadratic.radical (L.normImageQuadratic D i hi)) ≤ 1 at hl
  change L.residualDimension D i+Module.finrank κ (Quadratic.radical (L.normImageQuadratic D i hi)) =
    Module.finrank κ (L.NormImage D i) at hd
  omega

/-- Odd constituent rank in the strict branch gives even residual dimension. -/
theorem strictNormImage_dimension_of_odd_rank (hi : ¬ L.VertexCondition D i)
    (hocc : i ∈ L.jordanScales D)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i)
    (hodd : Odd (L.jordanRank D i)) :
    L.residualDimension D i+1 = L.jordanRank D i ∧ Even (L.residualDimension D i) := by
  letI := L.pairingNondegenerate_finiteDimensional i D
  letI := L.normImage_finiteDimensional D i
  let B := L.pairingNondegenerateForm D.uniformizer i D.reduction D.reduction_kernel
    D.reduction_surjective D.uniformizer_irreducible.ne_zero
  have hs : B.IsSymm := L.quotientPairing_symmetric D.uniformizer i D.reduction
    D.reduction_kernel D.reduction_surjective D.uniformizer_irreducible.ne_zero _ le_rfl _
  have hW := L.strictNormImage_finrank_add_one D i hi hocc hν hstrict
  have heven : Even (Module.finrank κ (L.NormImage D i)) := by
    obtain ⟨a,ha⟩ := hodd
    refine ⟨a,?_⟩
    omega
  have hr := Quadratic.radical_eq_bot_of_hyperplane_even B (L.normImage D i)
    (L.normImageQuadratic D i hi)
    (L.pairingNondegenerateForm_nondegenerate D.uniformizer i D.reduction D.reduction_kernel
      D.reduction_surjective D.uniformizer_irreducible.ne_zero) hs
    (L.normImagePairing_eq_polar D i hi)
    (by rw [L.canonicalPairingQuotient_finrank i D]; exact hW) heven
  have hd := L.residualDimension_add_normImageRadical D i hi
  rw [hr,finrank_bot,add_zero] at hd
  exact ⟨hd ▸ hW,hd ▸ heven⟩

end LocalDensityMass.BasedLattice
