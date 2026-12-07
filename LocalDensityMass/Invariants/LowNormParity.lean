import LocalDensityMass.Geometry.Residual.ResidualImage

/-! The low-norm negative-vertex branches before the determinant classification.
Group inclusions give the parity/weight constraints. A shared represented
norm generator supplies integral image surjectivity. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)

/-- The existing π A_i⊆X_i also transports square-scaled norm groups. -/
theorem pi_sq_normGroup_mem_radical {b : A}
    (hb : b ∈ L.normGroup (L.pairingLattice D.uniformizer i)) :
    D.uniformizer^2*b ∈ L.normGroup (L.pairingRadicalLattice D.uniformizer i) := by
  have hS : L.scalarLattice (L.pairingLattice D.uniformizer i) D.uniformizer ≤
      L.pairingRadicalLattice D.uniformizer i := by
    rintro x ⟨y,hy,rfl⟩
    exact L.pairingRadicalLattice_smul_mem D.uniformizer i ⟨y,hy⟩
  exact L.normGroup_mono hS
    ((L.mem_normGroup_scalarLattice _ D.uniformizer _).mpr ⟨b,hb,rfl⟩)

theorem noVertex_excludes_shifted_norm_value (hi : ¬ L.VertexCondition D i)
    (k : ℕ) (hk : k+2 = D.ramificationIndex+i) :
    ¬ ∃ b ∈ L.normGroup (L.pairingLattice D.uniformizer i),
      IsDiscreteValuationRing.addVal A b = (k : ℕ∞) := by
  rintro ⟨b,hb,hv⟩
  apply hi
  apply (L.vertexCondition_iff_normGroup_value D i).mpr
  refine ⟨D.uniformizer^2*b,L.pi_sq_normGroup_mem_radical D i hb,?_⟩
  rw [IsDiscreteValuationRing.addVal_mul, D.uniformizer_irreducible.addVal_pow, hv]
  exact_mod_cast (by omega : 2+k = D.ramificationIndex+i)

/-- Natural boundaries are handled without interpreting a negative index. -/
theorem lowNorm_noVertex_gap_odd
    (hi : ¬ L.VertexCondition D i)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i) :
    (D.ramificationIndex+i-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i)%2 = 1 := by
  by_contra hn
  have hmod : (D.ramificationIndex+i-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i)%2 = 0 := by omega
  have hle : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i ≤ D.ramificationIndex+i-2 := by omega
  have hk : D.ramificationIndex+i-2+2 = D.ramificationIndex+i := by omega
  apply L.noVertex_excludes_shifted_norm_value D i hi _ hk
  apply (L.canonicalNormGroup_valuation_criterion D i _).mpr
  exact ⟨hle,Or.inl (by omega)⟩

theorem noVertex_weight_lower_bound (hi : ¬ L.VertexCondition D i) :
    D.ramificationIndex+i-1 ≤ L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i := by
  by_contra hn
  have hνω := L.canonicalNormExponent_le_weightExponent D.uniformizer D.uniformizer_irreducible i
  have hk : D.ramificationIndex+i-2+2 = D.ramificationIndex+i := by omega
  apply L.noVertex_excludes_shifted_norm_value D i hi _ hk
  apply (L.canonicalNormGroup_valuation_criterion D i _).mpr
  exact ⟨by omega,Or.inr (by omega)⟩

/-- Source occurrence gives the exact global scale, with Jordan data derived. -/
theorem scaleIdeal_eq_of_jordanScale (hi : i ∈ L.jordanScales D) :
    L.scaleIdeal (L.pairingLattice D.uniformizer i) = Ideal.span {D.uniformizer^i} := by
  let J := (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).toFiniteModularAssembly
  rw [L.jordanScales_eq D J] at hi
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
  rw [← hj]
  exact J.decomposition.occurring_scaleIdeal D.uniformizer D.uniformizer_irreducible.ne_zero J.scale J.modular j

theorem two_scaleIdeal_eq_of_jordanScale (hi : i ∈ L.jordanScales D) :
    Ideal.span {(2 : A)}*L.scaleIdeal (L.pairingLattice D.uniformizer i) =
      Ideal.span {D.uniformizer^(D.ramificationIndex+i)} := by
  rw [L.scaleIdeal_eq_of_jordanScale D i hi, Ideal.span_singleton_mul_span_singleton,
    D.two_eq, mul_assoc, ← pow_add, Ideal.span_singleton_mul_left_unit D.twoUnit.isUnit]

/-- Source low-norm negative vertex forces weight exactly 2 scale. -/
theorem lowNorm_noVertex_weight_eq_two_scale (hi : ¬ L.VertexCondition D i)
    (hocc : i ∈ L.jordanScales D)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i) :
    L.weightIdeal (L.pairingLattice D.uniformizer i) D.uniformizer =
      Ideal.span {(2 : A)}*L.scaleIdeal (L.pairingLattice D.uniformizer i) := by
  have hodd := L.lowNorm_noVertex_gap_odd D i hi hν
  have hlow := L.noVertex_weight_lower_bound D i hi
  have hu := L.canonical_weightExponent_bound D i (L.scaleIdeal_eq_of_jordanScale D i hocc)
  rw [← L.canonicalWeightExponent_spec] at hu
  have hupper : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i ≤ D.ramificationIndex+i := by exact_mod_cast hu
  by_contra hne
  have hp := L.canonicalWeight_parity_of_ne_two_scale D i hne
  have hneq : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i ≠ D.ramificationIndex+i := by
    intro heq
    apply hne
    rw [L.canonicalWeightIdeal_eq D.uniformizer D.uniformizer_irreducible i,heq,
      L.two_scaleIdeal_eq_of_jordanScale D i hocc]
  omega

theorem lowNorm_noVertex_weightExponent_eq (hi : ¬ L.VertexCondition D i)
    (hocc : i ∈ L.jordanScales D)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i) :
    L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i = D.ramificationIndex+i := by
  have h := congrArg (DVR.idealExponent D.uniformizer D.uniformizer_irreducible)
    ((L.lowNorm_noVertex_weight_eq_two_scale D i hi hocc hν).trans
      (L.two_scaleIdeal_eq_of_jordanScale D i hocc))
  change L.weightExponent (L.pairingLattice D.uniformizer i) D.uniformizer D.uniformizer_irreducible = _ at h
  rw [← L.canonicalWeightExponent_spec, DVR.idealExponent_span_pow] at h
  exact_mod_cast h

local instance : Module κ (L.NormImageQuotient D i) := L.normImageQuotientModule D i
local instance : Module κ (L.PairingNondegenerateQuotient D.uniformizer i) :=
  L.pairingNondegenerateModule D.uniformizer i D.reduction D.reduction_kernel D.reduction_surjective

/-- A shared represented norm generator gives the full image, using
only the displayed norm equality and weight ideal, not an image certificate. -/
theorem normImage_eq_top_of_equalNorm_weight
    (hν : L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i =
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i)
    (hW : L.weightIdeal (L.pairingLattice D.uniformizer i) D.uniformizer =
      Ideal.span {2*D.uniformizer^i}) : L.normImage D i = ⊤ := by
  obtain ⟨g,hg⟩ := L.pairingRadicalLattice_exists_represented_normGenerator
    D.uniformizer D.uniformizer_irreducible i
  have hN : L.normIdeal (L.pairingRadicalLattice D.uniformizer i) =
      L.normIdeal (L.pairingLattice D.uniformizer i) := by
    rw [L.radicalNormIdeal_eq D.uniformizer D.uniformizer_irreducible i,
      L.canonicalNormIdeal_eq D.uniformizer D.uniformizer_irreducible i,hν]
  have hgen : L.IsNormGenerator (L.pairingLattice D.uniformizer i) (L.Q g) :=
    ⟨L.normGroup_mono (L.pairingRadicalLattice_le D.uniformizer i) hg.1,hg.2.trans hN⟩
  apply LinearMap.range_eq_top.mpr
  intro z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective
    ((L.pairingRadicalLattice D.uniformizer i).comap (L.pairingLattice D.uniformizer i).subtype) z
  obtain ⟨t,w,hw,heq⟩ :=
    (L.normGroupDecomposition_of_generator (L.pairingLattice D.uniformizer i) D hgen (L.Q x)).mp
      ⟨x,0,by simp,by simp⟩
  let y : L.pairingRadicalLattice D.uniformizer i := t • g
  have hyQ : L.Q y = L.Q g*t^2 := by
    change L.Q (t • (g : Fin n → A)) = _
    rw [L.Q.map_smul]
    simp only [smul_eq_mul]
    ring
  have hdiff : L.Q x - L.Q y = w := by rw [hyQ,heq]; ring
  have hwdiv : 2*D.uniformizer^i ∣ w := Ideal.mem_span_singleton.mp (hW ▸ hw)
  have hqx : D.uniformizer^i ∣ L.Q x := x.property x.val
  have hxy : 2*D.uniformizer^i ∣ 2*L.h x y := mul_dvd_mul_left 2 (x.property y.val)
  have hsum : L.Q (x.val+y.val) = 2*L.Q x-w+2*L.h x y := by
    rw [QuadraticMap.map_add L.Q, L.Q_polar]
    rw [← hdiff]
    ring
  have hB : x.val+y.val ∈ L.normLattice D.uniformizer i := by
    refine ⟨(L.pairingLattice D.uniformizer i).add_mem x.property y.property.1,?_⟩
    rw [hsum]
    exact dvd_add (dvd_sub (mul_dvd_mul_left 2 hqx) hwdiv) hxy
  refine ⟨Submodule.Quotient.mk ⟨x.val+y.val,hB⟩,?_⟩
  rw [L.normImageInclusion_mk]
  apply (Submodule.Quotient.eq _).mpr
  change x.val+y.val-x.val ∈ L.pairingRadicalLattice D.uniformizer i
  simpa only [add_sub_cancel_left] using y.property

/-- Source low-norm equal-generator case derives W=A_i/X_i internally. -/
theorem lowNorm_noVertex_equalNorm_image_eq_top (hi : ¬ L.VertexCondition D i)
    (hocc : i ∈ L.jordanScales D)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (heq : L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i =
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i) : L.normImage D i = ⊤ := by
  apply L.normImage_eq_top_of_equalNorm_weight D i heq
  rw [L.lowNorm_noVertex_weight_eq_two_scale D i hi hocc hν,
    L.scaleIdeal_eq_of_jordanScale D i hocc, Ideal.span_singleton_mul_span_singleton]

/-- A full negative-vertex image has even constituent rank; only this branch
uses its proved nondegenerate alternating pairing. -/
theorem jordanRank_even_of_noVertex_image_eq_top (hi : ¬ L.VertexCondition D i)
    (hW : L.normImage D i = ⊤) : Even (L.jordanRank D i) := by
  letI := L.normImage_finiteDimensional D i
  have hAlt : (L.normImagePairing D i).IsAlt := by
    intro x
    rw [L.normImagePairing_eq_polar D i hi]
    exact Quadratic.polar_isAlt (L.normImageQuadratic D i hi) x
  have hev := Alternating.even_finrank hAlt
    (L.normImagePairing_nondegenerate_of_eq_top D i hW)
  have he := (LinearEquiv.ofTop (L.normImage D i) hW).finrank_eq.trans
    (L.canonicalPairingQuotient_finrank i D)
  rwa [he] at hev

/-- Source low-norm equal-generator branch has dim V_i=n_i and is even. -/
theorem lowNorm_noVertex_equalNorm_dimension (hi : ¬ L.VertexCondition D i)
    (hocc : i ∈ L.jordanScales D)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (heq : L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i =
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    L.residualDimension D i = L.jordanRank D i ∧ Even (L.residualDimension D i) := by
  have hW := L.lowNorm_noVertex_equalNorm_image_eq_top D i hi hocc hν heq
  have hd := L.residualDimension_eq_jordanRank_of_normImage_eq_top D i hi hW
  exact ⟨hd,hd ▸ L.jordanRank_even_of_noVertex_image_eq_top D i hi hW⟩

end LocalDensityMass.BasedLattice
