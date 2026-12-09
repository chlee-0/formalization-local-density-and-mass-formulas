import LocalDensityMass.Foundations.LatticeTheory.ModularNormalization
import LocalDensityMass.Foundations.LatticeTheory.StrictNormImage

/-! Selected-constituent residual transport. The ambient form remains
h and Q=h(x,x); no normal-form or classification certificate is used. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ} {L : BasedLattice A F n}

namespace JordanAssembly
variable {π : A} (J : L.JordanAssembly π) (hπ : π ≠ 0) (j : J.index)

include hπ in
/-- The entire occurring block lies in the A_i at its scale. -/
theorem block_pairing_mem (u : Fin (J.rank j) → A) :
    J.decomposition.embedding j u ∈ L.pairingLattice π (J.scale j) := by
  apply J.decomposition.embedding_pairingLattice_mem
  exact ((J.modular j).presentation hπ).pairingLattice_mem hπ _ _ |>.mpr
    ⟨u,by simp⟩

def blockPairingEmbedding : (Fin (J.rank j) → A) →ₗ[A]
    L.pairingLattice π (J.scale j) :=
  (J.decomposition.embedding j).codRestrict _ (J.block_pairing_mem hπ j)

variable [Field κ] (ρ : A →+* κ) (hker : RingHom.ker ρ = Ideal.span {π})

include hπ ρ hker in
/-- Removing the unique scale-i coordinate leaves the pairing radical. -/
theorem block_remainder_mem_X (x : L.pairingLattice π (J.scale j)) :
    x.val-J.decomposition.embedding j ((J.decomposition.assembly.symm x.val) j) ∈
      L.pairingRadicalLattice π (J.scale j) := by
  letI := Module.compHom κ ρ
  let u := (J.decomposition.assembly.symm x.val) j
  let r : L.pairingLattice π (J.scale j) :=
    x-J.blockPairingEmbedding hπ j u
  rw [J.toFiniteModularAssembly.pairingRadicalLattice_eq hπ ρ hker]
  have hr : r ∈ LinearMap.ker (J.toFiniteModularAssembly.layerReduction ρ (J.scale j)) := by
    ext k t
    rcases k with ⟨k,hk⟩
    have hk : k=j := J.scale_injective hk
    subst k
    change ρ ((J.decomposition.assembly.symm
      (x.val-J.decomposition.embedding j u)) j t)=0
    rw [map_sub]
    have he : J.decomposition.assembly.symm (J.decomposition.embedding j u) = Pi.single j u :=
      J.decomposition.assembly.symm_apply_apply _
    rw [he]
    simp [u]
  rw [J.toFiniteModularAssembly.layerReduction_ker ρ hker hπ] at hr
  exact hr

/-- Pairing orthogonality gives the exact norm subtraction identity. -/
theorem block_remainder_norm (x : Fin n → A) :
    L.Q (J.decomposition.embedding j ((J.decomposition.assembly.symm x) j)) =
      L.Q x-L.Q (x-J.decomposition.embedding j ((J.decomposition.assembly.symm x) j)) := by
  let u := (J.decomposition.assembly.symm x) j
  have hp : L.h x (J.decomposition.embedding j u) = L.Q (J.decomposition.embedding j u) := by
    rw [← J.decomposition.assembly.apply_symm_apply x,J.decomposition.pairing_component,
      J.decomposition.restriction_norm]
    rfl
  have hq := L.Q_polar x (-(J.decomposition.embedding j u))
  change L.Q (x+-J.decomposition.embedding j u)-L.Q x-L.Q (-J.decomposition.embedding j u) = _ at hq
  rw [L.Q.map_neg,map_neg,hp] at hq
  change L.Q (J.decomposition.embedding j u) = L.Q x-L.Q (x-J.decomposition.embedding j u)
  simp only [← sub_eq_add_neg] at hq
  linear_combination hq

end JordanAssembly

variable [IsDiscreteValuationRing A] [CharZero A]
    [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
namespace JordanAssembly
variable (J : L.JordanAssembly D.uniformizer) (j : J.index)

/-- Strict primed increase derives a represented ambient generator inside L_i. -/
theorem exists_block_global_generator
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)) :
    ∃ u : Fin (J.rank j) → A,
      L.IsNormGenerator (L.pairingLattice D.uniformizer (J.scale j))
        (L.Q (J.decomposition.embedding j u)) := by
  obtain ⟨g,hg⟩ := L.pairingLattice_exists_represented_normGenerator
    D.uniformizer D.uniformizer_irreducible (J.scale j)
  let u := (J.decomposition.assembly.symm g.val) j
  let y : L.pairingRadicalLattice D.uniformizer (J.scale j) :=
    ⟨g.val-J.decomposition.embedding j u,
      J.block_remainder_mem_X D.uniformizer_irreducible.ne_zero j D.reduction D.reduction_kernel g⟩
  have hv := hg.valuation L _ D.uniformizer D.uniformizer_irreducible
  rw [← L.canonicalNormExponent_spec] at hv
  have hy : (L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal A (L.Q y) := by
    have hd := Ideal.mem_span_singleton.mp
      (L.radicalNormIdeal_eq D.uniformizer D.uniformizer_irreducible (J.scale j) ▸
        L.norm_mem_normIdeal _ y)
    simpa only [D.uniformizer_irreducible.addVal_pow] using
      IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
  have hlt : IsDiscreteValuationRing.addVal A (L.Q g) < IsDiscreteValuationRing.addVal A (L.Q y) := by
    rw [hv]
    exact lt_of_lt_of_le (by exact_mod_cast hstrict) hy
  have hu : IsDiscreteValuationRing.addVal A (L.Q (J.decomposition.embedding j u)) =
      (L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) : ℕ∞) := by
    rw [J.block_remainder_norm j g.val]
    exact ((IsDiscreteValuationRing.addVal A).map_sub_eq_of_lt_left hlt).trans hv
  refine ⟨u,⟨⟨⟨J.decomposition.embedding j u,J.block_pairing_mem D.uniformizer_irreducible.ne_zero j u⟩,
    0,by simp,by simp⟩,?_⟩⟩
  rw [L.canonicalNormIdeal_eq D.uniformizer D.uniformizer_irreducible (J.scale j)]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact Ideal.mem_span_singleton.mpr (IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      (by rw [D.uniformizer_irreducible.addVal_pow,hu]))
  · apply Ideal.span_le.mpr
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact Ideal.mem_span_singleton.mpr (IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      (by rw [D.uniformizer_irreducible.addVal_pow,hu]))


/-- Integral inclusion on the selected block's B_i. -/
def blockNormEmbedding :
    (J.decomposition.block j).normLattice D.uniformizer (J.scale j) →ₗ[A]
      L.normLattice D.uniformizer (J.scale j) :=
  { toFun := fun x => ⟨J.decomposition.embedding j x.val,
      ⟨J.decomposition.embedding_pairingLattice_mem _ _ j x.val x.property.1,
        by rw [J.decomposition.restriction_norm]; exact x.property.2⟩⟩
    map_add' := by intro x y; apply Subtype.ext; exact (J.decomposition.embedding j).map_add _ _
    map_smul' := by intro a x; apply Subtype.ext; exact (J.decomposition.embedding j).map_smul _ _ }

theorem block_integralQValue (x : (J.decomposition.block j).normLattice D.uniformizer (J.scale j)) :
    L.integralQValue D.uniformizer (J.scale j) (J.blockNormEmbedding D j x) =
      (J.decomposition.block j).integralQValue D.uniformizer (J.scale j) x := by
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0)
    (pow_ne_zero _ D.uniformizer_irreducible.ne_zero))
  rw [L.integralQValue_spec,(J.decomposition.block j).integralQValue_spec]
  exact J.decomposition.restriction_norm j x.val

theorem block_reducedQuadratic (x : (J.decomposition.block j).normLattice D.uniformizer (J.scale j)) :
    L.reducedIntegralQuadratic D (J.scale j) (J.blockNormEmbedding D j x) =
      (J.decomposition.block j).reducedIntegralQuadratic D (J.scale j) x :=
  congrArg D.reduction (J.block_integralQValue D j x)

/-- B_i classes have selected-block representatives modulo X_i. -/
theorem block_norm_representative
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j))
    (hW : L.weightIdeal (L.pairingLattice D.uniformizer (J.scale j)) D.uniformizer =
      Ideal.span {2*D.uniformizer^(J.scale j)})
    (x : L.normLattice D.uniformizer (J.scale j)) :
    ∃ b : (J.decomposition.block j).normLattice D.uniformizer (J.scale j),
      x.val-(J.blockNormEmbedding D j b).val ∈ L.pairingRadicalLattice D.uniformizer (J.scale j) := by
  let a : L.pairingLattice D.uniformizer (J.scale j) := ⟨x.val,x.property.1⟩
  let u := (J.decomposition.assembly.symm x.val) j
  let c := J.blockPairingEmbedding D.uniformizer_irreducible.ne_zero j u
  have hr := J.block_remainder_mem_X D.uniformizer_irreducible.ne_zero j D.reduction D.reduction_kernel a
  have hd : D.uniformizer^(L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)+1) ∣ L.Q c := by
    change D.uniformizer^(L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)+1) ∣
      L.Q (J.decomposition.embedding j u)
    rw [J.block_remainder_norm j x.val]
    apply dvd_sub
    · have ht : D.uniformizer^(D.ramificationIndex+J.scale j) ∣ 2*D.uniformizer^(J.scale j) := by
        refine ⟨(D.twoUnit : A),?_⟩
        rw [D.two_eq,pow_add]; ring
      exact (pow_dvd_pow _ (by omega)).trans (ht.trans x.property.2)
    · have hy := L.norm_mem_normIdeal (L.pairingRadicalLattice D.uniformizer (J.scale j)) ⟨_,hr⟩
      rw [L.radicalNormIdeal_eq D.uniformizer D.uniformizer_irreducible (J.scale j)] at hy
      exact (pow_dvd_pow _ (by omega)).trans (Ideal.mem_span_singleton.mp hy)
  obtain ⟨v,hg⟩ := J.exists_block_global_generator D j hstrict
  let g := J.blockPairingEmbedding D.uniformizer_irreducible.ne_zero j v
  obtain ⟨t,w,hw,heq⟩ :=
    (L.normGroupDecomposition_of_generator _ D hg (L.Q c)).mp ⟨c,0,by simp,by simp⟩
  have hwdiv := Ideal.mem_span_singleton.mp (hW ▸ hw)
  have ht := L.normGroup_squareCoefficient_pi_dvd D (J.scale j) hν g c hg hd t w hwdiv heq
  have htX : J.decomposition.embedding j (t • v) ∈ L.pairingRadicalLattice D.uniformizer (J.scale j) := by
    obtain ⟨q,rfl⟩ := ht
    rw [map_smul,mul_smul]
    exact L.pairingRadicalLattice_smul_mem D.uniformizer (J.scale j) (q • g)
  let z := u+t • v
  have hsum : L.Q (J.decomposition.embedding j z) = 2*L.Q c-w+2*L.h c (t • g) := by
    rw [show J.decomposition.embedding j z = c.val+(t • g).val from
      (J.decomposition.embedding j).map_add u (t • v) |>.trans (by rw [map_smul]; rfl),
      QuadraticMap.map_add L.Q,L.Q_polar]
    simp only [Submodule.coe_smul]
    rw [L.Q.map_smul,smul_eq_mul]
    change L.Q c=L.Q g*t^2+w at heq
    linear_combination -heq
  have hz : z ∈ (J.decomposition.block j).normLattice D.uniformizer (J.scale j) := by
    refine ⟨((J.modular j).presentation D.uniformizer_irreducible.ne_zero).pairingLattice_mem
      D.uniformizer_irreducible.ne_zero _ _ |>.mpr ⟨z,by simp⟩,?_⟩
    rw [← J.decomposition.restriction_norm j z,hsum]
    exact dvd_add (dvd_sub (mul_dvd_mul_left 2 (c.property c.val)) hwdiv)
      (mul_dvd_mul_left 2 (c.property (t • g).val))
  refine ⟨⟨z,hz⟩,?_⟩
  have he : x.val-(J.blockNormEmbedding D j ⟨z,hz⟩).val =
      (x.val-J.decomposition.embedding j u)-J.decomposition.embedding j (t • v) := by
    change x.val-J.decomposition.embedding j (u+t • v) = _
    rw [map_add]; abel
  rw [he]
  exact (L.pairingRadicalLattice D.uniformizer (J.scale j)).sub_mem hr htX


/-- The literal block inclusion followed by the ambient radical quotient. -/
def blockToResidualA :
    (J.decomposition.block j).normLattice D.uniformizer (J.scale j) →ₗ[A]
      L.Residual D (J.scale j) :=
  (L.quadraticKernel D (J.scale j)).mkQ.comp (J.blockNormEmbedding D j)

@[simp] theorem blockToResidualA_apply
    (x : (J.decomposition.block j).normLattice D.uniformizer (J.scale j)) :
    J.blockToResidualA D j x = Submodule.Quotient.mk (J.blockNormEmbedding D j x) := rfl

theorem blockToResidualA_quadratic
    (x : (J.decomposition.block j).normLattice D.uniformizer (J.scale j)) :
    L.residualQuadratic D (J.scale j) (J.blockToResidualA D j x) =
      (J.decomposition.block j).reducedIntegralQuadratic D (J.scale j) x :=
  J.block_reducedQuadratic D j x

theorem blockToResidualA_polar
    (x y : (J.decomposition.block j).normLattice D.uniformizer (J.scale j)) :
    QuadraticMap.polar (L.residualQuadratic D (J.scale j))
      (J.blockToResidualA D j x) (J.blockToResidualA D j y) =
    QuadraticMap.polar ((J.decomposition.block j).reducedIntegralQuadratic D (J.scale j)) x y := by
  change L.residualQuadratic D (J.scale j) (J.blockToResidualA D j x+J.blockToResidualA D j y)-
      L.residualQuadratic D (J.scale j) (J.blockToResidualA D j x)-
      L.residualQuadratic D (J.scale j) (J.blockToResidualA D j y) = _
  rw [← map_add,J.blockToResidualA_quadratic,J.blockToResidualA_quadratic,J.blockToResidualA_quadratic]
  rfl

theorem blockToResidualA_surjective
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j))
    (hW : L.weightIdeal (L.pairingLattice D.uniformizer (J.scale j)) D.uniformizer =
      Ideal.span {2*D.uniformizer^(J.scale j)}) :
    Function.Surjective (J.blockToResidualA D j) := by
  intro z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D (J.scale j)) z
  obtain ⟨b,hb⟩ := J.block_norm_representative D j hν hstrict hW x
  refine ⟨b,?_⟩
  have hz : x-J.blockNormEmbedding D j b ∈ L.quadraticKernel D (J.scale j) :=
    L.radicalNormIntersection_le_quadraticKernel D (J.scale j) hi hb
  have he : (L.quadraticKernel D (J.scale j)).mkQ (x-J.blockNormEmbedding D j b) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hz
  rw [map_sub] at he
  exact (sub_eq_zero.mp he).symm

/-- Surjectivity and zero quadratic radical identify the exact kernel. -/
theorem blockToResidualA_ker (hs : Function.Surjective (J.blockToResidualA D j)) :
    LinearMap.ker (J.blockToResidualA D j) =
      (J.decomposition.block j).quadraticKernel D (J.scale j) := by
  letI := L.residualModule D (J.scale j)
  ext x
  constructor
  · intro hx
    have hx0 := LinearMap.mem_ker.mp hx
    refine ⟨?_,?_⟩
    · rw [← J.blockToResidualA_quadratic,hx0]; exact (L.residualQuadratic D (J.scale j)).map_zero
    · intro y
      rw [← J.blockToResidualA_polar,hx0]
      exact (L.residualQuadratic D (J.scale j)).polar_zero_left _
  · intro hx
    have hr : J.blockToResidualA D j x ∈ Quadratic.radical (L.residualQuadratic D (J.scale j)) := by
      refine ⟨(J.blockToResidualA_quadratic D j x).trans hx.1,?_⟩
      intro z
      obtain ⟨y,rfl⟩ := hs z
      exact (J.blockToResidualA_polar D j x y).trans (hx.2 y)
    rw [L.residual_quadratic_radical_eq_bot D (J.scale j)] at hr
    exact hr

def blockResidualEquivA
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j))
    (hW : L.weightIdeal (L.pairingLattice D.uniformizer (J.scale j)) D.uniformizer =
      Ideal.span {2*D.uniformizer^(J.scale j)}) :
    (J.decomposition.block j).Residual D (J.scale j) ≃ₗ[A] L.Residual D (J.scale j) :=
  (Submodule.quotEquivOfEq _ _ (J.blockToResidualA_ker D j
    (J.blockToResidualA_surjective D j hi hν hstrict hW)).symm).trans
    ((J.blockToResidualA D j).quotKerEquivOfSurjective
      (J.blockToResidualA_surjective D j hi hν hstrict hW))


/-- The same quotient map is genuinely linear over the residue field. -/
def blockResidualEquiv
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j))
    (hW : L.weightIdeal (L.pairingLattice D.uniformizer (J.scale j)) D.uniformizer =
      Ideal.span {2*D.uniformizer^(J.scale j)}) :
    letI := (J.decomposition.block j).residualModule D (J.scale j)
    letI := L.residualModule D (J.scale j)
    (J.decomposition.block j).Residual D (J.scale j) ≃ₗ[κ] L.Residual D (J.scale j) := by
  let B := J.decomposition.block j
  let e := J.blockResidualEquivA D j hi hν hstrict hW
  let f := ResidueScalars.linear D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (B.quadraticKernel D (J.scale j))
      (fun x => B.piMultiple_le_quadraticKernel D (J.scale j) (B.pi_smul_mem D (J.scale j) x)))
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (L.quadraticKernel D (J.scale j))
      (fun x => L.piMultiple_le_quadraticKernel D (J.scale j) (L.pi_smul_mem D (J.scale j) x))) e.toLinearMap
  exact LinearEquiv.ofBijective f e.bijective

@[simp] theorem blockResidualEquiv_mk
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j))
    (hW : L.weightIdeal (L.pairingLattice D.uniformizer (J.scale j)) D.uniformizer =
      Ideal.span {2*D.uniformizer^(J.scale j)})
    (b : (J.decomposition.block j).normLattice D.uniformizer (J.scale j)) :
    J.blockResidualEquiv D j hi hν hstrict hW (Submodule.Quotient.mk b) =
      J.blockToResidualA D j b := rfl

theorem blockResidualEquiv_quadratic
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j))
    (hW : L.weightIdeal (L.pairingLattice D.uniformizer (J.scale j)) D.uniformizer =
      Ideal.span {2*D.uniformizer^(J.scale j)})
    (z : (J.decomposition.block j).Residual D (J.scale j)) :
    L.residualQuadratic D (J.scale j) (J.blockResidualEquiv D j hi hν hstrict hW z) =
      (J.decomposition.block j).residualQuadratic D (J.scale j) z := by
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective ((J.decomposition.block j).quadraticKernel D (J.scale j)) z
  rw [J.blockResidualEquiv_mk]
  exact J.blockToResidualA_quadratic D j b

/-- The selected block has the ambient norm ideal in the strict branch. -/
theorem strict_block_normIdeal
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)) :
    (J.decomposition.block j).normIdeal ⊤ =
      L.normIdeal (L.pairingLattice D.uniformizer (J.scale j)) := by
  obtain ⟨u,hg⟩ := J.exists_block_global_generator D j hstrict
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro a ⟨x,rfl⟩
    change (J.decomposition.block j).Q x.val ∈ _
    rw [← J.decomposition.restriction_norm]
    exact L.norm_mem_normIdeal _
      ⟨J.decomposition.embedding j x.val,
        J.block_pairing_mem D.uniformizer_irreducible.ne_zero j x.val⟩
  · rw [← hg.2]
    apply Ideal.span_le.mpr
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    rw [J.decomposition.restriction_norm]
    exact (J.decomposition.block j).norm_mem_normIdeal ⊤ ⟨u,Submodule.mem_top⟩

/-- Occurrence and low-norm arithmetic discharge the generic weight premise. -/
theorem strict_block_weight
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j) :
    L.weightIdeal (L.pairingLattice D.uniformizer (J.scale j)) D.uniformizer =
      Ideal.span {2*D.uniformizer^(J.scale j)} := by
  have hocc : J.scale j ∈ L.jordanScales D := by
    rw [L.jordanScales_eq D J.toFiniteModularAssembly]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩
  exact (L.lowNorm_noVertex_weight_eq_two_scale D (J.scale j) hi hocc hν).trans
    (by rw [L.scaleIdeal_eq_of_jordanScale D (J.scale j) hocc,Ideal.span_singleton_mul_span_singleton])

/-- The selected block weight is forced by its scale and ambient inclusion. -/
theorem constituent_weightIdeal
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j) :
    (J.decomposition.block j).weightIdeal ⊤ D.uniformizer =
      Ideal.span {2*D.uniformizer^(J.scale j)} := by
  apply le_antisymm
  · rw [← J.decomposition.weightIdeal_blockRange]
    have hsub : J.decomposition.blockRange j ≤ L.pairingLattice D.uniformizer (J.scale j) := by
      rintro x ⟨u,rfl⟩
      exact J.block_pairing_mem D.uniformizer_irreducible.ne_zero j u
    exact (L.weightIdeal_mono hsub D.uniformizer).trans_eq (J.strict_block_weight D j hi hν)
  · have h := (J.decomposition.block j).two_scaleIdeal_le_weightIdeal ⊤ D.uniformizer
    rwa [(J.modular j).scaleIdeal_eq D.uniformizer_irreducible.ne_zero,
      Ideal.span_singleton_mul_span_singleton] at h

/-- Normalization cancels the nonzero scale, retaining the weight ideal. -/
theorem normalizedConstituent_weightIdeal
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j) :
    (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).weightIdeal ⊤ D.uniformizer =
      Ideal.span {(2 : A)} := by
  let M := J.normalizedBlock D.uniformizer_irreducible.ne_zero j
  have hc := ((J.modular j).presentation D.uniformizer_irreducible.ne_zero).normalized_weightIdeal
    D.uniformizer_irreducible.ne_zero ⊤
  change (J.decomposition.block j).weightIdeal ⊤ D.uniformizer =
    Ideal.span {D.uniformizer^(J.scale j)}*M.weightIdeal ⊤ D.uniformizer at hc
  have he : Ideal.span {D.uniformizer^(J.scale j)}*M.weightIdeal ⊤ D.uniformizer =
      Ideal.span {D.uniformizer^(J.scale j)}*Ideal.span {(2 : A)} := by
    rw [← hc,J.constituent_weightIdeal D j hi hν,Ideal.span_singleton_mul_span_singleton]
    rw [mul_comm]
  have hp := pow_ne_zero (J.scale j) D.uniformizer_irreducible.ne_zero
  apply le_antisymm
  · intro a ha
    have ht : D.uniformizer^(J.scale j)*a ∈
        Ideal.span {D.uniformizer^(J.scale j)}*M.weightIdeal ⊤ D.uniformizer :=
      Ideal.mem_span_singleton_mul.mpr ⟨a,ha,rfl⟩
    rw [he] at ht
    obtain ⟨b,hb,hba⟩ := Ideal.mem_span_singleton_mul.mp ht
    exact (mul_left_cancel₀ hp hba) ▸ hb
  · intro a ha
    have ht : D.uniformizer^(J.scale j)*a ∈
        Ideal.span {D.uniformizer^(J.scale j)}*Ideal.span {(2 : A)} :=
      Ideal.mem_span_singleton_mul.mpr ⟨a,ha,rfl⟩
    rw [← he] at ht
    obtain ⟨b,hb,hba⟩ := Ideal.mem_span_singleton_mul.mp ht
    exact (mul_left_cancel₀ hp hba) ▸ hb

/-- The normalized constituent norm exponent is finite, with the exact source shift. -/
theorem normalizedConstituent_normExponent_add
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)) :
    J.scale j+(J.normalizedBlock D.uniformizer_irreducible.ne_zero j).canonicalNormExponent
      D.uniformizer D.uniformizer_irreducible 0 =
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) := by
  let M := J.normalizedBlock D.uniformizer_irreducible.ne_zero j
  have hzero : M.pairingLattice D.uniformizer 0 = ⊤ := by
    ext x
    simp [pairingLattice]
  have he := ((J.modular j).presentation D.uniformizer_irreducible.ne_zero).normalized_normExponent D ⊤
  change (J.decomposition.block j).normExponent ⊤ D.uniformizer D.uniformizer_irreducible =
    (J.scale j : ℕ∞)+M.normExponent ⊤ D.uniformizer D.uniformizer_irreducible at he
  have hn := congrArg (DVR.idealExponent D.uniformizer D.uniformizer_irreducible)
    (J.strict_block_normIdeal D j hstrict)
  change (J.decomposition.block j).normExponent ⊤ D.uniformizer D.uniformizer_irreducible =
    L.normExponent (L.pairingLattice D.uniformizer (J.scale j)) D.uniformizer D.uniformizer_irreducible at hn
  have hm := M.canonicalNormExponent_spec D.uniformizer D.uniformizer_irreducible 0
  rw [hzero] at hm
  rw [← hm] at he
  rw [hn,← L.canonicalNormExponent_spec] at he
  exact_mod_cast he.symm

theorem normalizedConstituent_normExponent_eq
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)) :
    (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).canonicalNormExponent
      D.uniformizer D.uniformizer_irreducible 0 =
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)-J.scale j := by
  have h := J.normalizedConstituent_normExponent_add D j hstrict
  omega

theorem normalizedConstituent_normExponent_lt
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)) :
    (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).canonicalNormExponent
      D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex := by
  have h := J.normalizedConstituent_normExponent_add D j hstrict
  omega

theorem normalizedConstituent_normGap_odd
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)) :
    (D.ramificationIndex-(J.normalizedBlock D.uniformizer_irreducible.ne_zero j).canonicalNormExponent
      D.uniformizer D.uniformizer_irreducible 0)%2 = 1 := by
  have h := J.normalizedConstituent_normExponent_add D j hstrict
  have ho := L.lowNorm_noVertex_gap_odd D (J.scale j) hi hν
  omega

theorem normalizedConstituent_weightExponent
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j) :
    (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).canonicalWeightExponent
      D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex := by
  let M := J.normalizedBlock D.uniformizer_irreducible.ne_zero j
  have hzero : M.pairingLattice D.uniformizer 0 = ⊤ := by ext x; simp [pairingLattice]
  have he := congrArg (DVR.idealExponent D.uniformizer D.uniformizer_irreducible)
    (J.normalizedConstituent_weightIdeal D j hi hν)
  change M.weightExponent ⊤ D.uniformizer D.uniformizer_irreducible = _ at he
  rw [twoIdeal_exponent D,← hzero,← M.canonicalWeightExponent_spec] at he
  exact_mod_cast he

/-- Source strict-branch ambient residual space versus the unimodular M. -/
def constituentResidualEquiv
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)) :
    letI := L.residualModule D (J.scale j)
    letI := (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).residualModule D 0
    L.Residual D (J.scale j) ≃ₗ[κ]
      (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).Residual D 0 :=
  (J.blockResidualEquiv D j hi hν hstrict (J.strict_block_weight D j hi hν)).symm.trans
    (J.normalizedBlockResidualEquiv D j 0)

theorem constituentResidualEquiv_quadratic
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j))
    (z : L.Residual D (J.scale j)) :
    (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).residualQuadratic D 0
      (J.constituentResidualEquiv D j hi hν hstrict z) = L.residualQuadratic D (J.scale j) z := by
  let e := J.blockResidualEquiv D j hi hν hstrict (J.strict_block_weight D j hi hν)
  exact (J.normalizedBlockResidualEquiv_quadratic D j 0 (e.symm z)).trans
    ((J.blockResidualEquiv_quadratic D j hi hν hstrict (J.strict_block_weight D j hi hν) (e.symm z)).symm.trans
      (congrArg (L.residualQuadratic D (J.scale j)) (e.apply_symm_apply z)))

theorem constituent_residualDimension
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)) :
    L.residualDimension D (J.scale j) =
      (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).residualDimension D 0 := by
  letI := L.residualModule D (J.scale j)
  letI := (J.normalizedBlock D.uniformizer_irreducible.ne_zero j).residualModule D 0
  exact (J.constituentResidualEquiv D j hi hν hstrict).finrank_eq

end JordanAssembly

/-- Every canonical strict-branch level has a normalized unimodular
constituent with the same residual quadratic space. No assembly is an input. -/
theorem exists_normalizedConstituentResidual (L : BasedLattice A F n) (i : ℕ)
    (hi : ¬ L.VertexCondition D i) (hocc : i ∈ L.jordanScales D)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    ∃ r : ℕ, ∃ M : BasedLattice A F r,
      M.IsModular D.uniformizer 0 ∧ r = L.jordanRank D i ∧
      (letI := L.residualModule D i
       letI := M.residualModule D 0
       ∃ e : L.Residual D i ≃ₗ[κ] M.Residual D 0,
         ∀ z, M.residualQuadratic D 0 (e z) = L.residualQuadratic D i z) := by
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  rw [L.jordanScales_eq D J.toFiniteModularAssembly] at hocc
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hocc
  subst i
  refine ⟨J.rank j,J.normalizedBlock D.uniformizer_irreducible.ne_zero j,
    J.normalizedBlock_modular D.uniformizer_irreducible.ne_zero j,?_,
    J.constituentResidualEquiv D j hi hν hstrict,
    J.constituentResidualEquiv_quadratic D j hi hν hstrict⟩
  exact (L.jordanRank_eq_block D J j).symm

/-- Canonical constituent with every hypothesis of the intrinsic radical
lemma derived from the ambient strict branch, and its Q-preserving residual map. -/
theorem exists_normalizedConstituentData (L : BasedLattice A F n) (i : ℕ)
    (hi : ¬ L.VertexCondition D i) (hocc : i ∈ L.jordanScales D)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i) :
    ∃ r : ℕ, ∃ M : BasedLattice A F r,
      M.IsModular D.uniformizer 0 ∧ r = L.jordanRank D i ∧
      M.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 =
        L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i-i ∧
      M.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex ∧
      (D.ramificationIndex-M.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2 = 1 ∧
      M.weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)} ∧
      M.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex ∧
      (letI := L.residualModule D i
       letI := M.residualModule D 0
       ∃ e : L.Residual D i ≃ₗ[κ] M.Residual D 0,
         ∀ z, M.residualQuadratic D 0 (e z) = L.residualQuadratic D i z) := by
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  rw [L.jordanScales_eq D J.toFiniteModularAssembly] at hocc
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hocc
  subst i
  exact ⟨J.rank j,J.normalizedBlock D.uniformizer_irreducible.ne_zero j,
    J.normalizedBlock_modular D.uniformizer_irreducible.ne_zero j,
    (L.jordanRank_eq_block D J j).symm,
    J.normalizedConstituent_normExponent_eq D j hstrict,
    J.normalizedConstituent_normExponent_lt D j hν hstrict,
    J.normalizedConstituent_normGap_odd D j hi hν hstrict,
    J.normalizedConstituent_weightIdeal D j hi hν,
    J.normalizedConstituent_weightExponent D j hi hν,
    J.constituentResidualEquiv D j hi hν hstrict,
    J.constituentResidualEquiv_quadratic D j hi hν hstrict⟩

end LocalDensityMass.BasedLattice
