import LocalDensityMass.Foundations.OrthogonalGroups.BinaryNormalForm
import LocalDensityMass.Foundations.OrthogonalGroups.IntrinsicRadical

/-! A binary unimodular summand containing a represented norm generator
in every even-rank source constituent. The companion comes from the odd-dimensional norm image, not a supplied normal-form or splitting certificate. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

/-- An odd alternating hyperplane cannot be orthogonal to a vector outside it. -/
theorem exists_pairing_nonzero_in_odd_kernel (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (hs : B.IsSymm) (f : V →ₗ[K] K)
    (hAlt : (B.restrict (LinearMap.ker f)).IsAlt)
    (hn : Odd (Module.finrank K (LinearMap.ker f))) (v : V) (hv : f v ≠ 0) :
    ∃ w : LinearMap.ker f, B v w.val ≠ 0 := by
  by_contra hh
  push_neg at hh
  have hN : (B.restrict (LinearMap.ker f)).Nondegenerate :=
    hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr (by
      intro x hx
      apply Subtype.ext
      apply hB.1 x.val
      intro z
      let c := f z/f v
      have hz : z-c • v ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hv).symm
      have he : z = (z-c • v)+c • v := by abel
      have hxv : B x.val v = 0 := (hs.eq _ _).trans (hh x)
      rw [he,map_add,map_smul,smul_eq_mul,hxv,mul_zero,add_zero]
      exact hx ⟨z-c • v,hz⟩)
  rcases hn with ⟨k,hk⟩
  rcases Alternating.even_finrank hAlt hN with ⟨j,hj⟩
  omega

end LocalDensityMass.Quadratic

namespace LocalDensityMass.BasedLattice
open scoped Matrix Classical
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance : Module κ (L.PairingNondegenerateQuotient D.uniformizer 0) :=
  L.pairingNondegenerateModule D.uniformizer 0 D.reduction D.reduction_kernel D.reduction_surjective

/-- A represented norm generator has nonzero norm-layer functional. -/
theorem normLayerFunctional_normGenerator_ne_zero
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hstrict : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible 0)
    (v : L.pairingLattice D.uniformizer 0)
    (hv : L.IsNormGenerator (L.pairingLattice D.uniformizer 0) (L.Q v)) :
    L.normLayerFunctional D 0 (by simpa using hν) hstrict (Submodule.Quotient.mk v) ≠ 0 := by
  intro he
  have hq : D.reduction (L.normLayerValue D 0 v) = 0 := by
    rw [← L.normLayerFunctional_sq_mk D 0 (by simpa using hν) hstrict v,he]
    simp
  have hd := (L.normLayerValue_reduction_zero_iff D 0 v).mp hq
  have hb := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
  have hvval := hv.valuation L _ D.uniformizer D.uniformizer_irreducible
  rw [← L.canonicalNormExponent_spec] at hvval
  rw [D.uniformizer_irreducible.addVal_pow,hvval] at hb
  have : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0+1 ≤
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 := by exact_mod_cast hb
  omega

/-- Source even rank constructs an even-norm companion with unit h pairing. -/
theorem exists_normGenerator_companion (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1)
    (hn : Even n) (v : L.pairingLattice D.uniformizer 0)
    (hv : L.IsNormGenerator (L.pairingLattice D.uniformizer 0) (L.Q v)) :
    ∃ w : L.normLattice D.uniformizer 0, IsUnit (L.h v w) := by
  letI := L.pairingNondegenerate_finiteDimensional 0 D
  letI := L.normImage_finiteDimensional D 0
  have hi := L.unimodular_noVertex D hM hω ho
  have hs : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible 0 := by
    rw [L.unimodular_radicalNormExponent D hM]; omega
  let f := L.normLayerFunctional D 0 (by simpa using hν) hs
  let B := L.pairingNondegenerateForm D.uniformizer 0 D.reduction D.reduction_kernel
    D.reduction_surjective D.uniformizer_irreducible.ne_zero
  have hW : L.weightIdeal (L.pairingLattice D.uniformizer 0) D.uniformizer = Ideal.span {2*D.uniformizer^0} := by
    simp only [pow_zero,mul_one]
    rw [L.canonicalWeightIdeal_eq D.uniformizer D.uniformizer_irreducible,hω,
      D.two_eq,Ideal.span_singleton_mul_left_unit D.twoUnit.isUnit]
  have hk : L.normImage D 0 = LinearMap.ker f :=
    L.normImage_eq_normLayerFunctional_ker D 0 (by simpa using hν) hs hW
  have hocc : 0 ∈ L.jordanScales D := (L.mem_jordanScales D 0).mpr (by
    rw [hM.jordanRank L D]; exact L.rank_pos)
  have hd := L.strictNormImage_finrank_add_one D 0 hi hocc (by simpa using hν) hs
  rw [hM.jordanRank L D] at hd
  have hodd : Odd (Module.finrank κ (L.NormImage D 0)) := by
    rcases hn with ⟨k,hk⟩
    refine ⟨k-1,?_⟩
    omega
  have hAlt : (B.restrict (LinearMap.ker f)).IsAlt := by
    rw [← hk]
    intro x
    change L.normImagePairing D 0 x x = 0
    rw [L.normImagePairing_eq_polar D 0 hi]
    exact Quadratic.polar_isAlt _ x
  have hoddK : Odd (Module.finrank κ (LinearMap.ker f)) := by rw [← hk]; exact hodd
  have hvf : f (Submodule.Quotient.mk v) ≠ 0 :=
    L.normLayerFunctional_normGenerator_ne_zero D hν hs v hv
  have hsym : B.IsSymm := by
    exact L.quotientPairing_symmetric D.uniformizer 0 D.reduction D.reduction_kernel
      D.reduction_surjective D.uniformizer_irreducible.ne_zero _ le_rfl _
  obtain ⟨z,hz⟩ := Quadratic.exists_pairing_nonzero_in_odd_kernel B
    (L.pairingNondegenerateForm_nondegenerate D.uniformizer 0 D.reduction
      D.reduction_kernel D.reduction_surjective D.uniformizer_irreducible.ne_zero)
    hsym f hAlt hoddK (Submodule.Quotient.mk v) hvf
  have hzW : z.val ∈ L.normImage D 0 := hk.ge z.property
  obtain ⟨b,hb⟩ := hzW
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective (L.radicalNormIntersection D 0) b
  rw [L.normImageInclusion_mk] at hb
  rw [← hb] at hz
  have hp : L.integralPairingValue D.uniformizer 0 v ⟨w.val,w.property.1⟩ = L.h v w := by
    simpa using L.integralPairingValue_spec D.uniformizer 0 v ⟨w.val,w.property.1⟩
  change D.reduction (L.integralPairingValue D.uniformizer 0 v ⟨w.val,w.property.1⟩) ≠ 0 at hz
  rw [hp] at hz
  refine ⟨w,?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal,D.uniformizer_irreducible.maximalIdeal_eq,
    ← D.reduction_kernel]
  exact hz

/-- Integral binary coordinates inside the ambient lattice. -/
def binaryEmbedding (v w : Fin n → A) : (Fin 2 → A) →ₗ[A] (Fin n → A) :=
  (LinearMap.proj 0 : (Fin 2 → A) →ₗ[A] A).smulRight v +
    (LinearMap.proj 1 : (Fin 2 → A) →ₗ[A] A).smulRight w

omit [IsDomain A] [IsDiscreteValuationRing A] [CharZero A] in
@[simp] theorem binaryEmbedding_apply (v w : Fin n → A) (x : Fin 2 → A) :
    binaryEmbedding v w x = x 0 • v+x 1 • w := rfl

/-- Two integral vectors and their proved norm-generator/Gram equations.
Neither injection, modularity, inverse nor orthogonal coordinates are stored. -/
structure NormGeneratorPlane where
  first : Fin n → A
  second : Fin n → A
  coefficient : A
  generator : L.IsNormGenerator ⊤ (L.Q first)
  pairing_one : L.h first second = 1
  second_norm : L.Q second = 2*coefficient

/-- Binary-plane existence under the source intrinsic radical hypotheses. -/
theorem exists_normGeneratorPlane (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1)
    (hn : Even n) : Nonempty (L.NormGeneratorPlane) := by
  obtain ⟨v,hv⟩ := L.pairingLattice_exists_represented_normGenerator
    D.uniformizer D.uniformizer_irreducible 0
  obtain ⟨w,u,hu⟩ := L.exists_normGenerator_companion D hM hν hω ho hn v hv
  have hd : (2 : A) ∣ L.Q w := by simpa using w.property.2
  obtain ⟨d,hd⟩ := hd
  let v₀ : Fin n → A := v
  have hv₀ : L.IsNormGenerator ⊤ (L.Q v₀) := by
    have hz : L.pairingLattice D.uniformizer 0 = ⊤ := by ext x; simp [pairingLattice]
    rw [← hz]; exact hv
  refine ⟨⟨v₀,(↑u⁻¹ : A) • w.val,(↑u⁻¹ : A)^2*d,hv₀,?_,?_⟩⟩
  · change L.h v ((↑u⁻¹ : A) • w.val)=1
    simp only [map_smul,smul_eq_mul,← hu]
    exact Units.inv_mul u
  · rw [L.Q.map_smul,smul_eq_mul,hd]
    ring

namespace NormGeneratorPlane
variable {L} (S : L.NormGeneratorPlane)

/-- H binary lattice, with determinant and unit inverse derived. -/
def block : BasedLattice A F 2 := binaryNormalLattice D (L.Q S.first) S.coefficient

/-- Integral inclusion; injectivity is a theorem below. -/
def embedding : (Fin 2 → A) →ₗ[A] (Fin n → A) := binaryEmbedding S.first S.second

theorem restriction (x y : Fin 2 → A) :
    L.h (S.embedding x) (S.embedding y) = (S.block D).h x y := by
  change L.h (x 0 • S.first+x 1 • S.second) (y 0 • S.first+y 1 • S.second) = _
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [L.h_symmetric.eq S.second S.first,S.pairing_one]
  change _ = (Matrix.toBilin' !![L.Q S.first,1;1,2*S.coefficient]) x y
  have hn : L.h S.second S.second=2*S.coefficient := S.second_norm
  rw [hn]
  change _ = _
  simp [Matrix.toBilin'_apply,Fin.sum_univ_two]
  change _ = x 0*L.h S.first S.first*y 0+x 0*y 1+
    (x 1*y 0+x 1*(2*S.coefficient)*y 1)
  ring

/-- Source dual-defined unimodularity is derived from the displayed Gram. -/
theorem modular : (S.block D).IsModular D.uniformizer 0 :=
  (S.block D).binary_unimodular D (L.Q S.first) S.coefficient rfl

/-- The modularity converse derives the primitive matrix and inverse. -/
def presentation : (S.block D).ScaledUnimodularGram D.uniformizer 0 :=
  (S.modular D).presentation D.uniformizer_irreducible.ne_zero

/-- Scale zero divides all ambient pairings without an extra premise. -/
theorem scaleDivides : L.BlockScaleDivides S.embedding D.uniformizer 0 := by
  intro x j
  simp

include D in
theorem embedding_injective : Function.Injective S.embedding :=
  (S.presentation D).embedding_injective S.embedding D.uniformizer_irreducible.ne_zero
    (S.scaleDivides D) (S.restriction D)

/-- Constructed orthogonal complement, including the rank-zero terminal case. -/
def complement : Submodule A (Fin n → A) :=
  (S.presentation D).blockComplement S.embedding D.uniformizer_irreducible.ne_zero (S.scaleDivides D)

/-- Integral orthogonal coordinates are derived from the constructed binary block. -/
def splitting : ((Fin 2 → A) × S.complement D) ≃ₗ[A] (Fin n → A) :=
  (S.presentation D).blockSplitting S.embedding D.uniformizer_irreducible.ne_zero
    (S.scaleDivides D) (S.restriction D)

theorem splitting_pairing (x y : (Fin 2 → A) × S.complement D) :
    L.h (S.splitting D x) (S.splitting D y) =
      (S.block D).h x.1 y.1+L.h x.2 y.2 :=
  (S.presentation D).blockSplitting_pairing S.embedding D.uniformizer_irreducible.ne_zero
    (S.scaleDivides D) (S.restriction D) x y

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- The head contains the represented global norm generator. -/
theorem first_coordinate : S.embedding ![1,0] = S.first := by
  simp [embedding]

/-- Norm ideals agree, not just their valuations. -/
theorem normIdeal : (S.block D).normIdeal ⊤ = L.normIdeal ⊤ := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change (S.block D).Q x.val ∈ L.normIdeal ⊤
    rw [show (S.block D).Q x.val = L.Q (S.embedding x.val) from (S.restriction D _ _).symm]
    exact L.norm_mem_normIdeal ⊤ ⟨_,by simp⟩
  · rw [← S.generator.2]
    apply Ideal.span_le.mpr
    rintro z (rfl : z ∈ ({L.Q S.first} : Set A))
    have hx := (S.block D).norm_mem_normIdeal ⊤ ⟨![1,0],by simp⟩
    change (S.block D).Q ![1,0] ∈ _ at hx
    rw [show (S.block D).Q ![1,0] = L.Q S.first by
      change (S.block D).h ![1,0] ![1,0] = L.h S.first S.first
      rw [← S.restriction D ![1,0] ![1,0],S.first_coordinate]] at hx
    exact hx

theorem complement_rank : 2+Module.finrank A (S.complement D) = n :=
  (S.presentation D).blockComplement_rank S.embedding D.uniformizer_irreducible.ne_zero
    (S.scaleDivides D) (S.restriction D)

theorem complement_rank_lt : Module.finrank A (S.complement D) < n :=
  (S.presentation D).blockComplement_rank_lt S.embedding D.uniformizer_irreducible.ne_zero
    (S.scaleDivides D) (S.restriction D)

theorem complement_rank_four (hn : n=4) : Module.finrank A (S.complement D)=2 := by
  have h := S.complement_rank D
  omega

/-- Positive complements have the proved restricted form and determinant. -/
def complementLattice (hpos : 0 < Module.finrank A (S.complement D)) :
    BasedLattice A F (Module.finrank A (S.complement D)) :=
  (S.presentation D).complementLattice S.embedding D.uniformizer_irreducible.ne_zero
    (S.scaleDivides D) (S.restriction D) hpos

/-- Integral basis of the remaining orthogonal module. -/
def complementBasis : Module.Basis (Fin (Module.finrank A (S.complement D))) A (S.complement D) :=
  (S.presentation D).blockComplementBasis S.embedding D.uniformizer_irreducible.ne_zero (S.scaleDivides D)

/-- Restricted Gram, allowing a rank-zero complement. -/
def complementGram : Matrix (Fin (Module.finrank A (S.complement D)))
    (Fin (Module.finrank A (S.complement D))) A :=
  LinearMap.BilinForm.toMatrix (S.complementBasis D)
    ((S.presentation D).blockComplementPairing S.embedding D.uniformizer_irreducible.ne_zero (S.scaleDivides D))

def splitBasis : Module.Basis (Fin 2 ⊕ Fin (Module.finrank A (S.complement D))) A (Fin n → A) :=
  ((Pi.basisFun A (Fin 2)).prod (S.complementBasis D)).map (S.splitting D)

theorem splitGram : LinearMap.BilinForm.toMatrix (S.splitBasis D) L.h =
    Matrix.fromBlocks (S.block D).gram 0 0 (S.complementGram D) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  change L.h (S.splitting D _) (S.splitting D _) = _
  rw [S.splitting_pairing D]
  rcases i with i|i <;> rcases j with j|j
  · simp [Pi.basisFun_apply,h]
  · simp [Pi.basisFun_apply]
  · simp [Pi.basisFun_apply]
  · simp [complementGram,LinearMap.BilinForm.toMatrix_apply,
      ScaledUnimodularGram.blockComplementPairing]
    exact (LinearMap.BilinForm.toMatrix_apply (S.complementBasis D)
      (L.h.comp (S.complement D).subtype (S.complement D).subtype) i j).symm

/-- The two-block determinant product has a derived integral unit-square ratio. -/
theorem det_product_square : ∃ u : Aˣ,
    (S.block D).gram.det*(S.complementGram D).det = L.gram.det*(u : A)^2 := by
  let α : (Fin 2 ⊕ Fin (Module.finrank A (S.complement D))) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (S.complement_rank D))
  let b := (Pi.basisFun A (Fin n)).reindex α.symm
  let P := LinearMap.toMatrix (S.splitBasis D) b (LinearMap.id : _ →ₗ[A] _)
  have hstd : LinearMap.BilinForm.toMatrix b L.h = L.gram.reindex α.symm α.symm := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    simp only [b,Module.Basis.reindex_apply,Pi.basisFun_apply,Matrix.reindex_apply]
    exact Matrix.toBilin'_single _ _ _
  have hu : IsUnit P.det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro y
    let x := b.equivFun.symm y
    refine ⟨(S.splitBasis D).equivFun x,?_⟩
    have he := LinearMap.toMatrix_mulVec_repr (S.splitBasis D) b (LinearMap.id : _ →ₗ[A] _) x
    change P *ᵥ (S.splitBasis D).repr x = y
    exact he.trans (b.equivFun.apply_symm_apply y)
  obtain ⟨u,hu⟩ := hu
  refine ⟨u,?_⟩
  have hc := LinearMap.BilinForm.toMatrix_comp b (S.splitBasis D) L.h
    (LinearMap.id : _ →ₗ[A] _) (LinearMap.id : _ →ₗ[A] _)
  have hc' : LinearMap.BilinForm.toMatrix (S.splitBasis D) L.h =
      Pᵀ * LinearMap.BilinForm.toMatrix b L.h * P := hc
  have hd := congrArg Matrix.det hc'
  rw [S.splitGram D,Matrix.det_fromBlocks_zero₂₁,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,hstd,Matrix.det_reindex_self,← hu] at hd
  exact hd.trans (by ring)

/-- Ambient unimodularity forces the remaining integral Gram to be a unit. -/
theorem complement_det_isUnit (hM : L.IsModular D.uniformizer 0) :
    IsUnit (S.complementGram D).det := by
  obtain ⟨u,hu⟩ := S.det_product_square D
  have hU := hM.factor_isUnit D.uniformizer_irreducible.ne_zero L.gram (by simp)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hh : IsUnit ((S.block D).gram.det*(S.complementGram D).det) :=
    hu.symm ▸ hdet.mul (u.isUnit.pow 2)
  exact isUnit_of_mul_isUnit_right hh

/-- The positive complement is unimodular, not merely fractionally nondegenerate. -/
theorem complement_modular (hM : L.IsModular D.uniformizer 0)
    (hpos : 0 < Module.finrank A (S.complement D)) :
    (S.complementLattice D hpos).IsModular D.uniformizer 0 :=
  (ScaledUnimodularGram.ofDetFactorization (S.complementLattice D hpos).gram
    (S.complement_det_isUnit D hM) (by simp)).isModular D.uniformizer_irreducible.ne_zero

/-- Exact h restriction on the constructed positive complement. -/
theorem complementLattice_pairing (hpos : 0 < Module.finrank A (S.complement D))
    (x y : Fin (Module.finrank A (S.complement D)) → A) :
    (S.complementLattice D hpos).h x y =
      L.h ((S.complementBasis D).equivFun.symm x) ((S.complementBasis D).equivFun.symm y) :=
  (S.presentation D).complementLattice_pairing S.embedding D.uniformizer_irreducible.ne_zero
    (S.scaleDivides D) (S.restriction D) hpos x y

/-- The head's norm group equals the group when weight is 2A. -/
theorem normGroup (hM : L.IsModular D.uniformizer 0)
    (hW : L.weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)}) :
    (S.block D).normGroup ⊤ = L.normGroup ⊤ := by
  have hLscale : L.scaleIdeal ⊤ = ⊤ := by simpa using hM.scaleIdeal_eq D.uniformizer_irreducible.ne_zero
  have hBscale : (S.block D).scaleIdeal ⊤ = ⊤ := by
    simpa using (S.modular D).scaleIdeal_eq D.uniformizer_irreducible.ne_zero
  ext z
  constructor
  · rintro ⟨x,b,hb,he⟩
    refine ⟨⟨S.embedding x.val,by simp⟩,b,by rw [hLscale]; trivial,?_⟩
    rw [show L.Q (S.embedding x.val)=(S.block D).Q x.val from S.restriction D _ _]
    exact he
  · intro hz
    obtain ⟨t,b,hb,he⟩ := (L.normGroupDecomposition_of_generator ⊤ D S.generator z).mp hz
    rw [hW] at hb
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hb
    refine ⟨⟨t • ![1,0],by simp⟩,c,by rw [hBscale]; trivial,?_⟩
    change z=(S.block D).Q (t • ![1,0])+2*c
    rw [(S.block D).Q.map_smul,smul_eq_mul]
    have hfirst : (S.block D).Q ![1,0]=L.Q S.first := by
      change (S.block D).h ![1,0] ![1,0] = L.h S.first S.first
      rw [← S.restriction D _ _,S.first_coordinate]
    rw [hfirst,he,hc]
    ring

/-- Core and weight of the head retain their integral ideals. -/
theorem weightIdeal (hM : L.IsModular D.uniformizer 0)
    (hW : L.weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)}) :
    (S.block D).weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)} := by
  have hc : (S.block D).normGroupCore ⊤ = L.normGroupCore ⊤ := by
    ext a
    change (∀ r : A, r*a ∈ (S.block D).normGroup ⊤) ↔ (∀ r : A, r*a ∈ L.normGroup ⊤)
    rw [S.normGroup D hM hW]
  have hLscale : L.scaleIdeal ⊤ = ⊤ := by simpa using hM.scaleIdeal_eq D.uniformizer_irreducible.ne_zero
  have hBscale : (S.block D).scaleIdeal ⊤ = ⊤ := by
    simpa using (S.modular D).scaleIdeal_eq D.uniformizer_irreducible.ne_zero
  calc
    (S.block D).weightIdeal ⊤ D.uniformizer = L.weightIdeal ⊤ D.uniformizer := by
      rw [BasedLattice.weightIdeal,BasedLattice.weightIdeal,hc,hLscale,hBscale]
    _ = Ideal.span {2} := hW

/-- Remaining norm groups are subsets; equality is not asserted. -/
theorem complement_normGroup_le (hM : L.IsModular D.uniformizer 0)
    (hpos : 0 < Module.finrank A (S.complement D)) :
    (S.complementLattice D hpos).normGroup ⊤ ≤ L.normGroup ⊤ := by
  have hLscale : L.scaleIdeal ⊤ = ⊤ := by simpa using hM.scaleIdeal_eq D.uniformizer_irreducible.ne_zero
  rintro z ⟨x,b,hb,he⟩
  refine ⟨⟨((S.complementBasis D).equivFun.symm x.val).val,by simp⟩,b,
    by rw [hLscale]; trivial,?_⟩
  rw [show L.Q ((S.complementBasis D).equivFun.symm x.val) =
      (S.complementLattice D hpos).Q x.val from (S.complementLattice_pairing D hpos _ _).symm]
  exact he

/-- Source weight 2A survives on the positive unimodular complement. -/
theorem complement_weightIdeal (hM : L.IsModular D.uniformizer 0)
    (hW : L.weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)})
    (hpos : 0 < Module.finrank A (S.complement D)) :
    (S.complementLattice D hpos).weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)} := by
  let C := S.complementLattice D hpos
  have hCscale : C.scaleIdeal ⊤ = ⊤ := by
    simpa using (S.complement_modular D hM hpos).scaleIdeal_eq D.uniformizer_irreducible.ne_zero
  have hLscale : L.scaleIdeal ⊤ = ⊤ := by simpa using hM.scaleIdeal_eq D.uniformizer_irreducible.ne_zero
  have hc : C.normGroupCore ⊤ ≤ L.normGroupCore ⊤ := by
    intro a ha r
    exact S.complement_normGroup_le D hM hpos (ha r)
  have hl : C.weightIdeal ⊤ D.uniformizer ≤ L.weightIdeal ⊤ D.uniformizer := by
    rw [BasedLattice.weightIdeal,BasedLattice.weightIdeal,hCscale,hLscale]
    exact sup_le_sup le_rfl (Ideal.mul_mono le_rfl hc)
  apply le_antisymm (hW ▸ hl)
  rw [BasedLattice.weightIdeal,hCscale,Ideal.mul_top]
  exact le_sup_left

end NormGeneratorPlane

/-- Source even rank greater than two has integral binary/tail coordinates.
The tail is constructed, unimodular and has weight 2A; its norm need not be 2A. -/
theorem exists_normGeneratorBinarySplitting (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1)
    (hn : Even n) (hlarge : 2<n) :
    ∃ a d : A, ∃ r : ℕ, ∃ C : BasedLattice A F r,
      ∃ e : ((Fin 2 → A) × (Fin r → A)) ≃ₗ[A] (Fin n → A),
        2+r=n ∧ L.IsNormGenerator ⊤ a ∧
        IsDiscreteValuationRing.addVal A a=
          (L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 : ℕ∞) ∧
        C.IsModular D.uniformizer 0 ∧ C.weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)} ∧
        ∀ x y, L.h (e x) (e y)=(binaryNormalLattice (F := F) D a d).h x.1 y.1+C.h x.2 y.2 := by
  obtain ⟨S⟩ := L.exists_normGeneratorPlane D hM hν hω ho hn
  have hr := S.complement_rank D
  have hpos : 0 < Module.finrank A (S.complement D) := by omega
  let C := S.complementLattice D hpos
  let e := ((LinearEquiv.refl A (Fin 2 → A)).prodCongr
    (S.complementBasis D).equivFun.symm).trans (S.splitting D)
  have hzero : L.pairingLattice D.uniformizer 0 = ⊤ := by ext x; simp [pairingLattice]
  have hW : L.weightIdeal ⊤ D.uniformizer = Ideal.span {(2 : A)} := by
    rw [← hzero,L.canonicalWeightIdeal_eq D.uniformizer D.uniformizer_irreducible,hω,
      D.two_eq,Ideal.span_singleton_mul_left_unit D.twoUnit.isUnit]
  have hv := S.generator.valuation L ⊤ D.uniformizer D.uniformizer_irreducible
  rw [← hzero,← L.canonicalNormExponent_spec] at hv
  refine ⟨L.Q S.first,S.coefficient,_,C,e,hr,S.generator,hv,
    S.complement_modular D hM hpos,S.complement_weightIdeal D hM hW hpos,?_⟩
  intro x y
  change L.h (S.splitting D _) (S.splitting D _) = _
  rw [S.splitting_pairing D]
  exact congrArg ((S.block D).h x.1 y.1+·) (S.complementLattice_pairing D hpos x.2 y.2).symm

end LocalDensityMass.BasedLattice
