import LocalDensityMass.Lattice.JordanGrouping
import LocalDensityMass.Foundations.LatticeTheory.FundamentalGap

/-! Intrinsic filtration layers detect the rank at each Jordan scale.
The denominator uses natural predecessor at zero, so missing scales and the
scale-zero boundary are included without positive-rank dummy blocks. -/
noncomputable section
open nonZeroDivisors
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] [Field κ] {n : ℕ}
variable (L : BasedLattice A F n) (π : A)

/-- Intrinsic ambient denominator A_(i+1) + π A_(i-1), with A_0 at i=0. -/
def jordanLayerAmbient (i : ℕ) : Submodule A (Fin n → A) :=
  L.pairingLattice π (i+1) ⊔ L.scalarLattice (L.pairingLattice π (i-1)) π

theorem pairingLattice_antitone {i j : ℕ} (hij : i ≤ j) :
    L.pairingLattice π j ≤ L.pairingLattice π i :=
  fun _ hx y => (pow_dvd_pow π hij).trans (hx y)

theorem pairingLattice_pi_predecessor (i : ℕ) {x : Fin n → A}
    (hx : x ∈ L.pairingLattice π (i-1)) : π • x ∈ L.pairingLattice π i := by
  intro y
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have he : i ≤ (i-1)+1 := by omega
  have h := mul_dvd_mul_left π (hx y)
  rw [← pow_succ'] at h
  exact (pow_dvd_pow π he).trans h

theorem jordanLayerAmbient_le (i : ℕ) :
    L.jordanLayerAmbient π i ≤ L.pairingLattice π i := by
  apply sup_le
  · exact L.pairingLattice_antitone π (by omega)
  · rintro _ ⟨x,hx,rfl⟩
    exact L.pairingLattice_pi_predecessor π i hx

/-- The denominator as a submodule of A_i. -/
def jordanLayerDenominator (i : ℕ) : Submodule A (L.pairingLattice π i) :=
  (L.jordanLayerAmbient π i).comap (L.pairingLattice π i).subtype

abbrev JordanLayer (i : ℕ) := (L.pairingLattice π i) ⧸ L.jordanLayerDenominator π i

theorem pi_mem_jordanLayerDenominator (i : ℕ) (x : L.pairingLattice π i) :
    π • x ∈ L.jordanLayerDenominator π i := by
  change π • x.val ∈ L.jordanLayerAmbient π i
  apply (le_sup_right : L.scalarLattice (L.pairingLattice π (i-1)) π ≤ L.jordanLayerAmbient π i)
  exact ⟨x,L.pairingLattice_antitone π (by omega) x.property,rfl⟩

variable (ρ : A →+* κ) (hρ : Function.Surjective ρ)
variable (hker : RingHom.ker ρ = Ideal.span {π})

/-- Residue scalars descend on the intrinsic layer. -/
def jordanLayerModule (i : ℕ) : Module κ (L.JordanLayer π i) :=
  LocalDensityMass.ResidueScalars.module ρ hρ
    (LocalDensityMass.ResidueScalars.quotient_kernel_annihilates ρ π hker
      (L.jordanLayerDenominator π i) (L.pi_mem_jordanLayerDenominator π i))

namespace FiniteModularAssembly
variable {L π} (J : L.FiniteModularAssembly π) (hπ : π ≠ 0)

/-- Scale-i coordinates, empty when that scale is absent. -/
abbrev RankFiber (i : ℕ) := {j : J.index // J.scale j = i}
abbrev LayerCoordinates (i : ℕ) := (j : J.RankFiber i) → Fin (J.rank j.val) → κ

/-- Reduction of precisely the scale-i coordinates of x∈A_i. -/
def layerReduction (i : ℕ) :
    letI := Module.compHom κ ρ;
    (L.pairingLattice π i) →ₗ[A] J.LayerCoordinates (κ := κ) i := by
  letI := Module.compHom κ ρ
  refine { toFun := fun x j k => ρ ((J.decomposition.assembly.symm x) j.val k)
           map_add' := ?_
           map_smul' := ?_ }
  · intro x y; ext j k; simp
  · intro a x; ext j k; change ρ ((J.decomposition.assembly.symm (a • x.val)) j.val k) = ρ a * _
    simp

include hker in
omit [IsDomain A] in
theorem reduction_pi : ρ π = 0 := by
  have hm : π ∈ RingHom.ker ρ := by
    rw [hker]; exact Ideal.mem_span_singleton_self _
  exact hm

include hker in
omit [IsDomain A] in
theorem reduction_zero_iff (a : A) : ρ a = 0 ↔ π ∣ a := by
  change a ∈ RingHom.ker ρ ↔ _
  rw [hker, Ideal.mem_span_singleton]

include hπ in
theorem coordinates_pairing (i : ℕ) (x : L.pairingLattice π i) (j : J.index) :
    ∃ y, (J.decomposition.assembly.symm x) j = π^(i-J.scale j) • y := by
  have hx := (J.decomposition.pairingLattice_coordinates π i (J.decomposition.assembly.symm x.val)).mp
    (by simp only [LinearEquiv.apply_symm_apply]; exact x.property)
  exact ((J.modular j).presentation hπ).pairingLattice_mem hπ i _ |>.mp (hx j)

include hπ hker in
/-- Exactly the intrinsic denominator is killed by coordinate reduction. -/
theorem layerReduction_ker (i : ℕ) :
    letI := Module.compHom κ ρ;
    LinearMap.ker (J.layerReduction ρ i) = L.jordanLayerDenominator π i := by
  letI := Module.compHom κ ρ
  ext x
  constructor
  · intro hx
    change x.val ∈ L.jordanLayerAmbient π i
    rw [← J.decomposition.assembly.apply_symm_apply x.val, J.decomposition.assembly_sum]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨u,hu⟩ := J.coordinates_pairing hπ i x j
    by_cases hs : i < J.scale j
    · apply (le_sup_left : L.pairingLattice π (i+1) ≤ L.jordanLayerAmbient π i)
      apply J.decomposition.embedding_pairingLattice_mem
      apply ((J.modular j).presentation hπ).pairingLattice_mem hπ _ _ |>.mpr
      refine ⟨(J.decomposition.assembly.symm x.val) j, ?_⟩
      simp [Nat.sub_eq_zero_of_le (by omega : i+1 ≤ J.scale j)]
    · apply (le_sup_right : L.scalarLattice (L.pairingLattice π (i-1)) π ≤ L.jordanLayerAmbient π i)
      by_cases he : J.scale j = i
      · have hz : ∀ k, π ∣ (J.decomposition.assembly.symm x.val) j k := by
          intro k
          apply (reduction_zero_iff (π := π) ρ hker _).mp
          exact congrFun (congrFun hx ⟨j,he⟩) k
        choose z hz using hz
        have hu' : (J.decomposition.assembly.symm x.val) j = π • z := by
          funext k; exact hz k
        rw [hu', map_smul]
        exact ⟨J.decomposition.embedding j z,
          J.decomposition.embedding_pairingLattice_mem π (i-1) j z
            (((J.modular j).presentation hπ).pairingLattice_mem hπ _ _ |>.mpr
              ⟨z,by simp [Nat.sub_eq_zero_of_le (by omega : i-1 ≤ J.scale j)]⟩),rfl⟩
      · have hp : i-J.scale j = 1+((i-1)-J.scale j) := by omega
        rw [hu, hp, pow_add, pow_one, mul_smul, map_smul]
        exact ⟨J.decomposition.embedding j (π^((i-1)-J.scale j) • u),
          J.decomposition.embedding_pairingLattice_mem π (i-1) j _
            (((J.modular j).presentation hπ).pairingLattice_mem hπ _ _ |>.mpr ⟨u,rfl⟩),rfl⟩
  · intro hx
    obtain ⟨y,hy,z,hz,hx⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,hw,rfl⟩ := hz
    change y + π • w = x.val at hx
    change J.layerReduction ρ i x = 0
    ext j k
    change ρ ((J.decomposition.assembly.symm x.val) j.val k) = 0
    rw [← hx, map_add, map_smul]
    have hy' := (J.decomposition.pairingLattice_coordinates π (i+1) (J.decomposition.assembly.symm y)).mp
      (by simpa using hy)
    obtain ⟨t,ht⟩ := (((J.modular j.val).presentation hπ).pairingLattice_mem hπ _ _).mp (hy' j.val)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ht, j.property]
    simp [reduction_pi (π := π) ρ hker]

include hπ hρ in
/-- Every residue coordinate vector is lifted by scale-i block vectors. -/
theorem layerReduction_surjective (i : ℕ) :
    Function.Surjective (J.layerReduction ρ i) := by
  intro v
  choose w hw using fun j k => hρ (v j k)
  let u : (j : J.index) → Fin (J.rank j) → A :=
    fun j => if hj : J.scale j = i then w ⟨j,hj⟩ else 0
  have hu : J.decomposition.assembly u ∈ L.pairingLattice π i := by
    rw [J.decomposition.pairingLattice_coordinates]
    intro j
    apply ((J.modular j).presentation hπ).pairingLattice_mem hπ _ _ |>.mpr
    by_cases hj : J.scale j = i
    · exact ⟨u j,by simp [hj]⟩
    · exact ⟨0,by simp [u,hj]⟩
  refine ⟨⟨J.decomposition.assembly u,hu⟩,?_⟩
  ext j k
  change ρ ((J.decomposition.assembly.symm (J.decomposition.assembly u)) j.val k) = _
  simp [u,j.property,hw]

/-- Residue coordinates of the intrinsic layer, initially A-linear. -/
def layerQuotientMap (i : ℕ) :
    letI := Module.compHom κ ρ;
    L.JordanLayer π i →ₗ[A] J.LayerCoordinates (κ := κ) i := by
  letI := Module.compHom κ ρ
  exact (L.jordanLayerDenominator π i).liftQ (J.layerReduction ρ i)
    (J.layerReduction_ker ρ hker hπ i).symm.le

include hπ hρ hker in
theorem layerQuotientMap_bijective (i : ℕ) :
    Function.Bijective (J.layerQuotientMap ρ hker hπ i) := by
  letI := Module.compHom κ ρ
  constructor
  · apply LinearMap.ker_eq_bot.mp
    exact Submodule.ker_liftQ_eq_bot' _ _ (J.layerReduction_ker ρ hker hπ i).symm
  · intro v
    obtain ⟨x,hx⟩ := J.layerReduction_surjective ρ hρ hπ i v
    exact ⟨Submodule.Quotient.mk x,hx⟩

/-- The intrinsic layer is genuinely linear over the supplied residue
field, not merely an additive quotient with a numerical rank assignment. -/
def layerEquiv (i : ℕ) :
    letI := L.jordanLayerModule π ρ hρ hker i;
    L.JordanLayer π i ≃ₗ[κ] J.LayerCoordinates (κ := κ) i := by
  letI := L.jordanLayerModule π ρ hρ hker i
  letI := Module.compHom κ ρ
  let f := J.layerQuotientMap ρ hker hπ i
  let g : L.JordanLayer π i →ₗ[κ] J.LayerCoordinates (κ := κ) i :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro a x
        obtain ⟨b,rfl⟩ := hρ a
        rw [show ρ b • x = b • x from
          LocalDensityMass.ResidueScalars.module_map_smul ρ hρ _ b x]
        exact f.map_smul b x }
  exact LinearEquiv.ofBijective g (J.layerQuotientMap_bijective ρ hρ hker hπ i)

include J hπ in
/-- The intrinsic layer is finite-dimensional over the residue field. -/
theorem layer_finiteDimensional (i : ℕ) :
    letI := L.jordanLayerModule π ρ hρ hker i;
    FiniteDimensional κ (L.JordanLayer π i) := by
  letI := L.jordanLayerModule π ρ hρ hker i
  exact Module.Finite.of_surjective (J.layerEquiv ρ hρ hker hπ i).symm.toLinearMap
    (J.layerEquiv ρ hρ hker hπ i).symm.surjective

/-- Sum of ranks of all blocks at scale i; zero at absent indices. -/
def rankMultiplicity (i : ℕ) : ℕ := ∑ j : J.RankFiber i, J.rank j.val

include hπ in
/-- The dimension of the intrinsic layer is the total rank at precisely i. -/
theorem layer_finrank (i : ℕ) :
    letI := L.jordanLayerModule π ρ hρ hker i;
    Module.finrank κ (L.JordanLayer π i) = J.rankMultiplicity i := by
  letI := L.jordanLayerModule π ρ hρ hker i
  rw [(J.layerEquiv ρ hρ hker hπ i).finrank_eq]
  simp [LayerCoordinates, rankMultiplicity, Module.finrank_pi_fintype]

include hπ hρ hker in
/-- Rank at each scale is independent of every modular assembly. -/
theorem rankMultiplicity_eq (K : L.FiniteModularAssembly π) (i : ℕ) :
    J.rankMultiplicity i = K.rankMultiplicity i :=
  (J.layer_finrank ρ hρ hker hπ i).symm.trans (K.layer_finrank ρ hρ hker hπ i)

theorem rankMultiplicity_pos_iff (i : ℕ) :
    0 < J.rankMultiplicity i ↔ i ∈ J.occurringScales := by
  constructor
  · intro h
    obtain ⟨j,_,_⟩ := Finset.sum_pos_iff.mp h
    exact Finset.mem_image.mpr ⟨j.val,Finset.mem_univ _,j.property⟩
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    apply Finset.sum_pos_iff.mpr
    exact ⟨⟨j,hj⟩,Finset.mem_univ _,(J.decomposition.block j).rank_pos⟩

include hπ hρ hker in
/-- The whole finite occurring-scale set is independent of assembly choices. -/
theorem occurringScales_eq (K : L.FiniteModularAssembly π) :
    J.occurringScales = K.occurringScales := by
  ext i
  rw [← J.rankMultiplicity_pos_iff, ← K.rankMultiplicity_pos_iff,
    J.rankMultiplicity_eq ρ hρ hker hπ K i]

end FiniteModularAssembly

namespace JordanAssembly
variable {L π} (J : L.JordanAssembly π)

/-- With distinct scales, the scale rank is exactly its block rank. -/
theorem rankMultiplicity_scale (j : J.index) :
    J.toFiniteModularAssembly.rankMultiplicity (J.scale j) = J.rank j := by
  let k : J.toFiniteModularAssembly.RankFiber (J.scale j) := ⟨j,rfl⟩
  change (∑ t : J.toFiniteModularAssembly.RankFiber (J.scale j), J.rank t.val) = J.rank j
  rw [Finset.sum_eq_single k]
  · intro t _ htk
    have ht : t.val = j := J.scale_injective t.property
    exact (htk (Subtype.ext ht)).elim
  · simp

end JordanAssembly

variable [IsDiscreteValuationRing A] [CharZero A] [Fintype κ] [CharP κ 2]
variable (D : LocalDensityMass.DyadicBase A κ)

/-- Intrinsic source n_i, retaining zero at missing scales. -/
def jordanRank (i : ℕ) : ℕ :=
  letI := L.jordanLayerModule D.uniformizer D.reduction D.reduction_surjective D.reduction_kernel i
  Module.finrank κ (L.JordanLayer D.uniformizer i)

/-- All modular assemblies realize the same intrinsic scale ranks. -/
theorem jordanRank_eq (J : L.FiniteModularAssembly D.uniformizer) (i : ℕ) :
    L.jordanRank D i = J.rankMultiplicity i :=
  J.layer_finrank D.reduction D.reduction_surjective D.reduction_kernel
    D.uniformizer_irreducible.ne_zero i

/-- O'Meara 91:9 for each distinct-scale Jordan constituent. -/
theorem jordanRank_eq_block (J : L.JordanAssembly D.uniformizer) (j : J.index) :
    L.jordanRank D (J.scale j) = J.rank j := by
  rw [L.jordanRank_eq D J.toFiniteModularAssembly, J.rankMultiplicity_scale]

/-- Two constituents at the same scale have the same rank. -/
theorem jordan_block_rank_independent (J K : L.JordanAssembly D.uniformizer)
    (j : J.index) (k : K.index) (he : J.scale j = K.scale k) : J.rank j = K.rank k := by
  rw [← L.jordanRank_eq_block D J j, ← L.jordanRank_eq_block D K k, he]

/-- The intrinsic finite source occurring-scale set. -/
def jordanScales : Finset ℕ :=
  (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).toFiniteModularAssembly.occurringScales

/-- Positive intrinsic layer dimension is exactly source occurrence. -/
theorem mem_jordanScales (i : ℕ) : i ∈ L.jordanScales D ↔ 0 < L.jordanRank D i := by
  rw [L.jordanRank_eq D (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).toFiniteModularAssembly]
  exact (FiniteModularAssembly.rankMultiplicity_pos_iff _ i).symm

/-- Every supplied assembly has the canonical occurring set, so consecutive
indices for the source fundamental ideal are independent of splitting. -/
theorem jordanScales_eq (J : L.FiniteModularAssembly D.uniformizer) :
    L.jordanScales D = J.occurringScales :=
  FiniteModularAssembly.occurringScales_eq D.reduction D.reduction_surjective
    D.reduction_kernel _ D.uniformizer_irreducible.ne_zero J

/-- Source consecutive occurring scales, with finite-set membership. -/
def ConsecutiveJordanScales (r s : ℕ) : Prop :=
  r ∈ L.jordanScales D ∧ s ∈ L.jordanScales D ∧ r < s ∧
    ∀ t ∈ L.jordanScales D, r < t → t < s → False

/-- The intrinsic consecutive-scale relation agrees with every assembly. -/
theorem consecutiveJordanScales_iff (J : L.FiniteModularAssembly D.uniformizer) (r s : ℕ) :
    L.ConsecutiveJordanScales D r s ↔
      r ∈ J.occurringScales ∧ s ∈ J.occurringScales ∧ r < s ∧
        ∀ t ∈ J.occurringScales, r < t → t < s → False := by
  rw [ConsecutiveJordanScales, L.jordanScales_eq D J]

/-- Finite gap indices: pairs of occurring scales with no intervening scale. -/
def jordanGaps : Finset (ℕ × ℕ) :=
  ((L.jordanScales D).product (L.jordanScales D)).filter
    (fun p => p.1 < p.2 ∧ ∀ t ∈ L.jordanScales D, p.1 < t → t < p.2 → False)

theorem mem_jordanGaps (r s : ℕ) :
    (r,s) ∈ L.jordanGaps D ↔ L.ConsecutiveJordanScales D r s := by
  simp only [jordanGaps, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, ConsecutiveJordanScales]
  tauto

/-- The finite gap set agrees with every splitting. -/
theorem jordanGaps_eq (J : L.FiniteModularAssembly D.uniformizer) :
    L.jordanGaps D = (J.occurringScales.product J.occurringScales).filter
      (fun p => p.1 < p.2 ∧ ∀ t ∈ J.occurringScales, p.1 < t → t < p.2 → False) := by
  rw [jordanGaps, L.jordanScales_eq D J]

/-- The source fundamental ideal on a consecutive occurring gap. -/
def jordanGapIdeal (g : ↥(L.jordanGaps D)) : FractionalIdeal A⁰ F :=
  L.fundamentalGap D g.val.1 g.val.2

/-- Every source gap ideal has the existing generator-independent
formula. No comparison of block norm generators is assumed. -/
theorem jordanGapIdeal_eq (g : ↥(L.jordanGaps D)) {a b : A}
    (ha : L.IsNormGenerator (L.pairingLattice D.uniformizer g.val.1) a)
    (hb : L.IsNormGenerator (L.pairingLattice D.uniformizer g.val.2) b) :
    L.jordanGapIdeal D g = L.fundamentalGapWithGenerators D g.val.1 g.val.2 a b :=
  L.fundamentalGap_eq D _ _ ha hb

/-- Source fundamental gap values are finite; negative normalization is retained. -/
theorem jordanGapValue_ne_top (g : ↥(L.jordanGaps D)) :
    L.fundamentalGapValue D g.val.1 g.val.2 ≠ ⊤ := L.fundamentalGapValue_ne_top D _ _

end LocalDensityMass.BasedLattice
