import LocalDensityMass.Lattice.ModularLattice
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Submodule.Equiv

/-! Finite orthogonal coordinate decompositions and canonical pairing
filtrations. Existence of a modular Jordan splitting is not assumed by any
existence theorem here. The input retains the integral assembly and restricted
pairing equations. No filtration or vanishing conclusion is stored. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n)

/-- A finite orthogonal decomposition with integral coordinates.
Blocks have positive rank; absent indices are omitted from the finite carrier.
The restriction equations use the bilinear h, not its polar. -/
structure BasedOrthogonalDecomposition (ι : Type*) [Fintype ι] [DecidableEq ι]
    (rank : ι → ℕ) where
  block : ∀ j, BasedLattice A F (rank j)
  assembly : ((j : ι) → Fin (rank j) → A) ≃ₗ[A] (Fin n → A)
  restriction : ∀ j x y,
    L.h (assembly (Pi.single j x)) (assembly (Pi.single j y)) = (block j).h x y
  orthogonal : ∀ j k, j ≠ k → ∀ x y,
    L.h (assembly (Pi.single j x)) (assembly (Pi.single k y)) = 0

namespace BasedOrthogonalDecomposition
variable {L} {ι : Type*} [Fintype ι] [DecidableEq ι] {rank : ι → ℕ}
variable (J : L.BasedOrthogonalDecomposition ι rank)

/-- Each block is embedded into the ambient integral lattice. -/
def embedding (j : ι) : (Fin (rank j) → A) →ₗ[A] (Fin n → A) :=
  J.assembly.toLinearMap.comp (LinearMap.single A (fun j => Fin (rank j) → A) j)

theorem embedding_apply (j : ι) (x : Fin (rank j) → A) :
    J.embedding j x = J.assembly (Pi.single j x) := rfl

def blockRange (j : ι) : Submodule A (Fin n → A) := LinearMap.range (J.embedding j)

theorem embedding_injective (j : ι) : Function.Injective (J.embedding j) := by
  intro x y h
  have h' := J.assembly.injective h
  simpa using congrFun h' j

/-- The chosen integral coordinate basis realizes the submodule. -/
def blockEquiv (j : ι) : (Fin (rank j) → A) ≃ₗ[A] J.blockRange j :=
  LinearEquiv.ofInjective (J.embedding j) (J.embedding_injective j)

/-- An integral basis of each embedded block submodule. -/
def blockBasis (j : ι) : Module.Basis (Fin (rank j)) A (J.blockRange j) :=
  (Pi.basisFun A (Fin (rank j))).map (J.blockEquiv j)

theorem assembly_sum (x : (j : ι) → Fin (rank j) → A) :
    J.assembly x = ∑ j, J.embedding j (x j) := by
  simp only [embedding_apply, ← map_sum, LinearMap.sum_single_apply]

/-- The ambient internal sum has unique integral block coordinates. -/
theorem component_sum_injective :
    Function.Injective (fun x : (j : ι) → Fin (rank j) → A =>
      ∑ j, J.embedding j (x j)) := by
  simpa only [← J.assembly_sum] using J.assembly.injective

theorem restriction_pairing (j : ι) (x y : Fin (rank j) → A) :
    L.h (J.embedding j x) (J.embedding j y) = (J.block j).h x y :=
  J.restriction j x y

theorem restriction_norm (j : ι) (x : Fin (rank j) → A) :
    L.Q (J.embedding j x) = (J.block j).Q x := J.restriction_pairing j x x

/-- Orthogonality is on ambient submodules, rather than unrelated matrices. -/
theorem orthogonalFamily : L.OrthogonalFamily J.blockRange := by
  rintro j k hjk x ⟨u,rfl⟩ y ⟨v,rfl⟩
  exact J.orthogonal j k hjk u v

theorem iSup_blockRange : (⨆ j, J.blockRange j) = ⊤ := by
  apply top_unique
  intro x _
  rw [← J.assembly.apply_symm_apply x, J.assembly_sum]
  apply Submodule.sum_mem
  intro j _
  exact (le_iSup J.blockRange j) ⟨_,rfl⟩

/-- Testing against one component selects exactly its restricted pairing. -/
theorem pairing_component (x : (j : ι) → Fin (rank j) → A) (k : ι)
    (y : Fin (rank k) → A) :
    L.h (J.assembly x) (J.embedding k y) = (J.block k).h (x k) y := by
  rw [J.assembly_sum, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single k]
  · exact J.restriction_pairing k _ _
  · intro j _ hjk
    exact J.orthogonal j k hjk (x j) y
  · simp

/-- The canonical A_i condition is equivalent to all block conditions. -/
theorem pairingLattice_coordinates (π : A) (i : ℕ)
    (x : (j : ι) → Fin (rank j) → A) :
    J.assembly x ∈ L.pairingLattice π i ↔
      ∀ j, x j ∈ (J.block j).pairingLattice π i := by
  constructor
  · intro hx j y
    have h := hx (J.embedding j y)
    rwa [J.pairing_component] at h
  · intro hx y
    have hy : y = ∑ j, J.embedding j ((J.assembly.symm y) j) := by
      rw [← J.assembly_sum, J.assembly.apply_symm_apply]
    rw [hy, map_sum]
    apply Finset.dvd_sum
    intro j _
    rw [J.pairing_component]
    exact hx j _

theorem embedding_pairingLattice_mem (π : A) (i : ℕ) (j : ι)
    (x : Fin (rank j) → A) (hx : x ∈ (J.block j).pairingLattice π i) :
    J.embedding j x ∈ L.pairingLattice π i := by
  rw [J.embedding_apply, J.pairingLattice_coordinates]
  intro k
  by_cases hk : k=j
  · subst k
    simpa using hx
  · simp [hk]

/-- A_i is the internal sum of the images of the component A_i. -/
theorem pairingLattice_iSup (π : A) (i : ℕ) :
    L.pairingLattice π i =
      ⨆ j, ((J.block j).pairingLattice π i).map (J.embedding j) := by
  apply le_antisymm
  · intro x hx
    have hc : ∀ j, (J.assembly.symm x) j ∈ (J.block j).pairingLattice π i :=
      (J.pairingLattice_coordinates π i _).mp (by simpa using hx)
    rw [← J.assembly.apply_symm_apply x, J.assembly_sum]
    apply Submodule.sum_mem
    intro j _
    exact (le_iSup (fun j => ((J.block j).pairingLattice π i).map (J.embedding j)) j)
      ⟨_,hc j,rfl⟩
  · apply iSup_le
    rintro j _ ⟨x,hx,rfl⟩
    exact J.embedding_pairingLattice_mem π i j x hx

/-- Submodule scalar images commute with the block embeddings. -/
theorem map_scalarLattice (j : ι) (r : A) :
    ((J.block j).scalarLattice ⊤ r).map (J.embedding j) =
      L.scalarLattice (J.blockRange j) r := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,_,rfl⟩ := ((J.block j).mem_scalarLattice ⊤ r y).mp hy
    exact (L.mem_scalarLattice _ r _).mpr ⟨J.embedding j z,⟨z,rfl⟩,by simp⟩
  · intro hx
    obtain ⟨y,⟨z,rfl⟩,rfl⟩ := (L.mem_scalarLattice _ r x).mp hx
    exact ⟨r • z,((J.block j).mem_scalarLattice ⊤ r _).mpr ⟨z,by simp,rfl⟩,by simp⟩

/-- Scale ideals transport through the restriction pairing equation. -/
theorem scaleIdeal_blockRange (j : ι) :
    L.scaleIdeal (J.blockRange j) = (J.block j).scaleIdeal ⊤ := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    obtain ⟨u,hu⟩ := x.property
    obtain ⟨v,hv⟩ := y.property
    change L.h (x : Fin n → A) (y : Fin n → A) ∈ _
    rw [← hu, ← hv, J.restriction_pairing]
    exact (J.block j).pairing_mem_scaleIdeal ⊤ ⟨u,by simp⟩ ⟨v,by simp⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change (J.block j).h (x : Fin (rank j) → A) (y : Fin (rank j) → A) ∈ _
    rw [← J.restriction_pairing]
    exact L.pairing_mem_scaleIdeal (J.blockRange j) ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩

/-- Norm ideals retain the restricted quadratic form on the block range. -/
theorem normIdeal_blockRange (j : ι) :
    L.normIdeal (J.blockRange j) = (J.block j).normIdeal ⊤ := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨u,hu⟩ := x.property
    change L.Q x.val ∈ _
    rw [← hu,J.restriction_norm]
    exact (J.block j).norm_mem_normIdeal ⊤ ⟨u,by simp⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change (J.block j).Q x.val ∈ _
    rw [← J.restriction_norm]
    exact L.norm_mem_normIdeal (J.blockRange j) ⟨_,⟨x.val,rfl⟩⟩

/-- Represented norm groups transport through the integral block range. -/
theorem normGroup_blockRange (j : ι) :
    L.normGroup (J.blockRange j) = (J.block j).normGroup ⊤ := by
  ext a
  constructor
  · rintro ⟨x,b,hb,he⟩
    obtain ⟨u,hu⟩ := x.property
    rw [J.scaleIdeal_blockRange] at hb
    refine ⟨⟨u,by simp⟩,b,hb,?_⟩
    change a=(J.block j).Q u+2*b
    rw [← J.restriction_norm,hu]
    exact he
  · rintro ⟨u,b,hb,he⟩
    refine ⟨⟨J.embedding j u.val,⟨u.val,rfl⟩⟩,b,?_,?_⟩
    · rwa [J.scaleIdeal_blockRange]
    · change a=L.Q (J.embedding j u.val)+2*b
      rw [J.restriction_norm]
      exact he

theorem normGroupCore_blockRange (j : ι) :
    L.normGroupCore (J.blockRange j) = (J.block j).normGroupCore ⊤ := by
  ext a
  change (∀ r : A, r*a ∈ L.normGroup (J.blockRange j)) ↔
    (∀ r : A, r*a ∈ (J.block j).normGroup ⊤)
  rw [J.normGroup_blockRange]

/-- Weight transport uses the scale and maximal norm-group core. -/
theorem weightIdeal_blockRange (j : ι) (π : A) :
    L.weightIdeal (J.blockRange j) π = (J.block j).weightIdeal ⊤ π := by
  rw [weightIdeal,J.scaleIdeal_blockRange,J.normGroupCore_blockRange]
  rfl

/-- Source eq:canonical-lattice-jordan, for supplied modular blocks. -/
theorem pairingLattice_jordan (π : A) (hπ : π ≠ 0) (scale : ι → ℕ)
    (hM : ∀ j, (J.block j).IsModular π (scale j)) (i : ℕ) :
    L.pairingLattice π i = ⨆ j, L.scalarLattice (J.blockRange j) (π^(i-scale j)) := by
  rw [J.pairingLattice_iSup]
  congr 1
  funext j
  rw [(hM j).pairingLattice_eq_scalar hπ, J.map_scalarLattice]

/-- The scale ideal of the assembled canonical A_i. -/
theorem pairingLattice_scaleIdeal_jordan (π : A) (hπ : π ≠ 0) (scale : ι → ℕ)
    (hM : ∀ j, (J.block j).IsModular π (scale j)) (i : ℕ) :
    L.scaleIdeal (L.pairingLattice π i) =
      ⨆ j, Ideal.span {π^(2*(i-scale j)+scale j)} := by
  rw [J.pairingLattice_jordan π hπ scale hM i,
    L.scaleIdeal_iSup _ (OrthogonalFamily.scalarLattice L J.orthogonalFamily (fun j => π^(i-scale j)))]
  congr 1
  funext j
  rw [L.scaleIdeal_scalarLattice, J.scaleIdeal_blockRange, (hM j).scaleIdeal_eq hπ,
    Ideal.span_singleton_mul_span_singleton, ← pow_mul, ← pow_add]
  rw [Nat.mul_comm (i-scale j) 2]

/-- Every occurring scale supplies the global canonical scale equality. -/
theorem occurring_scaleIdeal (π : A) (hπ : π ≠ 0) (scale : ι → ℕ)
    (hM : ∀ j, (J.block j).IsModular π (scale j)) (k : ι) :
    L.scaleIdeal (L.pairingLattice π (scale k)) = Ideal.span {π^(scale k)} := by
  rw [J.pairingLattice_scaleIdeal_jordan π hπ scale hM]
  apply le_antisymm
  · apply iSup_le
    intro j
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change π^(2*(scale k-scale j)+scale j) ∈ (Ideal.span {π^(scale k)} : Ideal A)
    exact Ideal.mem_span_singleton.mpr (pow_dvd_pow π (by omega))
  · simpa using (le_iSup
      (fun j => Ideal.span {π^(2*(scale k-scale j)+scale j)}) k)

/-- Finite occurring blocks give an upper scale, allowing gaps. -/
def largestScale (_J : L.BasedOrthogonalDecomposition ι rank) (scale : ι → ℕ) : ℕ := Finset.univ.sup scale

theorem scale_le_largest (scale : ι → ℕ) (j : ι) : scale j ≤ J.largestScale scale :=
  Finset.le_sup (Finset.mem_univ j)

include J in
/-- Positive ambient rank prevents an empty family from supplying an assembly. -/
theorem index_nonempty : Nonempty ι := by
  cases isEmpty_or_nonempty ι with
  | inr h => exact h
  | inl h =>
    let k : Fin n := ⟨0,L.rank_pos⟩
    have hz : (Pi.single k (1 : A) : Fin n → A) = 0 := by
      rw [← J.assembly.apply_symm_apply (Pi.single k 1), J.assembly_sum]
      simp
    have he : (1 : A) = 0 := by simpa using congrFun hz k
    exact False.elim (one_ne_zero he)

/-- The upper scale is attained by a constituent, rather than an input bound. -/
theorem largestScale_occurs (scale : ι → ℕ) : ∃ j, scale j = J.largestScale scale := by
  haveI := J.index_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty scale
  exact ⟨j,hj.symm⟩

variable [IsDiscreteValuationRing A] [CharZero A]
variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ) (scale : ι → ℕ)
variable (hM : ∀ j, (J.block j).IsModular D.uniformizer (scale j))
include hM

/-- The norm estimate follows from the assembled scale ideals. -/
theorem pairing_norm_divisible {i : ℕ}
    (hi : J.largestScale scale+D.ramificationIndex < i)
    (x : Fin n → A) (hx : x ∈ L.pairingLattice D.uniformizer i) :
    (2*D.uniformizer^(i+1)) ∣ L.Q x := by
  have hle : L.scaleIdeal (L.pairingLattice D.uniformizer i) ≤
      Ideal.span {2*D.uniformizer^(i+1)} := by
    rw [J.pairingLattice_scaleIdeal_jordan D.uniformizer
      D.uniformizer_irreducible.ne_zero scale hM i]
    apply iSup_le
    intro j
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change D.uniformizer^(2*(i-scale j)+scale j) ∈
      (Ideal.span {2*D.uniformizer^(i+1)} : Ideal A)
    apply Ideal.mem_span_singleton.mpr
    rw [D.two_eq,mul_assoc,← pow_add]
    apply (D.twoUnit.isUnit.mul_left_dvd).mpr
    have hs := J.scale_le_largest scale j
    exact pow_dvd_pow D.uniformizer (by omega)
  exact Ideal.mem_span_singleton.mp (hle
    (L.pairing_mem_scaleIdeal _ ⟨x,hx⟩ ⟨x,hx⟩))

/-- At every occurring scale, the canonical weight bound is now global. -/
theorem canonicalWeightExponent_bound (k : ι) :
    L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible (scale k) ≤
      D.ramificationIndex+scale k := by
  have h := L.canonical_weightExponent_bound D (scale k)
    (J.occurring_scaleIdeal D.uniformizer D.uniformizer_irreducible.ne_zero scale hM k)
  rw [← L.canonicalWeightExponent_spec] at h
  exact_mod_cast h

theorem normLattice_eq_pairing {i : ℕ}
    (hi : J.largestScale scale+D.ramificationIndex < i) :
    L.normLattice D.uniformizer i = L.pairingLattice D.uniformizer i := by
  apply le_antisymm (L.normLattice_le_pairingLattice _ _) ?_
  intro x hx
  refine ⟨hx,dvd_trans ?_ (J.pairing_norm_divisible D scale hM hi x hx)⟩
  refine ⟨D.uniformizer,?_⟩
  rw [pow_succ,mul_assoc]

theorem reducedIntegralQuadratic_zero {i : ℕ}
    (hi : J.largestScale scale+D.ramificationIndex < i)
    (x : L.normLattice D.uniformizer i) : L.reducedIntegralQuadratic D i x = 0 :=
  L.reducedIntegralQuadratic_zero_of_Q_divisible D i x
    (J.pairing_norm_divisible D scale hM hi x x.property.1)

/-- The source strict s_t+e bound on the canonical residual quotient. -/
theorem residual_subsingleton {i : ℕ}
    (hi : J.largestScale scale+D.ramificationIndex < i) :
    Subsingleton (L.Residual D i) :=
  L.residual_subsingleton_of_reduced_zero D i (J.reducedIntegralQuadratic_zero D scale hM hi)

theorem residualSupport_subset :
    L.residualSupport D ⊆ Set.Iic (J.largestScale scale+D.ramificationIndex) := by
  intro i hi
  by_contra hn
  exact hi (J.residual_subsingleton D scale hM (by simpa using hn))

end BasedOrthogonalDecomposition
end LocalDensityMass.BasedLattice
