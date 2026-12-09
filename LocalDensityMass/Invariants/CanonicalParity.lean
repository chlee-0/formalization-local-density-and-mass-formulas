import LocalDensityMass.Foundations.OrthogonalGroups.EvenIntrinsicRadical
import LocalDensityMass.Geometry.Residual.ConstituentResidual

/-! The vertex/determinant-edge criterion on canonical residual
spaces. The determinant is that of a Jordan block with h;
normalization preserves its defect at even rank, including infinity. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable {L : BasedLattice A F n} (D : DyadicBase A κ)

namespace JordanAssembly
variable (J : L.JordanAssembly D.uniformizer)

/-- The signed determinant defect of the restricted block. -/
def signedDetDefect (j : J.index) : ℕ∞ :=
  QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
    ((-1 : F)^(J.rank j/2)*((J.decomposition.block j).gram.map (algebraMap A F)).det)

/-- Missing scales have no block; infinity is only the absent-scale control. -/
def determinantDefect (i : ℕ) : ℕ∞ :=
  if h : ∃ j, J.scale j = i then J.signedDetDefect D (Classical.choose h) else ⊤

theorem determinantDefect_scale (j : J.index) :
    J.determinantDefect D (J.scale j) = J.signedDetDefect D j := by
  unfold determinantDefect
  rw [dif_pos ⟨j,rfl⟩]
  congr 1
  exact J.scale_injective (Classical.choose_spec (show ∃ k, J.scale k = J.scale j from ⟨j,rfl⟩))

theorem signedDetDefect_normalized (j : J.index) (hn : Even (J.rank j)) :
    J.signedDetDefect D j =
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        ((-1 : F)^(J.rank j/2)*((J.normalizedBlock D.uniformizer_irreducible.ne_zero j).gram.map
          (algebraMap A F)).det) :=
  ((J.modular j).presentation D.uniformizer_irreducible.ne_zero).normalized_signedDet_defect D hn

/-- Condition (ii), with positive constituent rank derived from an
block rather than a fictitious block at a missing index. -/
def EdgeCondition (i : ℕ) : Prop :=
  ∃ j : J.index, J.scale j = i ∧ Even (J.rank j) ∧
    L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i ∧
    L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i ∧
    J.signedDetDefect D j =
      ((D.ramificationIndex+L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i-i : ℕ) : ℕ∞)

theorem edgeCondition_iff (i : ℕ) :
    J.EdgeCondition D i ↔ 0 < L.jordanRank D i ∧ Even (L.jordanRank D i) ∧
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
        L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i ∧
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i ∧
      J.determinantDefect D i =
        ((D.ramificationIndex+L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i-i : ℕ) : ℕ∞) := by
  constructor
  · rintro ⟨j,rfl,he,hs,hl,hd⟩
    rw [L.jordanRank_eq_block D J j,J.determinantDefect_scale D j]
    exact ⟨(J.decomposition.block j).rank_pos,he,hs,hl,hd⟩
  · rintro ⟨hp,he,hs,hl,hd⟩
    have hocc := (L.mem_jordanScales D i).mpr hp
    rw [L.jordanScales_eq D J.toFiniteModularAssembly] at hocc
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hocc
    rw [L.jordanRank_eq_block D J j] at he
    exact ⟨j,rfl,he,hs,hl,(J.determinantDefect_scale D j).symm.trans hd⟩

variable [HenselianLocalRing A]

/-- The remaining strict branch of prop:beta-odd-quotients, using the normalized constituent and its quadratic-preserving residual equivalence. -/
theorem strict_residualDimension_odd_iff (j : J.index)
    (hi : ¬ L.VertexCondition D (J.scale j))
    (hl : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) < D.ramificationIndex+J.scale j)
    (hs : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)) :
    Odd (L.residualDimension D (J.scale j)) ↔ Even (J.rank j) ∧
      J.signedDetDefect D j =
        ((D.ramificationIndex+L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)-J.scale j : ℕ) : ℕ∞) := by
  let M := J.normalizedBlock D.uniformizer_irreducible.ne_zero j
  have hm := J.normalizedBlock_modular D.uniformizer_irreducible.ne_zero j
  have hn := J.normalizedConstituent_normExponent_add D j hs
  have hv := J.normalizedConstituent_normExponent_lt D j hl hs
  have hw := J.normalizedConstituent_weightExponent D j hi hl
  have ho := J.normalizedConstituent_normGap_odd D j hi hl hs
  change J.scale j+M.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 =
    L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j) at hn
  rw [J.constituent_residualDimension D j hi hl hs]
  rcases Nat.even_or_odd (J.rank j) with he | he
  · rw [J.signedDetDefect_normalized D j he]
    have h := M.intrinsicRadical_even_odd_iff_defect D hm hv hw ho he
    have hshift : D.ramificationIndex+M.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 =
        D.ramificationIndex+L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible (J.scale j)-J.scale j := by omega
    rw [hshift] at h
    exact h.trans (and_iff_right he).symm
  · have hdim := (M.intrinsicRadical_dimension_of_odd_rank D hm hv hw ho he).2
    exact iff_of_false (Nat.not_odd_iff_even.mpr hdim)
      (fun h => (Nat.not_even_iff_odd.mpr he) h.1)

/-- Full vertex/edge parity, for every Jordan assembly and every
natural index. The support cutoff is a separate proved zero-space theorem. -/
theorem residualDimension_odd_iff_vertex_or_edge (i : ℕ) :
    Odd (L.residualDimension D i) ↔ L.VertexCondition D i ∨ J.EdgeCondition D i := by
  by_cases hi : L.VertexCondition D i
  · exact iff_of_true (L.vertexCondition_residualDimension_odd D i hi) (Or.inl hi)
  by_cases hocc : i ∈ L.jordanScales D
  · by_cases hl : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i
    · by_cases hs : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
          L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i
      · rw [L.jordanScales_eq D J.toFiniteModularAssembly] at hocc
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hocc
        rw [or_iff_right hi]
        constructor
        · intro h
          obtain ⟨he,hd⟩ := (J.strict_residualDimension_odd_iff D j hi hl hs).mp h
          exact ⟨j,rfl,he,hs,hl,hd⟩
        · rintro ⟨k,hk,he,_,_,hd⟩
          have hkj := J.scale_injective hk
          subst k
          exact (J.strict_residualDimension_odd_iff D j hi hl hs).mpr ⟨he,hd⟩
      · have heq : L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i =
            L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i := by
          have hle := L.canonicalNormExponent_le_radical D.uniformizer D.uniformizer_irreducible i
          omega
        have heven := (L.lowNorm_noVertex_equalNorm_dimension D i hi hocc hl heq).2
        exact iff_of_false (Nat.not_odd_iff_even.mpr heven)
          (by rintro (h | ⟨j,hj,_,hstrict,_,_⟩); exact hi h; exact hs hstrict)
    · have hbound := Nat.le_of_not_gt hl
      have heven := L.residualDimension_even_of_canonicalNorm_bound_noVertex D i hbound hi
      exact iff_of_false (Nat.not_odd_iff_even.mpr heven)
        (by rintro (h | ⟨j,hj,_,_,hlow,_⟩); exact hi h; exact hl hlow)
  · rw [L.residualDimension_odd_iff_vertex_of_missing D i hocc]
    exact (or_iff_left (by
      rintro ⟨j,rfl,_,_,_,_⟩
      apply hocc
      rw [L.jordanScales_eq D J.toFiniteModularAssembly]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩)).symm

end JordanAssembly

variable (L : BasedLattice A F n)

/-- Source delta_i^*, using the distinct-scale
Jordan assembly. Missing scales return infinity without constructing a block. -/
def jordanDeterminantDefect (i : ℕ) : ℕ∞ :=
  (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).determinantDefect D i

/-- The literal numerical condition (ii) of eq:beta-vertex-edge-indicators. -/
def EdgeCondition (i : ℕ) : Prop :=
  0 < L.jordanRank D i ∧ Even (L.jordanRank D i) ∧
    L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i ∧
    L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i < D.ramificationIndex+i ∧
    L.jordanDeterminantDefect D i =
      ((D.ramificationIndex+L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i-i : ℕ) : ℕ∞)

theorem edgeCondition_iff_constructed (i : ℕ) :
    L.EdgeCondition D i ↔
      (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).EdgeCondition D i :=
  ((L.jordanAssembly D.uniformizer D.uniformizer_irreducible).edgeCondition_iff D i).symm

/-- The zero-space sentence after the parity criterion, with the invariant largest scale, and no parity or Henselianity premise. -/
theorem residualDimension_zero_above_jordanScaleBound (i : ℕ)
    (hi : L.jordanScaleBound D.uniformizer D.uniformizer_irreducible+D.ramificationIndex < i) :
    L.residualDimension D i = 0 := by
  apply (L.residualDimension_zero_iff D i).mpr
  by_contra h
  have hb := L.residualSupport_subset_jordanScaleBound D h
  exact (Nat.not_le_of_gt hi) hb

/-- Finite source first-vertex indices, bounded by the invariant support. -/
def vertexIndices : Finset ℕ := by
  classical
  exact (Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible+D.ramificationIndex+1)).filter
    (L.VertexCondition D)

/-- Finite determinant-edge indices on the Jordan assembly; their union with vertex indices is intrinsic below. -/
def edgeIndices : Finset ℕ := by
  classical
  exact (Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible+D.ramificationIndex+1)).filter
    (L.EdgeCondition D)

variable [HenselianLocalRing A]

/-- Full prop:beta-odd-quotients on canonical carriers. Every index is
allowed. The s_t+e cutoff separately makes the later spaces zero. -/
theorem residualDimension_odd_iff_vertex_or_edge (i : ℕ) :
    Odd (L.residualDimension D i) ↔ L.VertexCondition D i ∨ L.EdgeCondition D i := by
  rw [L.edgeCondition_iff_constructed D i]
  exact (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).residualDimension_odd_iff_vertex_or_edge D i

/-- The full indicator is independent of every Jordan splitting.
No claim is made that all higher determinant defects agree between splittings. -/
theorem vertex_or_edge_independent (J K : L.JordanAssembly D.uniformizer) (i : ℕ) :
    (L.VertexCondition D i ∨ J.EdgeCondition D i) ↔
      (L.VertexCondition D i ∨ K.EdgeCondition D i) :=
  (J.residualDimension_odd_iff_vertex_or_edge D i).symm.trans
    (K.residualDimension_odd_iff_vertex_or_edge D i)

/-- Outside the first vertex, the determinant-edge condition itself
is independent of the splitting, by its intrinsic residual meaning. -/
theorem edgeCondition_independent_of_noVertex (J K : L.JordanAssembly D.uniformizer)
    (i : ℕ) (hi : ¬ L.VertexCondition D i) : J.EdgeCondition D i ↔ K.EdgeCondition D i := by
  simpa only [or_iff_right hi] using L.vertex_or_edge_independent D J K i

/-- Exact I_odd from the two numerical indicators. Zero residual
spaces and missing Jordan indices are handled by the parity theorem. -/
theorem oddResidualIndices_eq_vertex_union_edge :
    L.oddResidualIndices D = L.vertexIndices D ∪ L.edgeIndices D := by
  classical
  ext i
  rw [oddResidualIndices,Finset.mem_filter,L.mem_residualIndices_iff_dimension_pos,
    Finset.mem_union]
  simp only [vertexIndices,edgeIndices,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hp,ho⟩
    have hb : i < L.jordanScaleBound D.uniformizer D.uniformizer_irreducible+D.ramificationIndex+1 := by
      by_contra h
      have hz := L.residualDimension_zero_above_jordanScaleBound D i (by omega)
      omega
    rcases (L.residualDimension_odd_iff_vertex_or_edge D i).mp ho with hv | he
    · exact Or.inl ⟨hb,hv⟩
    · exact Or.inr ⟨hb,he⟩
  · intro h
    have ho := (L.residualDimension_odd_iff_vertex_or_edge D i).mpr
      (h.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
    exact ⟨Nat.pos_of_ne_zero (fun hz => (by decide : ¬ Odd (0 : ℕ)) (hz ▸ ho)),ho⟩

end LocalDensityMass.BasedLattice

namespace LocalDensityMass.FiniteExtension
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance : NontriviallyNormedField F := normedFieldStructure F
local instance : IsUltrametricDist F := ultrametric F
local instance : ProperSpace F := proper F
local instance : CharZero F := charZero F
local instance : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance : Fintype (Residue F) := residueFintype F
local instance : CharP (Residue F) 2 := residue_charTwo F
variable {n : ℕ} (L : BasedLattice (Integers F) F n)

/-- The full parity proposition over every finite extension of Q_2.
The caller supplies only the lattice; Henselianity and Jordan data,
constituent normalization and determinant transport are derived internally. -/
theorem residualDimension_odd_iff_vertex_or_edge (i : ℕ) :
    Odd (L.residualDimension (base F) i) ↔
      L.VertexCondition (base F) i ∨ L.EdgeCondition (base F) i := by
  letI := integer_henselian F
  exact L.residualDimension_odd_iff_vertex_or_edge (base F) i

/-- The same parity assertion for any supplied Jordan coordinates. -/
theorem residualDimension_odd_iff_vertex_or_assembly_edge
    (J : L.JordanAssembly (base F).uniformizer) (i : ℕ) :
    Odd (L.residualDimension (base F) i) ↔
      L.VertexCondition (base F) i ∨ J.EdgeCondition (base F) i := by
  letI := integer_henselian F
  exact J.residualDimension_odd_iff_vertex_or_edge (base F) i

/-- Finite odd-index presentation from vertex and edge conditions,
without a Jordan family or Henselianity certificate. -/
theorem oddResidualIndices_eq_vertex_union_edge :
    L.oddResidualIndices (base F) = L.vertexIndices (base F) ∪ L.edgeIndices (base F) := by
  letI := integer_henselian F
  exact L.oddResidualIndices_eq_vertex_union_edge (base F)

end LocalDensityMass.FiniteExtension
