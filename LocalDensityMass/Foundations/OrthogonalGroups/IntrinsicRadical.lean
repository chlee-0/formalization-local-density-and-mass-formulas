import LocalDensityMass.Foundations.LatticeTheory.StrictNormImage

/-! The intrinsic radical lemma's odd-rank part, derived from unimodular
filtration and the norm-layer hyperplane. Even-rank determinant
classification remains a separate obligation. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ} {L : BasedLattice A F n}

namespace IsModular
variable {π : A} {s : ℕ} (hM : L.IsModular π s)

/-- The single modular lattice is a one-block source Jordan assembly. -/
def singletonJordanAssembly : L.JordanAssembly π where
  index := Unit
  rank := fun _ => n
  decomposition := {
    block := fun _ => L
    assembly := LinearEquiv.funUnique Unit A (Fin n → A)
    restriction := by intro j x y; cases j; rfl
    orthogonal := by intro j k h; exact (h (Subsingleton.elim j k)).elim }
  scale := fun _ => s
  modular := fun _ => hM
  scale_injective := fun _ _ _ => Subsingleton.elim _ _

end IsModular

variable {κ : Type*} [IsDiscreteValuationRing A] [CharZero A]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The intrinsic rank at the single modular scale is the ambient rank. -/
theorem IsModular.jordanRank (hM : L.IsModular D.uniformizer s) :
    L.jordanRank D s = n :=
  L.jordanRank_eq_block D hM.singletonJordanAssembly ()

/-- Unimodular X_0 is pi M, including the natural predecessor boundary. -/
theorem unimodular_pairingRadical (hM : L.IsModular D.uniformizer 0) :
    L.pairingRadicalLattice D.uniformizer 0 = L.scalarLattice ⊤ D.uniformizer := by
  have hz : L.pairingLattice D.uniformizer 0 = ⊤ := by ext x; simp [pairingLattice]
  rw [L.canonicalPairingRadicalLattice_eq 0 D]
  simp only [jordanLayerAmbient,Nat.zero_add,Nat.zero_sub,hz,
    hM.pairingLattice_eq_scalar D.uniformizer_irreducible.ne_zero 1,
    Nat.sub_zero,pow_one,sup_idem]

/-- Scalar covariance gives the exact primed norm shift, without classification. -/
theorem unimodular_radicalNormExponent (hM : L.IsModular D.uniformizer 0) :
    L.radicalNormExponent D.uniformizer D.uniformizer_irreducible 0 =
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0+2 := by
  have hz : L.pairingLattice D.uniformizer 0 = ⊤ := by ext x; simp [pairingLattice]
  have he := L.normExponent_scalarLattice D ⊤ 1
  rw [pow_one,← L.unimodular_pairingRadical D hM,← L.radicalNormExponent_spec,
    ← hz,← L.canonicalNormExponent_spec] at he
  have hh : L.radicalNormExponent D.uniformizer D.uniformizer_irreducible 0 =
      2+L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 := by exact_mod_cast he
  omega

/-- Scalar covariance retains the exact primed weight shift. -/
theorem unimodular_radicalWeightExponent (hM : L.IsModular D.uniformizer 0) :
    L.radicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 =
      L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0+2 := by
  have hz : L.pairingLattice D.uniformizer 0 = ⊤ := by ext x; simp [pairingLattice]
  have he := L.weightExponent_scalarLattice D ⊤ 1
  rw [pow_one,← L.unimodular_pairingRadical D hM,← L.radicalWeightExponent_spec,
    ← hz,← L.canonicalWeightExponent_spec] at he
  have hh : L.radicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 =
      2+L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 := by exact_mod_cast he
  omega

/-- The source unimodular hypotheses exclude the first vertex condition. -/
theorem unimodular_noVertex (hM : L.IsModular D.uniformizer 0)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1) :
    ¬ L.VertexCondition D 0 := by
  unfold VertexCondition
  rw [L.unimodular_radicalNormExponent D hM,L.unimodular_radicalWeightExponent D hM,hω]
  omega

/-- Odd-rank part of lem:beta-intrinsic-radical, with exact dimension including rank one. -/
theorem intrinsicRadical_dimension_of_odd_rank (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1)
    (hn : Odd n) : L.residualDimension D 0+1=n ∧ Even (L.residualDimension D 0) := by
  have hi := L.unimodular_noVertex D hM hω ho
  have hr := hM.jordanRank L D
  have hocc : 0 ∈ L.jordanScales D := (L.mem_jordanScales D 0).mpr (by rw [hr]; exact L.rank_pos)
  have hs : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible 0 := by
    rw [L.unimodular_radicalNormExponent D hM]
    omega
  have h := L.strictNormImage_dimension_of_odd_rank D 0 hi hocc (by simpa using hν) hs (by rw [hr]; exact hn)
  rwa [hr] at h

end LocalDensityMass.BasedLattice
