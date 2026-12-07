import LocalDensityMass.Lattice.InitialExteriorJLPasting
import LocalDensityMass.Manuscript.Section06.PhysicalLatticeLength
import LocalDensityMass.Lattice.JordanGramSignedValue

/-! Physical lattice-index comparison. Invariant measure remains separate. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance high] exteriorAmbientAddCommGroup

/-- The physical lattice exponent in terms of its J/J0 quotient.
Finite exterior-filtration lengths and invariant measure remain separate. -/
theorem physicalLatticeExponent_initial_index :
    L.physicalLatticeExponent D =
      (n:ℤ)*(D.ramificationIndex:ℤ)+
      (∑ s∈L.jordanScales D,(L.jordanRank D s:ℤ)*(s:ℤ))-
      ((n-1:ℕ):ℤ)*((L.normCongruenceIndex D 0).toNat:ℤ)+
      ((Module.length A ((L.integralExteriorLattice D) ⧸
        (L.exteriorFiltration D 0).comap (L.integralExteriorLattice D).subtype)).toNat:ℤ) := by
  let q := Module.length A ((L.integralExteriorLattice D) ⧸
    (L.exteriorFiltration D 0).comap (L.integralExteriorLattice D).subtype)
  have hq : q≠⊤ := by
    change Module.length A ((L.integralExteriorLattice D) ⧸
      (L.exteriorFiltration D 0).comap (L.integralExteriorLattice D).subtype)≠⊤
    rw [(L.initialJL_length_det D).1]
    intro ht
    exact (L.initialJL_length_det D).2
      (IsDiscreteValuationRing.addVal_eq_top_iff.mp ht)
  have hj : DVR.value D.uniformizer D.uniformizer_irreducible
      (L.jlFrame D).det≠⊤ := by
    intro ht
    exact L.jlFrame_det_ne_zero D
      ((DVR.value_eq_top_iff D.uniformizer D.uniformizer_irreducible _).mp ht)
  let j := WithTop.untop
    (DVR.value D.uniformizer D.uniformizer_irreducible (L.jlFrame D).det) hj
  have hrel := L.initialJL_signed_value_relation D
  change DVR.value D.uniformizer D.uniformizer_irreducible (L.jlFrame D).det+
    WithTop.map (fun k:ℕ => (k:ℤ)) q =
      (n-1) • (((L.normCongruenceIndex D 0).toNat:ℤ):WithTop ℤ) at hrel
  rw [← ENat.coe_toNat hq,← WithTop.coe_untop _ hj] at hrel
  change ((j:ℤ):WithTop ℤ)+((q.toNat:ℤ):WithTop ℤ)=
    (n-1) • (((L.normCongruenceIndex D 0).toNat:ℤ):WithTop ℤ) at hrel
  have hi : j+(q.toNat:ℤ)=
      ((n-1:ℕ):ℤ)*((L.normCongruenceIndex D 0).toNat:ℤ) := by
    have h : j+(q.toNat:ℤ)=(n-1) • ((L.normCongruenceIndex D 0).toNat:ℤ) :=
      WithTop.coe_inj.mp hrel
    simpa only [nsmul_eq_mul] using h
  have hg : DVR.value D.uniformizer D.uniformizer_irreducible
      (L.gram.map (algebraMap A F)).det ≠ ⊤ := by
    intro ht
    exact L.generic_det_ne_zero ((DVR.value_eq_top_iff D.uniformizer D.uniformizer_irreducible _).mp ht)
  have hGramInt : WithTop.untop
      (DVR.value D.uniformizer D.uniformizer_irreducible (L.gram.map (algebraMap A F)).det)
      hg =
      ∑ s∈L.jordanScales D,(L.jordanRank D s:ℤ)*(s:ℤ) := by
    simp only [L.gram_jordan_signed_value D,WithTop.untop_coe]
  rw [L.physicalLatticeExponent_value D,hGramInt]
  change (n:ℤ)*(D.ramificationIndex:ℤ)+
      (∑ s∈L.jordanScales D,(L.jordanRank D s:ℤ)*(s:ℤ))-j = _
  change _ = (n:ℤ)*(D.ramificationIndex:ℤ)+
      (∑ s∈L.jordanScales D,(L.jordanRank D s:ℤ)*(s:ℤ))-
      ((n-1:ℕ):ℤ)*((L.normCongruenceIndex D 0).toNat:ℤ)+(q.toNat:ℤ)
  omega
end LocalDensityMass.BasedLattice
