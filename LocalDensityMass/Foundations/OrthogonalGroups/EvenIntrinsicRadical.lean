import LocalDensityMass.Lattice.HyperbolicExistence
import LocalDensityMass.Foundations.OrthogonalGroups.TwoBinaryRadical

/-! Even-rank source intrinsic radical, by hyperbolic removal.
Henselianity is explicit generically and derived for finite extensions of Q_2.
-/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] [HenselianLocalRing A]
variable (D : DyadicBase A κ)

/-- Even-rank lem:beta-intrinsic-radical. The induction constructs its hyperbolic summands. The base normal forms are constructed, not supplied. -/
theorem intrinsicRadical_even_odd_iff_defect {n : ℕ} (L : BasedLattice A F n)
    (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1)
    (hn : Even n) :
    Odd (L.residualDimension D 0) ↔
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        ((-1 : F)^(n/2)*(L.gram.map (algebraMap A F)).det) =
          ((D.ramificationIndex+L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 : ℕ) : ℕ∞) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h2 : n=2
    · subst n
      have hdet : (L.gram.map (algebraMap A F)).det = algebraMap A F L.gram.det :=
        (RingHom.map_det (algebraMap A F) L.gram).symm
      rw [hdet]
      simpa only [Nat.reduceDiv,pow_one,neg_one_mul,map_neg] using
        L.intrinsicRadical_binary_odd_iff_defect D hM hν hω ho
    by_cases h4 : n=4
    · subst n
      have hdet : (L.gram.map (algebraMap A F)).det = algebraMap A F L.gram.det :=
        (RingHom.map_det (algebraMap A F) L.gram).symm
      rw [hdet]
      simpa only [Nat.reduceDiv,neg_one_sq,one_mul] using
        L.intrinsicRadical_rankFour_odd_iff_defect D hM hν hω ho
    have hlarge : 6≤n := by
      obtain ⟨k,hk⟩ := hn
      have hp := L.rank_pos
      omega
    obtain ⟨m,hm⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    subst n
    obtain ⟨C,⟨S⟩⟩ := exists_hyperbolicSplitting L D hM hν hω ho hlarge
    have hC := S.complement_modular D.uniformizer D.uniformizer_irreducible.ne_zero hM
    obtain ⟨hcn,hcw⟩ := S.canonicalExponents D hM
    have hne : Even m := by
      obtain ⟨k,hk⟩ := hn
      exact ⟨k-1,by omega⟩
    have hc := ih m (by omega) C hC (by rwa [← hcn]) (by rwa [← hcw])
      (by rwa [← hcn]) hne
    apply (S.odd_iff_defect_transport D
      (L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)).mpr
    simpa only [hcn] using hc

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

/-- The full source even-rank criterion over every finite extension of Q_2,
without a Henselianity, normal-form, splitting or finite-defect certificate. -/
theorem intrinsicRadical_even_odd_iff_defect
    (hM : L.IsModular (base F).uniformizer 0)
    (hν : L.canonicalNormExponent (base F).uniformizer (base F).uniformizer_irreducible 0 <
      (base F).ramificationIndex)
    (hω : L.canonicalWeightExponent (base F).uniformizer (base F).uniformizer_irreducible 0 =
      (base F).ramificationIndex)
    (ho : ((base F).ramificationIndex-
      L.canonicalNormExponent (base F).uniformizer (base F).uniformizer_irreducible 0)%2=1)
    (hn : Even n) :
    Odd (L.residualDimension (base F) 0) ↔
      QuadraticDefect.exponent (A := Integers F) (base F).uniformizer (base F).uniformizer_irreducible
        ((-1 : F)^(n/2)*(L.gram.map (algebraMap (Integers F) F)).det) =
          (((base F).ramificationIndex+
            L.canonicalNormExponent (base F).uniformizer (base F).uniformizer_irreducible 0 : ℕ) : ℕ∞) := by
  letI := integer_henselian F
  exact BasedLattice.intrinsicRadical_even_odd_iff_defect (base F) L hM hν hω ho hn

end LocalDensityMass.FiniteExtension
