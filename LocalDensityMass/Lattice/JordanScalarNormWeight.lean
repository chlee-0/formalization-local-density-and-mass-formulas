import LocalDensityMass.Lattice.OrthogonalSums
import LocalDensityMass.Lattice.ScalarWeightFormula
import LocalDensityMass.Foundations.OrthogonalGroups.RadicalInvariants
import LocalDensityMass.Lattice.JordanGrouping

/-! Jordan specialization of `lem:beta-sum-norm-groups` and its application to
A_i. The blocks and norm generators
come from the same integral Jordan assembly. -/
noncomputable section

namespace LocalDensityMass.BasedLattice.JordanAssembly

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable {L : BasedLattice A F n} (D : DyadicBase A κ)
variable (J : L.JordanAssembly D.uniformizer)

/-- The scalar sum, using the embedded integral block forms. -/
def jordanScalarSum (k : J.index → ℕ) : Submodule A (Fin n → A) :=
  ⨆ j, L.scalarLattice (J.decomposition.blockRange j) (D.uniformizer ^ (k j))

/-- First minimum for an arbitrary Jordan assembly and scalings. -/
theorem jordanScalarSum_normExponent (k : J.index → ℕ) :
    L.normExponent (jordanScalarSum D J k) D.uniformizer D.uniformizer_irreducible =
      ⨅ j, ((2*k j : ℕ) + L.normExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible) :=
  L.scalarSum_normExponent D _ J.decomposition.orthogonalFamily k

/-- A minimizing block exists; nonemptiness is derived from the assembly. -/
theorem jordanScalarSum_exists_minimizer (k : J.index → ℕ) :
    ∃ p, ∀ j,
      ((2*k p : ℕ) + L.normExponent (J.decomposition.blockRange p)
        D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ) + L.normExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible) := by
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  letI : Nonempty J.index := J.decomposition.index_nonempty
  exact L.scalarSum_exists_minimizer D (fun j => J.decomposition.blockRange j) k

/-- Second minimum, with norm generators and their nonvanishing
constructed internally. Only the choice of a minimizing index is an input. -/
theorem jordanScalarSum_weightExponent (k : J.index → ℕ) (p : J.index)
    (hmin : ∀ j,
      ((2*k p : ℕ) + L.normExponent (J.decomposition.blockRange p)
        D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ) + L.normExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible)) :
    L.weightExponent (jordanScalarSum D J k) D.uniformizer D.uniformizer_irreducible =
      L.scalarWeightMinimum D (fun j => J.decomposition.blockRange j) k
        (J.toFiniteModularAssembly.blockNormGenerator D.uniformizer_irreducible) p := by
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  exact L.scalarSum_weightExponent D _ J.decomposition.orthogonalFamily k
    (J.toFiniteModularAssembly.blockNormGenerator D.uniformizer_irreducible)
    (J.toFiniteModularAssembly.blockNormGenerator_spec D.uniformizer_irreducible) p
    (J.toFiniteModularAssembly.blockNormGenerator_ne_zero D.uniformizer_irreducible p) hmin

/-- The second minimum is independent of the minimizing Jordan block. -/
theorem jordanScalarSum_weightMinimum_independent (k : J.index → ℕ) (p q : J.index)
    (hminp : ∀ j,
      ((2*k p : ℕ) + L.normExponent (J.decomposition.blockRange p)
        D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ) + L.normExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible))
    (hminq : ∀ j,
      ((2*k q : ℕ) + L.normExponent (J.decomposition.blockRange q)
        D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ) + L.normExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible)) :
    L.scalarWeightMinimum D (fun j => J.decomposition.blockRange j) k
        (J.toFiniteModularAssembly.blockNormGenerator D.uniformizer_irreducible) p =
      L.scalarWeightMinimum D (fun j => J.decomposition.blockRange j) k
        (J.toFiniteModularAssembly.blockNormGenerator D.uniformizer_irreducible) q := by
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  exact L.scalarWeightMinimum_independent D _ J.decomposition.orthogonalFamily k
    (J.toFiniteModularAssembly.blockNormGenerator D.uniformizer_irreducible)
    (J.toFiniteModularAssembly.blockNormGenerator_spec D.uniformizer_irreducible) p q
    (J.toFiniteModularAssembly.blockNormGenerator_ne_zero D.uniformizer_irreducible p)
    (J.toFiniteModularAssembly.blockNormGenerator_ne_zero D.uniformizer_irreducible q)
    hminp hminq

/-- The canonical A_i norm exponent in the same Jordan coordinates. Natural
subtraction is the source max(0, i-s_j); finiteness precedes the canonical cast. -/
theorem pairingLattice_normExponent_eq_jordan (i : ℕ) :
    (L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i : ℕ∞) =
      ⨅ j, ((2*(i-J.scale j) : ℕ) + L.normExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible) := by
  rw [L.canonicalNormExponent_spec,
    J.decomposition.pairingLattice_jordan D.uniformizer
      D.uniformizer_irreducible.ne_zero J.scale J.modular i]
  exact L.scalarSum_normExponent D _ J.decomposition.orthogonalFamily
    (fun j => i-J.scale j)

/-- The canonical A_i weight exponent, with the same block norm generators and
minimizing-index premise as the scalar formula. -/
theorem pairingLattice_weightExponent_eq_jordan (i : ℕ) (p : J.index)
    (hmin : ∀ j,
      ((2*(i-J.scale p) : ℕ) + L.normExponent (J.decomposition.blockRange p)
        D.uniformizer D.uniformizer_irreducible) ≤
      ((2*(i-J.scale j) : ℕ) + L.normExponent (J.decomposition.blockRange j)
        D.uniformizer D.uniformizer_irreducible)) :
    (L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i : ℕ∞) =
      L.scalarWeightMinimum D (fun j => J.decomposition.blockRange j)
        (fun j => i-J.scale j)
        (J.toFiniteModularAssembly.blockNormGenerator D.uniformizer_irreducible) p := by
  letI : Fintype J.index := J.toFiniteModularAssembly.fintype
  rw [L.canonicalWeightExponent_spec,
    J.decomposition.pairingLattice_jordan D.uniformizer
      D.uniformizer_irreducible.ne_zero J.scale J.modular i]
  exact L.scalarSum_weightExponent D _ J.decomposition.orthogonalFamily
    (fun j => i-J.scale j)
    (J.toFiniteModularAssembly.blockNormGenerator D.uniformizer_irreducible)
    (J.toFiniteModularAssembly.blockNormGenerator_spec D.uniformizer_irreducible) p
    (J.toFiniteModularAssembly.blockNormGenerator_ne_zero D.uniformizer_irreducible p) hmin

end LocalDensityMass.BasedLattice.JordanAssembly
