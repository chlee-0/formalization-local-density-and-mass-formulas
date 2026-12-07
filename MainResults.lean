import LocalDensityMass.MassFormula.GanYuMassFormula
import LocalDensityMass.MassFormula.FinitePlaceDyadicFormula
import LocalDensityMass.LocalDensity.Odd.ResidualSplitForm

/-!
# Main results

Three formulas for one object: the local density `M.localDensity v` of an integral quadratic
lattice `M` over a number field `F` (totally real for the mass formula), at a finite place `v`,
the local factor of the mass formula. `tendsto_normalizedCount_localDensity` states what this
number is: the limit of the normalized counts of solutions of `XᵗGX ≡ G` modulo `πᵏ` for a Gram
matrix `G` of the completed lattice (the density of the paper and of Gan–Yu, Definition 3.5).
The three formulas are statements about this limit.

1. `mass_eq_ganYu`: the Smith–Minkowski–Siegel mass formula (Gan–Yu, Theorem 10.20, orthogonal
   case) with local factors `M.localDensity v`.
2. `localDensity_eq_dyadic`: at a place `v` above `2`, `M.localDensity v` is given by the closed
   formula of the paper (`thm:intro-density`).
3. `localDensity_eq_ganYu`: at a place above an odd prime, for every Jordan basis of the completed
   lattice, `M.localDensity v` is given by Gan–Yu, Theorem 7.3, written in the same
   residual-product shape.

With `P_a(q) = ∏_{j=1}^a (1 - q^(-2j))`, the two local formulas read
* dyadic: `2^(β + #I_ev - 1) q^N ∏_{I_ev} (1 - ε_i q^(-r_i)) P_{r_i-1}(q) ∏_{I_odd} P_{r_i}(q)`,
* odd: `2^(#I_odd + #I_ev - 1) q^N' ∏_{I_ev} (1 - ε_i q^(-r_i)) P_{r_i-1}(q) ∏_{I_odd} P_{r_i}(q)`.
In the dyadic statement the component exponent `β`, a natural number, is written as `#I_odd`
minus the number of rescaling indices
(`thm:exact-component-order`), and `N` is the volume exponent `physicalLatticeExponent`
(Cho, Theorem 3.25), whose closed formula in norm, weight and ideal invariants is
`FiniteExtension.physicalN_weighted_gap_minimum` (`thm:volume-exponent`); the index sets and
residual dimensions are described by `FiniteExtension.odd_quotient_principalMinors`. In odd residue characteristic
the index sets are the Jordan blocks of even and odd rank. In both characteristics `ε_i` is
the split sign of the residual quadratic space: +1 if split, −1 otherwise.
-/

noncomputable section

namespace LocalDensityMass.MainResults

open LocalDensityMass
open scoped BigOperators Classical

section Density

open NumberField IsDedekindDomain
open QuadFormsKB.LocalDensity

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (M : QuadraticLattice F n) (v : HeightOneSpectrum (𝓞 F))

/-- The local density is the limit of normalized counts: at every finite place `v`, with `G` the
Gram matrix of the completed lattice, `π` the chosen uniformizer and `q` the residue field size,
`½ · q^(-k·n(n-1)/2) · #{X ∈ M_n(𝓞_v / πᵏ) : XᵗGX ≡ G}` tends to `M.localDensity v` as `k → ∞`
(the density of the paper and of Gan–Yu, Definition 3.5). -/
theorem tendsto_normalizedCount_localDensity :
    let q : ℕ := Fintype.card (IsLocalRing.ResidueField (v.adicCompletionIntegers F))
    let G := (M.completionGram v).gram
    Filter.Tendsto
      (fun k : ℕ => (1 / 2 : ℝ) *
        ((q : ℝ) ^ (-((k * (n * (n - 1) / 2) : ℕ) : ℤ)) *
          (LocalDensity.congruenceCount (NF.π v) G k : ℝ)))
      Filter.atTop (nhds (M.localDensity v)) :=
  LocalDensity.hasLocalDensity_finitePlaceDensity (M.completionGram v) (NF.π v) (NF.irreducible_π v)

end Density

section Mass

open NumberField IsDedekindDomain Matrix
open QuadFormsKB (QuadForm)
open QuadFormsKB.HilbertModular (formF)
open QuadFormsKB.Lattices (IsTotallyPosDef Lat mass genusClasses)
open QuadFormsKB.OMeara (dual)
open LocalDensityMass.MassFormula (ganYuEvenDegreeRatio ganYuOddDegreeRatio)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

local notation "Places" => HeightOneSpectrum (𝓞 F)

/-- The Smith–Minkowski–Siegel mass formula in the orthogonal case of Gan–Yu, Theorem 10.20:
`M` is an integral lattice for the bilinear form with Gram matrix `L₀.gram`,
`Q₀` is totally positive definite with Hessian `2 • L₀.gram`, the field is totally real and the
rank is at least three. The local factors are the densities `M.localDensity v`
(`tendsto_normalizedCount_localDensity`), which `localDensity_eq_dyadic` and `localDensity_eq_ganYu`
evaluate. -/
theorem mass_eq_ganYu
    (hn : 3 ≤ n)
    (L₀ : BasedLattice (𝓞 F) F n)
    (Q₀ : QuadForm (𝓞 F) n) (hpd : IsTotallyPosDef (formF Q₀))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (hH : IsUnit (L₀.gram.map (algebraMap (𝓞 F) F)).det)
    (M : QuadraticLattice F n) (hM : M.ambient = L₀) :
    Multipliable (fun v : Places => M.localDensity v) ∧
      (genusClasses (formF Q₀) M.lattice).Finite ∧
      mass (formF Q₀) M.lattice = |(discr F : ℝ)| ^ (((n : ℝ) * (n - 1) / 4)) *
      ((if n % 2 = 0 then ganYuEvenDegreeRatio (n / 2 - 1) else ganYuOddDegreeRatio (n / 2))⁻¹) ^
        Module.finrank ℚ F *
      (M.lattice.1.toAddSubgroup.relIndex
        (dual (Q₀.map (algebraMap (𝓞 F) F)).toQuadraticForm M.lattice.1).toAddSubgroup : ℝ) ^
        (((n : ℝ) + 1) / 2) *
      (∏' v : Places, M.localDensity v)⁻¹ := by
  subst hM
  exact LocalDensityMass.MassFormula.mass_eq_ganYu_localDensityProduct hn M.ambient Q₀ hpd hQ₀ hH M.lattice M.isIntegral

end Mass

section LocalFactors

open NumberField IsDedekindDomain FiniteExtension
open QuadFormsKB.Analysis (resChar)
open QuadFormsKB.LocalDensity
open LocalDensityMass.Hanke.DVR (q)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (M : QuadraticLattice F n) (v : HeightOneSpectrum (𝓞 F))

local notation "K" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- The paper's closed formula (`thm:intro-density`, `thm:local-density-invariants`) for the local
factor of the mass formula at a place `v` above `2`. `K` is the completion with its canonical
`ℚ₂`-algebra structure, `L` the completed lattice over its ring of integers, and the residual
spaces, `N`, `β` and the split signs are those of `L`. This is the instance at completions of
number fields of the local theorem `hasLocalDensity_dyadic_closedFormula` (any
finite extension `K` of `ℚ₂`). Its proof follows the paper's measure argument and, to identify
the limit, also compares the finite counts with point counts of a smooth model of the
orthogonal group scheme. -/
theorem localDensity_eq_dyadic (hv : resChar v = 2) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI := MassFormula.completionPadicAlgebra v hv
    letI := MassFormula.completion_finiteDimensional v hv
    letI : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
    letI : Fintype (Residue K) := residueFintype K
    letI : CharP (Residue K) 2 := residue_charTwo K
    let D := base K
    let L := M.padicCompletionGram v (DyadicCompletion.ofResidueCharTwo v hv)
    -- residue field size, volume exponent, and component exponent
    let q : ℕ := Nat.card (Residue K)
    let N := L.physicalLatticeExponent D
    let β : ℕ := (L.oddResidualIndices D).card -
      ∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
        D.ramificationIndex - 1), if L.RescalingCondition D i then 1 else 0
    M.localDensity v =
      (2 : ℝ) ^ ((β : ℤ) + (L.evenResidualCount D : ℤ) - 1) * (q : ℝ) ^ N *
      (∏ i ∈ L.evenResidualIndices D,
        (1 - (L.densityResidualSplitSign D i : ℝ) *
          (q : ℝ) ^ (-((L.residualDimension D i / 2 : ℕ) : ℤ))) *
        (pFactor q (L.residualDimension D i / 2 - 1) : ℝ)) *
      ∏ i ∈ L.oddResidualIndices D, (pFactor q (L.residualDimension D i / 2) : ℝ) :=
  M.localDensity_eq_dyadicProduct_of_resChar_eq_two v hv

local notation "κ" => IsLocalRing.ResidueField 𝔬

/-- Gan–Yu, Theorem 7.3 (orthogonal case), for the local factor of the mass formula at a place
`v` above an odd prime, in the residual-product shape of the dyadic formula: for every Jordan
basis `J` of the completed lattice, the blocks of even and odd rank play the roles of `I_ev` and
`I_odd`, and each even-block sign is the split sign of its residual quadratic space. -/
theorem localDensity_eq_ganYu (hv : resChar v ≠ 2)
    (J : LocalDensity.Odd.JordanBasis (M.completionGram v) (NF.π v)) :
      M.localDensity v =
        (2 : ℝ) ^ ((J.evenBlocks.card : ℤ) + (J.oddBlocks.card : ℤ) - 1) *
          (q 𝔬 : ℝ) ^ J.Nodd *
          (∏ i ∈ J.evenBlocks,
            (1 - (J.residualSplitSign κ i : ℝ) * (q 𝔬 : ℝ) ^ (-(J.halfRank i : ℤ))) *
              (pFactor (q 𝔬) (J.halfRank i - 1) : ℝ)) *
          ∏ i ∈ J.oddBlocks, (pFactor (q 𝔬) (J.halfRank i) : ℝ) :=
  M.localDensity_eq_ganYuSplitForm v hv J

end LocalFactors

end LocalDensityMass.MainResults

#print axioms LocalDensityMass.MainResults.mass_eq_ganYu
#print axioms LocalDensityMass.MainResults.localDensity_eq_dyadic
#print axioms LocalDensityMass.MainResults.localDensity_eq_ganYu
#print axioms LocalDensityMass.MainResults.tendsto_normalizedCount_localDensity
