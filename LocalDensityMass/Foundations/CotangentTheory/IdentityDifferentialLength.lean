import LocalDensityMass.Foundations.CotangentTheory.AffineIdentityDifferential
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Finiteness.Cardinality

/-! The torsion length at identity over the source complete DVR.
Finiteness follows from finite generation and finite principal-power quotients;
no smoothness or decrease hypothesis is used. -/
noncomputable section
open scoped TensorProduct nonZeroDivisors
namespace LocalDensityMass
universe u

/-- Finite generators of a torsion submodule have a common nonzero annihilator. -/
theorem torsion_common_annihilator {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [IsNoetherianRing A] [Module.Finite A M] :
    ∃ c : A, c ≠ 0 ∧ ∀ x : Submodule.torsion A M, c • x = 0 := by
  classical
  let T := Submodule.torsion A M
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := T)
  have h (i : Fin n) : ∃ a : A⁰, a • (s i : M) = 0 := (s i).property
  choose a ha using h
  let c : A := ∏ i, (a i : A)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.coe_ne_zero (a i)
  have hcs (i : Fin n) : c • s i = 0 := by
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem (fun i => (a i : A)) (Finset.mem_univ i)
    apply Subtype.ext
    change (∏ i, (a i : A)) • (s i : M) = 0
    have hai : (a i : A) • (s i : M) = 0 := ha i
    rw [hb, mul_smul, smul_comm, hai, smul_zero]
  refine ⟨c, hc, fun x => ?_⟩
  have hx : x ∈ Submodule.span A (Set.range s) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hcs i
  | zero => exact smul_zero _
  | add x y _ _ hx hy => rw [smul_add, hx, hy, zero_add]
  | smul r x _ hx => rw [smul_comm, hx, smul_zero]

/-- Dyadic residue data make every finite module's torsion submodule finite. -/
theorem torsion_finite {A κ M : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (D : DyadicBase A κ) :
    Finite (Submodule.torsion A M) := by
  let T := Submodule.torsion A M
  obtain ⟨c, hc, hcx⟩ := torsion_common_annihilator (A := A) (M := M)
  have hI : Module.annihilator A T ≠ ⊥ := by
    intro hI
    have hmem : c ∈ Module.annihilator A T := Module.mem_annihilator.mpr hcx
    rw [hI, Ideal.mem_bot] at hmem
    exact hc hmem
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI
    D.uniformizer_irreducible
  letI : Finite (A ⧸ Module.annihilator A T) := by
    rw [hn]
    exact D.quotient_finite n
  letI : Module (A ⧸ Module.annihilator A T) T := Module.quotientAnnihilator (R := A) (M := T)
  letI : IsScalarTower A (A ⧸ Module.annihilator A T) T :=
    Module.IsTorsionBySet.isScalarTower (Module.isTorsionBySet_annihilator A T)
  letI : Module.Finite (A ⧸ Module.annihilator A T) T :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ Module.annihilator A T) T
  exact Module.finite_of_finite (A ⧸ Module.annihilator A T)

namespace AffineEtaleReduction.IdentityDifferential
variable {A : Type u} [CommRing A] [IsDomain A]
variable (R : Type u) [CommRing R] [Algebra A R] (ε : R →ₐ[A] A)

/-- The defect is the length of the torsion submodule, initially in ℕ∞. -/
def torsionLength : ℕ∞ := _root_.Module.length A (Submodule.torsion A (Module R ε))

theorem torsionLength_ne_top {κ : Type u} [IsDiscreteValuationRing A] [CharZero A]
    [Field κ] [Fintype κ] [CharP κ 2] [Algebra.FiniteType A R] (D : DyadicBase A κ) :
    torsionLength R ε ≠ ⊤ := by
  letI := torsion_finite (M := Module R ε) D
  letI : IsArtinian A (Submodule.torsion A (Module R ε)) := isArtinian_of_finite
  exact _root_.Module.length_ne_top

/-- A natural-number defect only after finiteness of the literal length is proved. -/
def defect {κ : Type u} [IsDiscreteValuationRing A] [CharZero A]
    [Field κ] [Fintype κ] [CharP κ 2] [Algebra.FiniteType A R]
    (_D : DyadicBase A κ) : ℕ := (torsionLength R ε).toNat

theorem defect_coe {κ : Type u} [IsDiscreteValuationRing A] [CharZero A]
    [Field κ] [Fintype κ] [CharP κ 2] [Algebra.FiniteType A R] (D : DyadicBase A κ) :
    (defect R ε D : ℕ∞) = torsionLength R ε :=
  ENat.coe_toNat (torsionLength_ne_top R ε D)

end AffineEtaleReduction.IdentityDifferential

namespace AffineEtaleReduction.GroupAlgebra
open CategoryTheory AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]

/-- The finite natural torsion defect of the bundled group's identity. -/
def identityDefect (G : GroupAlgebra A) (D : DyadicBase A κ) : ℕ :=
  IdentityDifferential.defect G.carrier (counit (A := A) G.carrier) D

theorem identityDefect_coe (G : GroupAlgebra A) (D : DyadicBase A κ) :
    (G.identityDefect D : ℕ∞) =
      _root_.Module.length A (Submodule.torsion A (identityDifferential (A := A) G.carrier)) :=
  IdentityDifferential.defect_coe G.carrier (counit (A := A) G.carrier) D

end AffineEtaleReduction.GroupAlgebra

namespace BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- The stage's defect uses its same recursively constructed group and counit. -/
def geometricDilatationStage_identityDefect (L : BasedLattice A F n) (D : DyadicBase A κ)
    (m : ℕ) : ℕ := (L.geometricDilatationStage D m).identityDefect D

theorem geometricDilatationStage_identityDefect_coe (L : BasedLattice A F n)
    (D : DyadicBase A κ) (m : ℕ) :
    (L.geometricDilatationStage_identityDefect D m : ℕ∞) =
      _root_.Module.length A (Submodule.torsion A
        (AffineEtaleReduction.identityDifferential (A := A) (L.geometricDilatationStage D m).carrier)) :=
  (L.geometricDilatationStage D m).identityDefect_coe D

end BasedLattice
end LocalDensityMass
