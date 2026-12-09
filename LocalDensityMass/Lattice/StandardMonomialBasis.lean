import LocalDensityMass.Foundations.LatticeTheory.UnitLeadingNormalForms
import Mathlib.RingTheory.Flat.Basic

/-! Basis from whole standard spanning and independence. The index set
may be infinite or empty. No whole-module finiteness is assumed. -/
noncomputable section
namespace LocalDensityMass.StandardMonomialBasis
variable {σ k T : Type*} [CommRing k] [CommRing T] [Algebra k T]

/-- True standard coefficient submodule of the polynomial module. -/
def space (U : Set (σ →₀ ℕ)) : Submodule k (MvPolynomial σ k) :=
  AddMonoidAlgebra.supported k k Uᶜ

/-- Coefficient support condition identifies membership in this submodule. -/
theorem mem_space (U : Set (σ →₀ ℕ)) (p : MvPolynomial σ k) :
    p ∈ space U ↔ UnitLeadingNormalForms.Standard U p := by
  rfl

/-- Whole receiving representations and proved standard independence construct a basis. -/
theorem basis (U : Set (σ →₀ ℕ)) (f : MvPolynomial σ k →ₐ[k] T)
    (hind : ∀ p : MvPolynomial σ k, UnitLeadingNormalForms.Standard U p → f p = 0 → p = 0)
    (hrep : ∀ z : T, ∃ p : MvPolynomial σ k, f p = z ∧ UnitLeadingNormalForms.Standard U p) :
    ∃ b : Module.Basis ↥(Uᶜ) k T, ∀ d : ↥(Uᶜ), b d = f (MvPolynomial.monomial d.val 1) := by
  classical
  let V := space (k := k) U
  let l : V →ₗ[k] T := f.toLinearMap.domRestrict V
  have hbij : Function.Bijective l := by
    constructor
    · intro p q hpq
      apply Subtype.ext
      exact UnitLeadingNormalForms.unique U f.toRingHom hind
        ((mem_space U p.val).mp p.property) ((mem_space U q.val).mp q.property) hpq
    · intro z
      obtain ⟨p,hp,hstd⟩ := hrep z
      exact ⟨⟨p,(mem_space U p).mpr hstd⟩,hp⟩
  let e : V ≃ₗ[k] T := LinearEquiv.ofBijective l hbij
  let c : Module.Basis ↥(Uᶜ) k V := Finsupp.basisSingleOne.map
    (AddMonoidAlgebra.supportedEquivFinsupp (S := k) (R := k) Uᶜ).symm
  refine ⟨c.map e,?_⟩
  intro d
  rw [Module.Basis.map_apply]
  change f (((AddMonoidAlgebra.supportedEquivFinsupp (S := k) (R := k) Uᶜ).symm
    (Finsupp.single d 1) : V).val) = f (MvPolynomial.monomial d.val 1)
  apply congrArg f
  apply (AddMonoidAlgebra.coeffLinearEquiv k).injective
  change ((Finsupp.supportedEquivFinsupp (M := k) (R := k) Uᶜ).symm
    (Finsupp.single d 1)).val = Finsupp.single d.val 1
  exact Finsupp.supportedEquivFinsupp_symm_single Uᶜ d 1

/-- A constructed basis gives module freeness and flatness. -/
theorem free_flat (U : Set (σ →₀ ℕ)) (f : MvPolynomial σ k →ₐ[k] T)
    (hind : ∀ p : MvPolynomial σ k, UnitLeadingNormalForms.Standard U p → f p = 0 → p = 0)
    (hrep : ∀ z : T, ∃ p : MvPolynomial σ k, f p = z ∧ UnitLeadingNormalForms.Standard U p) :
    Module.Free k T ∧ Module.Flat k T := by
  obtain ⟨b,_⟩ := basis U f hind hrep
  letI := Module.Free.of_basis b
  exact ⟨inferInstance,Module.Flat.of_free⟩
end LocalDensityMass.StandardMonomialBasis
