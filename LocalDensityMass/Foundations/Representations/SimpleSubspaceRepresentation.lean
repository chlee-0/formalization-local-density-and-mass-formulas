import LocalDensityMass.Foundations.Representations.RationalSubspaceRepresentation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Minimal nonzero whole-stable subspace and simplicity of its representation. No simple-subrepresentation certificate is received. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.CoactionInvariants
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] (δ : V →ₗ[k] V ⊗[k] R)

/-- Every nonzero finite whole coaction has an minimal nonzero stable subspace. -/
theorem exists_minimal_stable [Module.Finite k V] [Nontrivial V] :
    ∃ S : Submodule k V,Stable δ S ∧ S ≠ ⊥ ∧
      ∀ U : Submodule k V,Stable δ U → U ≤ S → U = ⊥ ∨ U = S := by
  have ht : Stable δ (⊤ : Submodule k V) := by
    intro x hx
    change TensorProduct.map (⊤ : Submodule k V).mkQ LinearMap.id (δ x) = 0
    exact Subsingleton.elim _ _
  obtain ⟨S,hS,hmin⟩ := wellFounded_lt.has_min {S : Submodule k V | Stable δ S ∧ S ≠ ⊥}
    ⟨⊤,ht,top_ne_bot⟩
  refine ⟨S,hS.1,hS.2,?_⟩
  intro U hU hUS
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  · apply Or.inr
    by_contra he
    exact hmin U ⟨hU,h0⟩ (lt_of_le_of_ne hUS he)

/-- Whole minimality implies simplicity on the subspace coaction. -/
theorem subspace_simple (S : Submodule k V) (hS : Stable δ S)
    (hmin : ∀ U : Submodule k V,Stable δ U → U ≤ S → U = ⊥ ∨ U = S)
    (U : Submodule k S) (hU : Stable (subspace δ S hS) U) : U = ⊥ ∨ U = ⊤ := by
  have hm : Stable δ (U.map S.subtype) := stable_map (subspace δ S hS) U hU δ S.subtype
    (subspace_intertwine δ S hS)
  have hle : U.map S.subtype ≤ S := by
    rintro x ⟨v,hv,rfl⟩
    exact v.property
  rcases hmin _ hm hle with he | he
  · left
    apply LinearMap.map_injective S.ker_subtype
    simpa using he
  · right
    apply LinearMap.map_injective S.ker_subtype
    simpa only [Submodule.map_top,Submodule.range_subtype] using he
end LocalDensityMass.CoactionInvariants

namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation E b)

/-- Nonzero stable subspace whose same representation is whole-simple,
for every ordinary basis on that subspace. -/
theorem exists_simple_subspace [Nontrivial V] :
    ∃ S : Submodule k V, ∃ hS : CoactionInvariants.Stable (coaction E b r) S,
      S ≠ ⊥ ∧ ∀ (d : ℕ) (c : Basis (Fin d) k S),∀ U : Submodule k S,
        CoactionInvariants.Stable (coaction E c (subspaceRepresentation E b r S hS c)) U →
          U = ⊥ ∨ U = ⊤ := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  obtain ⟨S,hS,h0,hmin⟩ := CoactionInvariants.exists_minimal_stable (coaction E b r)
  refine ⟨S,hS,h0,?_⟩
  intro d c U hU
  rw [subspaceRepresentation_coaction] at hU
  exact CoactionInvariants.subspace_simple _ S hS hmin U hU
/-- The finite basis and whole-simple subrepresentation are OUTPUTS. -/
theorem exists_simple_subrepresentation [Nontrivial V] :
    ∃ S : Submodule k V, ∃ hS : CoactionInvariants.Stable (coaction E b r) S,
      ∃ d : ℕ, ∃ c : Basis (Fin d) k S,S ≠ ⊥ ∧
        ∀ U : Submodule k S,CoactionInvariants.Stable
          (coaction E c (subspaceRepresentation E b r S hS c)) U → U = ⊥ ∨ U = ⊤ := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  obtain ⟨S,hS,h0,hsimple⟩ := exists_simple_subspace E b r
  exact ⟨S,hS,Module.finrank k S,Module.finBasis k S,h0,hsimple _ _⟩
end LocalDensityMass.SchemeLinear
