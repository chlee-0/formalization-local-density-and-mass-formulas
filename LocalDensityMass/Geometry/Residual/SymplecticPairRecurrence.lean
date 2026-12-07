import LocalDensityMass.Geometry.Residual.SymplecticPairStabilizer
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Transport and orbit-stabilizer for the full alternating-isometry
 group. The orbit consists of all ordered pairs with pairing one. -/
noncomputable section
open Module Submodule
universe u v
namespace LocalDensityMass.Quadratic
variable {K : Type u} {W : Type v} [Field K] [CharP K 2]
  [AddCommGroup W] [Module K W]

/-- A full-group element transports both vectors of any two normalized
pairs. No finite-dimensional, finite-field or supplied orbit certificate is used. -/
theorem symplecticPair_exists_isometry
    (B : LinearMap.BilinForm K W) (hB : B.IsAlt) (hN : B.Nondegenerate)
    (e f e' f' : W) (hef : B e f = 1) (hef' : B e' f' = 1) :
    ∃ g : polarIsometryGroup B, g.val e = e' ∧ g.val f = f' := by
  have he : e ≠ 0 := by intro h; simp [h] at hef
  have he' : e' ≠ 0 := by intro h; simp [h] at hef'
  obtain ⟨g,_,hge⟩ := transvectionSubgroup_transitive B hB hN e e' he he'
  have hgf : B e' (g.val f) = 1 := by
    have hp := g.property e f
    rw [hge,hef] at hp
    exact hp
  obtain ⟨a,_,hae,haf⟩ := transvectionSubgroup_partner B hB e' (g.val f) f' hgf hef'
  refine ⟨a*g,?_,?_⟩
  · change a.val (g.val e) = e'
    rw [hge,hae]
  · exact haf

private theorem symplecticPair_orbit
    (B : LinearMap.BilinForm K W) (hB : B.IsAlt) (hN : B.Nondegenerate)
    (e f : W) (hef : B e f = 1) :
    MulAction.orbit (polarIsometryGroup B) (e,f) =
      {p : W × W | B p.1 p.2 = 1} := by
  ext p
  constructor
  · rintro ⟨g,rfl⟩
    change B (g.val e) (g.val f) = 1
    exact (g.property e f).trans hef
  · intro hp
    obtain ⟨g,hge,hgf⟩ := symplecticPair_exists_isometry B hB hN e f p.1 p.2 hef hp
    exact ⟨g,Prod.ext hge hgf⟩

/-- The full group is counted by all normalized ordered pairs and the
full group of the complement of the given pair. This Nat.card equality
also allows infinite fields. It does not assert finiteness there. -/
theorem symplectic_card_pair_recurrence [FiniteDimensional K W]
    (B : LinearMap.BilinForm K W) (hB : B.IsAlt) (hN : B.Nondegenerate)
    (e f : W) (hef : B e f = 1) :
    Nat.card (polarIsometryGroup B) =
      Nat.card {p : W × W // B p.1 p.2 = 1} *
        Nat.card (polarIsometryGroup
          (B.restrict (B.orthogonal (span K ({e,f} : Set W))))) := by
  calc
    _ = Nat.card (MulAction.orbit (polarIsometryGroup B) (e,f) ×
        MulAction.stabilizer (polarIsometryGroup B) (e,f)) :=
      Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
        (polarIsometryGroup B) (e,f)).symm
    _ = _ := by
      rw [Nat.card_prod, symplecticPair_orbit B hB hN e f hef,
        symplecticPair_stabilizer_card B hB hN e f hef]
      rfl

end LocalDensityMass.Quadratic
