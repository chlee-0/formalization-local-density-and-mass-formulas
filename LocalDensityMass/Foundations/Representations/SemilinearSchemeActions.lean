import LocalDensityMass.Foundations.FiniteGroups.SemilinearFieldTestTowersScheme

/-! Inverse-scalar actions on whole scheme morphisms. Group operations
remain in the field fibres and use their proper shifted test structures. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.SemilinearSchemeAction
universe u
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (G : Scheme.{u}) (e : (E ≃ₐ[k] E) → (G ≅ G))
  (hid : (e (AlgEquiv.refl : E ≃ₐ[k] E)).hom = 𝟙 G)
  (hcomp : ∀ σ τ, (e (σ.trans τ)).hom = (e τ).hom ≫ (e σ).hom)

/-- Real left action on every underlying scheme test, from scalar isos. -/
def action (S : Scheme.{u}) : MulAction (E ≃ₐ[k] E) (S ⟶ G) where
  smul σ p := p ≫ (e σ.symm).hom
  one_smul p := by
    change p ≫ (e (AlgEquiv.refl : E ≃ₐ[k] E)).hom = p
    rw [hid, Category.comp_id]
  mul_smul σ τ p := by
    change p ≫ (e ((τ.trans σ).symm)).hom = (p ≫ (e τ.symm).hom) ≫ (e σ.symm).hom
    have h : (τ.trans σ).symm = σ.symm.trans τ.symm := by
      ext a
      exact AlgEquiv.symm_trans_apply τ σ a
    rw [h, hcomp, Category.assoc]

/-- All coefficients and the scheme map are retained by inverse scalars. -/
theorem action_smul (S : Scheme.{u}) (σ : E ≃ₐ[k] E) (p : S ⟶ G) :
    letI := action G e hid hcomp S
    σ • p = p ≫ (e σ.symm).hom := rfl

/-- Every test morphism retains naturality of the whole action. -/
theorem action_natural {S T : Scheme.{u}} (q : S ⟶ T) (σ : E ≃ₐ[k] E) (p : T ⟶ G) :
    letI := action G e hid hcomp S
    letI := action G e hid hcomp T
    σ • (q ≫ p) = q ≫ (σ • p) := by
  change (q ≫ p) ≫ (e σ.symm).hom = q ≫ (p ≫ (e σ.symm).hom)
  exact Category.assoc _ _ _
end LocalDensityMass.SemilinearSchemeAction
