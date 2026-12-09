import LocalDensityMass.Foundations.Representations.CharacterIntersectionIdeals
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateCompositionBasic
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! The finite categorical Ga product has the polynomial
coordinate scheme. Both comparison directions retain every projection. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.FiniteAdditiveProductCoordinates
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
abbrev factors (n : ℕ) : Fin n → Over (NaiveOrthogonal.Base (A := k)) := fun _ => AdditiveGroupScheme.object k
abbrev object (n : ℕ) := ∏ᶜ (factors k n)
abbrev Ring (n : ℕ) := MvPolynomial (Fin n) k
abbrev polynomial (n : ℕ) := AffineEtaleReduction.affine (A := k) (Ring k n)
def projection (n : ℕ) (i : Fin n) : polynomial k n ⟶ AdditiveGroupScheme.object k :=
  AffineEtaleReduction.affineMap (MvPolynomial.aeval fun _ : AdditiveGroupScheme.Index => MvPolynomial.X i)
variable {k}

def lift {n : ℕ} {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : Fin n → (X ⟶ AdditiveGroupScheme.object k)) : X ⟶ polynomial k n :=
  (NaiveOrthogonal.affineOverHomEquiv (Ring k n) X).symm
    (MvPolynomial.aeval fun i => CharacterIntersectionIdeals.value (p i))

theorem projection_value {n : ℕ} {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ polynomial k n) (i : Fin n) :
    CharacterIntersectionIdeals.value (p ≫ projection k n i) =
      (NaiveOrthogonal.affineOverHomEquiv (Ring k n) X p) (MvPolynomial.X i) := by
  change (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) X
    (p ≫ AffineEtaleReduction.affineMap _)) (AdditiveGroupScheme.coordinate k) = _
  rw [ComponentAffine.coordinates_spec_comp]
  simp [AdditiveGroupScheme.coordinate]

theorem lift_projection {n : ℕ} {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : Fin n → (X ⟶ AdditiveGroupScheme.object k)) (i : Fin n) :
    lift p ≫ projection k n i = p i := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  change CharacterIntersectionIdeals.value (lift p ≫ projection k n i) =
    CharacterIntersectionIdeals.value (p i)
  rw [projection_value]
  simp only [lift,Equiv.apply_symm_apply,MvPolynomial.aeval_X]

theorem hom_ext {n : ℕ} {X : Over (NaiveOrthogonal.Base (A := k))}
    (p q : X ⟶ polynomial k n) (h : ∀ i, p ≫ projection k n i = q ≫ projection k n i) : p = q := by
  apply (NaiveOrthogonal.affineOverHomEquiv (Ring k n) X).injective
  apply MvPolynomial.algHom_ext
  intro i
  have hv := congrArg CharacterIntersectionIdeals.value (h i)
  simpa only [projection_value] using hv

variable (k)
def fan (n : ℕ) : Fan (factors k n) := Fan.mk (polynomial k n) (projection k n)
def polynomialIsLimit (n : ℕ) : IsLimit (fan k n) :=
  Fan.IsLimit.mk _ (fun s => lift (fun i => s.π.app (Discrete.mk i)))
    (fun s i => lift_projection _ i)
    (fun s m hm => hom_ext m _ (fun i => (hm i).trans (lift_projection _ i).symm))

def iso (n : ℕ) : object k n ≅ polynomial k n :=
  limit.isoLimitCone ⟨fan k n,polynomialIsLimit k n⟩

theorem iso_hom_projection (n : ℕ) (i : Fin n) :
    (iso k n).hom ≫ projection k n i = Pi.π (factors k n) i :=
  limit.isoLimitCone_hom_π ⟨fan k n,polynomialIsLimit k n⟩ (Discrete.mk i)

theorem iso_inv_projection (n : ℕ) (i : Fin n) :
    (iso k n).inv ≫ Pi.π (factors k n) i = projection k n i := by
  apply (cancel_epi (iso k n).hom).mp
  rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp,iso_hom_projection]
end LocalDensityMass.FiniteAdditiveProductCoordinates
