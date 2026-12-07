import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoactionCoefficients
import LocalDensityMass.Foundations.HopfAlgebras.AffineFiniteCoordinateCoaction

/-! Every finite coordinate family in an affine group lies in an finite family whose entire coproducts lie in its tensor-square algebra span.
The coordinate algebra need not be of finite type. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineFiniteCoalgebraCore
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (s : Finset R)

abbrev carrier := FiniteCoordinateSubcomodule.carrier (AffineFiniteCoordinate.delta (k := k) R) s
local instance carrierFinite : Module.Finite k (carrier (k := k) R s) :=
  FiniteCoordinateSubcomodule.carrier_finite _ _
abbrev dimension := Module.finrank k (carrier (k := k) R s)
def basis : Basis (Fin (dimension (k := k) R s)) k (carrier (k := k) R s) := Module.finBasis k _
def coaction : carrier (k := k) R s →ₗ[k] carrier (k := k) R s ⊗[k] R :=
  FiniteCoordinateSubcomodule.coaction _ s (AffineFiniteCoordinate.delta_coassoc (k := k) R)
def entry (i j : Fin (dimension (k := k) R s)) : R :=
  FiniteCoactionCoefficients.coefficient (basis (k := k) R s) i (coaction (k := k) R s (basis (k := k) R s j))

/-- The literal finite list of basis values and ALL coaction matrix entries. -/
def generators : Finset R := by
  classical
  exact (Finset.univ.image fun j => (basis (k := k) R s j).val) ∪
    ((Finset.univ.product Finset.univ).image fun p => entry (k := k) R s p.1 p.2)

theorem basis_mem_generators (j : Fin (dimension (k := k) R s)) :
    (basis (k := k) R s j).val ∈ generators (k := k) R s := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
theorem entry_mem_generators (i j : Fin (dimension (k := k) R s)) :
    entry (k := k) R s i j ∈ generators (k := k) R s := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)

/-- Every carrier value is recovered inside any algebra containing this finite list. -/
theorem carrier_mem (C : Subalgebra k R) (hC : ∀ r ∈ generators (k := k) R s, r ∈ C)
    (v : carrier (k := k) R s) : v.val ∈ C := by
  have h := congrArg (carrier (k := k) R s).subtype ((basis (k := k) R s).sum_repr v)
  change (carrier (k := k) R s).subtype v ∈ C
  rw [← h]
  simp only [map_sum, map_smul]
  exact C.sum_mem fun j _ => C.smul_mem (hC _ (basis_mem_generators R s j)) _

theorem mem_subalgebra_of_mem_seed (C : Subalgebra k R) (hC : ∀ r ∈ generators (k := k) R s, r ∈ C)
    (r : R) (hr : r ∈ s) : r ∈ C :=
  carrier_mem R s C hC ⟨r, FiniteCoordinateSubcomodule.generator_mem _ s
    (AffineFiniteCoordinate.epsilon (k := k) R) (AffineFiniteCoordinate.epsilon_delta (k := k) R) r hr⟩

/-- The entire coproduct of a basis vector has its finite expansion. -/
theorem delta_basis (j : Fin (dimension (k := k) R s)) :
    comultiplication (A := k) R (basis (k := k) R s j).val =
      ∑ i, (basis (k := k) R s i).val ⊗ₜ[k] entry (k := k) R s i j := by
  have h := congrArg (TensorProduct.map (carrier (k := k) R s).subtype (LinearMap.id : R →ₗ[k] R))
    (FiniteCoactionCoefficients.expansion (basis (k := k) R s)
      (coaction (k := k) R s (basis (k := k) R s j)))
  rw [show TensorProduct.map (carrier (k := k) R s).subtype LinearMap.id
      (coaction (k := k) R s (basis (k := k) R s j)) =
        AffineFiniteCoordinate.delta (k := k) R (basis (k := k) R s j).val from
      FiniteCoordinateSubcomodule.coaction_spec _ _ _ _] at h
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, entry] at h
  change comultiplication (A := k) R (basis (k := k) R s j).val =
    ∑ i, (basis (k := k) R s i).val ⊗ₜ[k] entry (k := k) R s i j at h
  exact h

/-- Every matrix coefficient has the genuine finite matrix coproduct. -/
theorem delta_entry (i j : Fin (dimension (k := k) R s)) :
    comultiplication (A := k) R (entry (k := k) R s i j) =
      ∑ l, entry (k := k) R s i l ⊗ₜ[k] entry (k := k) R s l j :=
  FiniteCoactionCoefficients.coproduct (basis (k := k) R s) (AffineFiniteCoordinate.delta (k := k) R)
    (coaction (k := k) R s) (FiniteCoordinateSubcomodule.coaction_coassociativity _ _ _)
    i (basis (k := k) R s j)

/-- All generator coproducts have two-factor preimages in every containing algebra. -/
theorem delta_generator_mem (C : Subalgebra k R) (hC : ∀ r ∈ generators (k := k) R s, r ∈ C)
    (r : R) (hr : r ∈ generators (k := k) R s) :
    comultiplication (A := k) R r ∈ (Algebra.TensorProduct.map C.val C.val).range := by
  classical
  have ht (x y : R) (hx : x ∈ C) (hy : y ∈ C) :
      x ⊗ₜ[k] y ∈ (Algebra.TensorProduct.map C.val C.val).range := ⟨⟨x,hx⟩ ⊗ₜ[k] ⟨y,hy⟩, rfl⟩
  rcases Finset.mem_union.mp hr with hr | hr
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    rw [delta_basis]
    exact Subalgebra.sum_mem _ fun i _ => ht _ _ (hC _ (basis_mem_generators R s i)) (hC _ (entry_mem_generators R s i j))
  · obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hr
    rw [delta_entry]
    exact Subalgebra.sum_mem _ fun l _ => ht _ _ (hC _ (entry_mem_generators R s i l)) (hC _ (entry_mem_generators R s l j))

end LocalDensityMass.AffineFiniteCoalgebraCore
