import LocalDensityMass.Foundations.HopfAlgebras.CoalgebraSubspaceRestriction
import LocalDensityMass.Foundations.HopfAlgebras.AffineFiniteCoalgebraCore
import LocalDensityMass.Geometry.Smoothening.AffineHopf

/-! Finite subcoalgebras of affine group coordinates.
The finite cut is LINEAR, not an algebra or a Frobenius-stable closure. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineFiniteCoalgebra
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (s : Finset R)

/-- Same coordinate coalgebra, with its existing scalar action. -/
def ambient : Coalgebra k R := (AffineHopf.bialgebra (k := k) R).toCoalgebra
local instance ownAmbient : Coalgebra k R := ambient (k := k) R

abbrev space : Submodule k R := Submodule.span k (AffineFiniteCoalgebraCore.generators (k := k) R s : Set R)

theorem finite : Module.Finite k (space (k := k) R s) :=
  Module.Finite.span_of_finite k (AffineFiniteCoalgebraCore.generators (k := k) R s).finite_toSet

theorem generator_mem (r : R) (hr : r ∈ AffineFiniteCoalgebraCore.generators (k := k) R s) :
    r ∈ space (k := k) R s := Submodule.subset_span hr

/-- Every vector in the earlier finite coaction carrier lies in this cut. -/
theorem carrier_mem (v : AffineFiniteCoalgebraCore.carrier (k := k) R s) :
    v.val ∈ space (k := k) R s := by
  have h := congrArg (AffineFiniteCoalgebraCore.carrier (k := k) R s).subtype
    ((AffineFiniteCoalgebraCore.basis (k := k) R s).sum_repr v)
  change (AffineFiniteCoalgebraCore.carrier (k := k) R s).subtype v ∈ _
  rw [← h]
  simp only [map_sum,map_smul]
  exact (space (k := k) R s).sum_mem fun i _ =>
    (space (k := k) R s).smul_mem _ (generator_mem R s _
      (AffineFiniteCoalgebraCore.basis_mem_generators R s i))

/-- Counit recovers every coefficient,including an empty family. -/
theorem mem_space_of_mem_seed (r : R) (hr : r ∈ s) : r ∈ space (k := k) R s :=
  carrier_mem R s ⟨r,FiniteCoordinateSubcomodule.generator_mem _ s
    (AffineFiniteCoordinate.epsilon (k := k) R) (AffineFiniteCoordinate.epsilon_delta (k := k) R) r hr⟩

/-- Both entire tensor factors stay in the same finite LINEAR cut. -/
theorem generator_stable (r : R) (hr : r ∈ AffineFiniteCoalgebraCore.generators (k := k) R s) :
    Coalgebra.comul (R := k) r ∈ LinearMap.range (CoalgebraSubspaceRestriction.square (space (k := k) R s)) := by
  classical
  let V := space (k := k) R s
  have ht (x y : R) (hx : x ∈ V) (hy : y ∈ V) :
      x ⊗ₜ[k] y ∈ LinearMap.range (CoalgebraSubspaceRestriction.square V) :=
    ⟨(⟨x,hx⟩ : V) ⊗ₜ[k] (⟨y,hy⟩ : V),rfl⟩
  change comultiplication (A := k) R r ∈ _
  rcases Finset.mem_union.mp hr with hr | hr
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    rw [AffineFiniteCoalgebraCore.delta_basis]
    exact (LinearMap.range (CoalgebraSubspaceRestriction.square V)).sum_mem fun j _ =>
      ht _ _ (generator_mem R s _ (AffineFiniteCoalgebraCore.basis_mem_generators R s j))
        (generator_mem R s _ (AffineFiniteCoalgebraCore.entry_mem_generators R s j i))
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hr
    rw [AffineFiniteCoalgebraCore.delta_entry]
    exact (LinearMap.range (CoalgebraSubspaceRestriction.square V)).sum_mem fun l _ =>
      ht _ _ (generator_mem R s _ (AffineFiniteCoalgebraCore.entry_mem_generators R s i l))
        (generator_mem R s _ (AffineFiniteCoalgebraCore.entry_mem_generators R s l j))

theorem stable (x : space (k := k) R s) :
    Coalgebra.comul (R := k) x.val ∈
      LinearMap.range (CoalgebraSubspaceRestriction.square (space (k := k) R s)) := by
  refine Submodule.span_induction (p := fun r _ => Coalgebra.comul (R := k) r ∈
    LinearMap.range (CoalgebraSubspaceRestriction.square (space (k := k) R s)))
    (fun r hr => generator_stable R s r hr) ?_ (fun a b _ _ ha hb => ?_)
    (fun c r _ hr => ?_) x.property
  · simp
  · simpa only [map_add] using (LinearMap.range (CoalgebraSubspaceRestriction.square (space (k := k) R s))).add_mem ha hb
  · simpa only [map_smul] using (LinearMap.range (CoalgebraSubspaceRestriction.square (space (k := k) R s))).smul_mem c hr

/-- Restricted coalgebra, with all its laws. -/
def coalgebra : Coalgebra k (space (k := k) R s) :=
  CoalgebraSubspaceRestriction.coalgebra (k := k) (R := R) (space (k := k) R s) (stable R s)

/-- Injective inclusion, with both entire coalgebra triangles. -/
def inclusion : letI := coalgebra (k := k) R s; space (k := k) R s →ₗc[k] R :=
  CoalgebraSubspaceRestriction.inclusion (k := k) (R := R) (space (k := k) R s) (stable R s)

theorem inclusion_injective : letI := coalgebra (k := k) R s; Function.Injective (inclusion (k := k) R s) :=
  (space (k := k) R s).injective_subtype

end LocalDensityMass.AffineFiniteCoalgebra
