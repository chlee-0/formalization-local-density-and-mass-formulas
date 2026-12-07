import LocalDensityMass.Foundations.HopfAlgebras.AffineFiniteCoalgebraCore
import LocalDensityMass.Foundations.HopfAlgebras.AffineGroupAntipode
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroupFactor

/-! Finitely generated Hopf pieces in any affine group algebra.
The finite list, antipode restriction and whole coproduct preimages are constructed
from the given coordinates, with no finite-type premise on the ambient algebra. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineFiniteHopfPiece
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (s : Finset R)

/-- Close the finite whole-coalgebra coefficient family under the inverse. -/
def generators : Finset R := by
  classical
  exact AffineFiniteCoalgebraCore.generators (k := k) R s ∪
    (AffineFiniteCoalgebraCore.generators (k := k) R s).image (coinverse (A := k) R)
def algebra : Subalgebra k R := Algebra.adjoin k (generators (k := k) R s : Set R)

theorem finiteType : Algebra.FiniteType k (algebra (k := k) R s) :=
  (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)

theorem core_mem (r : R) (hr : r ∈ AffineFiniteCoalgebraCore.generators (k := k) R s) :
    r ∈ algebra (k := k) R s := by
  classical
  exact Algebra.subset_adjoin (Finset.mem_union_left _ hr)
theorem mem_algebra_of_mem_seed (r : R) (hr : r ∈ s) : r ∈ algebra (k := k) R s :=
  AffineFiniteCoalgebraCore.mem_subalgebra_of_mem_seed R s _ (core_mem R s) r hr

/-- The involution closes the entire algebra, not just its finite list. -/
theorem inverse_mem {r : R} (hr : r ∈ algebra (k := k) R s) :
    coinverse (A := k) R r ∈ algebra (k := k) R s := by
  have hle : algebra (k := k) R s ≤ (algebra (k := k) R s).comap (coinverse (A := k) R) := by
    apply Algebra.adjoin_le
    intro x hx
    classical
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      change coinverse (A := k) R (coinverse (A := k) R y) ∈ algebra (k := k) R s
      have h := congrArg (fun f : R →ₐ[k] R => f y) (AffineGroupCoalgebra.coinverse_square (k := k) R)
      rw [show coinverse (A := k) R (coinverse (A := k) R y) = y from h]
      exact core_mem R s y hy
  exact hle hr

def inverse : algebra (k := k) R s →ₐ[k] algebra (k := k) R s :=
  ((coinverse (A := k) R).comp (algebra (k := k) R s).val).codRestrict _
    (fun x => inverse_mem R s x.property)

theorem inverse_coordinates : (algebra (k := k) R s).val.comp (inverse R s) =
    (coinverse (A := k) R).comp (algebra (k := k) R s).val := rfl

/-- Every entire coproduct lies in the tensor-square inclusion image. -/
theorem delta_mem {r : R} (hr : r ∈ algebra (k := k) R s) :
    comultiplication (A := k) R r ∈
      (Algebra.TensorProduct.map (algebra (k := k) R s).val (algebra (k := k) R s).val).range := by
  let C := algebra (k := k) R s
  let i := Algebra.TensorProduct.map C.val C.val
  have hle : C ≤ i.range.comap (comultiplication (A := k) R) := by
    apply Algebra.adjoin_le
    intro x hx
    classical
    rcases Finset.mem_union.mp hx with hx | hx
    · exact AffineFiniteCoalgebraCore.delta_generator_mem R s C (core_mem R s) x hx
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,hw⟩ := AffineFiniteCoalgebraCore.delta_generator_mem R s C (core_mem R s) y hy
      change i w = comultiplication (A := k) R y at hw
      refine ⟨Algebra.TensorProduct.comm k C C (Algebra.TensorProduct.map (inverse R s) (inverse R s) w), ?_⟩
      change i _ = comultiplication (A := k) R (coinverse (A := k) R y)
      have he : i (Algebra.TensorProduct.comm k C C (Algebra.TensorProduct.map (inverse R s) (inverse R s) w)) =
          Algebra.TensorProduct.comm k R R (Algebra.TensorProduct.map (coinverse (A := k) R) (coinverse (A := k) R) (i w)) := by
        clear hw
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul a b => rfl
      rw [he, hw]
      exact (congrArg (fun f : R →ₐ[k] R ⊗[k] R => f y)
        (AffineGroupCoalgebra.coinverse_coproduct (k := k) R)).symm
  exact hle hr

def deltaValue (r : algebra (k := k) R s) : algebra (k := k) R s ⊗[k] algebra (k := k) R s :=
  Classical.choose (delta_mem R s r.property)
theorem deltaValue_spec (r : algebra (k := k) R s) :
    Algebra.TensorProduct.map (algebra (k := k) R s).val (algebra (k := k) R s).val (deltaValue R s r) =
      comultiplication (A := k) R r.val := Classical.choose_spec (delta_mem R s r.property)

/-- Whole algebra coproduct, with every algebra law reflected by injection. -/
def delta : algebra (k := k) R s →ₐ[k] algebra (k := k) R s ⊗[k] algebra (k := k) R s where
  toFun := deltaValue R s
  map_zero' := by
    apply TensorSubalgebraIntersection.square_injective (algebra (k := k) R s)
    rw [deltaValue_spec, map_zero]; exact map_zero _
  map_one' := by
    apply TensorSubalgebraIntersection.square_injective (algebra (k := k) R s)
    rw [deltaValue_spec, map_one]; exact map_one _
  map_add' x y := by
    apply TensorSubalgebraIntersection.square_injective (algebra (k := k) R s)
    rw [map_add, deltaValue_spec, deltaValue_spec, deltaValue_spec]; exact map_add _ _ _
  map_mul' x y := by
    apply TensorSubalgebraIntersection.square_injective (algebra (k := k) R s)
    rw [map_mul, deltaValue_spec, deltaValue_spec, deltaValue_spec]; exact map_mul _ _ _
  commutes' a := by
    apply TensorSubalgebraIntersection.square_injective (algebra (k := k) R s)
    rw [deltaValue_spec]
    exact (congrArg (comultiplication (A := k) R) ((algebra (k := k) R s).val.commutes a)).trans
      ((comultiplication (A := k) R).commutes a) |>.trans
        ((Algebra.TensorProduct.map (algebra (k := k) R s).val (algebra (k := k) R s).val).commutes a).symm
theorem delta_coordinates :
    (Algebra.TensorProduct.map (algebra (k := k) R s).val (algebra (k := k) R s).val).comp (delta R s) =
      (comultiplication (A := k) R).comp (algebra (k := k) R s).val := AlgHom.ext (deltaValue_spec R s)
def epsilon : algebra (k := k) R s →ₐ[k] k := (counit (A := k) R).comp (algebra (k := k) R s).val

/-- Covering the finite generators includes the entire earlier piece. -/
theorem le_of_generators (t : Finset R) (h : ∀ r ∈ generators (k := k) R s, r ∈ t) :
    algebra (k := k) R s ≤ algebra (k := k) R t := by
  apply Algebra.adjoin_le
  intro r hr
  exact mem_algebra_of_mem_seed R t r (h r hr)

/-- The constructed finite Hopf pieces form a directed family. -/
theorem directed (t : Finset R) :
    ∃ u : Finset R, algebra (k := k) R s ≤ algebra (k := k) R u ∧
      algebra (k := k) R t ≤ algebra (k := k) R u := by
  classical
  refine ⟨generators (k := k) R s ∪ generators (k := k) R t, ?_, ?_⟩
  · exact le_of_generators R s _ (fun _ hr => Finset.mem_union_left _ hr)
  · exact le_of_generators R t _ (fun _ hr => Finset.mem_union_right _ hr)

/-- Every coefficient belongs to one of the constructed pieces. -/
theorem covers (r : R) : ∃ s : Finset R, r ∈ algebra (k := k) R s := by
  classical
  exact ⟨{r}, mem_algebra_of_mem_seed R {r} r (Finset.mem_singleton_self r)⟩

end LocalDensityMass.AffineFiniteHopfPiece
