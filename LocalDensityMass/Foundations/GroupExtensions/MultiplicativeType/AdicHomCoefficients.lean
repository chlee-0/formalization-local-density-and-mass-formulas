import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.AdicTower
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.FiniteDiagonal
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.SplitTensor

/-! Conrad (B.3.1), split case. Take the coefficient limits first, then use the
two-index comultiplication identity to recover ordinary finite support. -/

noncomputable section

open scoped Classical

namespace LocalDensityMass.Foundations.ConradB35

variable {A R M : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommGroup M] (J : Ideal A)

abbrev StageHom (n : ℕ) := SplitHom A R M (Level J n)

def stepHom (n : ℕ) (f : SplitHom A R M (Level J (n + 1))) :
    SplitHom A R M (Level J n) :=
  changeSplit (transition J n) f

def reduceHom (n : ℕ) (f : R →ₐc[A] MonoidAlgebra A M) :
    SplitHom A R M (Level J n) :=
  baseChangeSplit f

@[simp]
theorem restrictSplit_reduceHom (n : ℕ) (f : R →ₐc[A] MonoidAlgebra A M) :
    restrictSplit (reduceHom J n f) =
      (MonoidAlgebra.mapAlgHom M (projection J n)).comp f.toAlgHom := by
  have h : Algebra.ofId A (Level J n) = projection J n := by
    apply AlgHom.ext
    intro a
    simp only [Algebra.ofId_apply, projection, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.algebraMap_eq]
  rw [reduceHom, restrictSplit_baseChangeSplit, h]

@[simp]
theorem stepHom_reduceHom (n : ℕ) (f : R →ₐc[A] MonoidAlgebra A M) :
    stepHom J n (reduceHom J (n + 1) f) = reduceHom J n f := by
  apply restrictSplit_injective
  simp only [stepHom, restrictSplit_changeSplit, restrictSplit_reduceHom]
  apply AlgHom.ext
  intro r
  ext i
  simp only [AlgHom.comp_apply, MonoidAlgebra.coeff_mapAlgHom]
  exact transition_projection J n _

abbrev SplitFamily (R M : Type*) [CommRing R] [HopfAlgebra A R] [CommGroup M] :=
  Compatible (X := fun n => StageHom (R := R) (M := M) J n) (fun n f => stepHom J n f)

private theorem coefficient_compatible (x : SplitFamily J R M) (r : R) (i : M) (n : ℕ) :
    transition J n ((restrictSplit (x.val (n + 1)) r).coeff i) =
      (restrictSplit (x.val n) r).coeff i := by
  have h := congrArg (fun f => (restrictSplit f r).coeff i) (x.property n)
  simpa only [stepHom, restrictSplit_changeSplit, AlgHom.comp_apply,
    MonoidAlgebra.coeff_mapAlgHom] using h

def completedCoefficient [IsAdicComplete J A] (x : SplitFamily J R M) (r : R) (i : M) : A :=
  scalarLimit J ⟨fun n => (restrictSplit (x.val n) r).coeff i, coefficient_compatible J x r i⟩

@[simp]
theorem projection_completedCoefficient [IsAdicComplete J A]
    (x : SplitFamily J R M) (r : R) (i : M) (n : ℕ) :
    projection J n (completedCoefficient J x r i) = (restrictSplit (x.val n) r).coeff i :=
  projection_scalarLimit J _ n

theorem completedCoefficient_diagonal [IsAdicComplete J A] (x : SplitFamily J R M)
    (r : R) {ι : Type*} (d : Coalgebra.Repr A r ι) (i j : M) :
    (∑ k ∈ d.index, completedCoefficient J x (d.left k) i *
      completedCoefficient J x (d.right k) j) =
      if i = j then completedCoefficient J x r i else 0 := by
  classical
  apply eq_of_projection_eq J
  intro n
  by_cases hij : i = j
  · simpa only [if_pos hij, map_sum, map_mul, projection_completedCoefficient] using
      restrictSplit_diagonal (x.val n) r d i j
  · simpa only [if_neg hij, map_sum, map_mul, projection_completedCoefficient, map_zero] using
      restrictSplit_diagonal (x.val n) r d i j

theorem completedCoefficient_finite [IsNoetherianRing A] [IsAdicComplete J A]
    (x : SplitFamily J R M) (r : R) : (Function.support (completedCoefficient J x r)).Finite := by
  classical
  let d := Coalgebra.Repr.arbitrary A r
  refine finite_support_diagonal
    (ι := ↥d.index)
    (fun i k => completedCoefficient J x (d.left k.val) i)
    (fun j k => completedCoefficient J x (d.right k.val) j)
    (completedCoefficient J x r) ?_ ?_
  · intro i j hij
    rw [Finset.sum_coe_sort d.index (fun k =>
      completedCoefficient J x (d.left k) i * completedCoefficient J x (d.right k) j)]
    simpa only [if_neg hij] using
      completedCoefficient_diagonal J x r d i j
  · intro i
    rw [Finset.sum_coe_sort d.index (fun k =>
      completedCoefficient J x (d.left k) i * completedCoefficient J x (d.right k) i)]
    simpa only [eq_self, if_true] using
      completedCoefficient_diagonal J x r d i i

end LocalDensityMass.Foundations.ConradB35
