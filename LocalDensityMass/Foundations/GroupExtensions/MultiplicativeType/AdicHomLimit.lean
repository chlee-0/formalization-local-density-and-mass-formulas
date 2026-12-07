import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.AdicHomCoefficients

/-! Conrad (B.3.1), pp. 288–289. The compatible family of maps of coordinate
Hopf algebras algebraizes. Both structure maps are detected on their successive reductions, using the one- and two-index coefficient tests. -/

noncomputable section

open Coalgebra Bialgebra
open scoped TensorProduct Classical

namespace LocalDensityMass.Foundations.ConradB35

variable {A R M : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommGroup M] (J : Ideal A) [IsAdicComplete J A]

theorem splitValue_ext_of_reductions {x y : MonoidAlgebra A M}
    (h : ∀ n, MonoidAlgebra.mapAlgHom M (projection J n) x =
      MonoidAlgebra.mapAlgHom M (projection J n) y) :
    x = y := by
  ext i
  apply eq_of_projection_eq J
  intro n
  simpa only [MonoidAlgebra.coeff_mapAlgHom] using congrArg (fun z => z.coeff i) (h n)

theorem splitHom_ext_of_reductions {f g : R →ₐc[A] MonoidAlgebra A M}
    (h : ∀ n, reduceHom J n f = reduceHom J n g) : f = g := by
  apply BialgHom.ext
  intro r
  apply splitValue_ext_of_reductions J
  intro n
  have hn := congrArg (fun s => restrictSplit s r) (h n)
  simpa only [restrictSplit_reduceHom, AlgHom.comp_apply, BialgHom.coe_toAlgHom] using hn

variable [IsNoetherianRing A]

private def completedValue (x : SplitFamily J R M) (r : R) : MonoidAlgebra A M :=
  MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ (completedCoefficient_finite J x r))

private theorem reduce_completedValue (x : SplitFamily J R M) (r : R) (n : ℕ) :
    MonoidAlgebra.mapAlgHom M (projection J n) (completedValue J x r) =
      restrictSplit (x.val n) r := by
  ext i
  rw [MonoidAlgebra.coeff_mapAlgHom]
  exact projection_completedCoefficient J x r i n

private def completedAlgHom (x : SplitFamily J R M) : R →ₐ[A] MonoidAlgebra A M where
  toFun := completedValue J x
  map_zero' := splitValue_ext_of_reductions J fun n => by
    rw [reduce_completedValue, map_zero, map_zero]
  map_one' := splitValue_ext_of_reductions J fun n => by
    rw [reduce_completedValue, map_one, map_one]
  map_add' a b := splitValue_ext_of_reductions J fun n => by
    rw [map_add, reduce_completedValue, reduce_completedValue, reduce_completedValue, map_add]
  map_mul' a b := splitValue_ext_of_reductions J fun n => by
    rw [map_mul, reduce_completedValue, reduce_completedValue, reduce_completedValue, map_mul]
  commutes' a := splitValue_ext_of_reductions J fun n => by
    rw [reduce_completedValue, AlgHom.commutes, AlgHom.commutes]

private theorem completedAlgHom_counit (x : SplitFamily J R M) :
    (counitAlgHom A (MonoidAlgebra A M)).comp (completedAlgHom J x) = counitAlgHom A R := by
  apply AlgHom.ext
  intro r
  apply eq_of_projection_eq J
  intro n
  change projection J n (counit (R := A) (completedValue J x r)) =
    projection J n (counit (R := A) r)
  have h := RingHom.congr_fun (MonoidAlgebra.counitAlgHom_comp_mapRingHom
    (M := M) (projection J n).toRingHom) (completedValue J x r)
  change counit (R := Level J n)
    (MonoidAlgebra.mapAlgHom M (projection J n) (completedValue J x r)) =
      projection J n (counit (R := A) (completedValue J x r)) at h
  rw [← h, reduce_completedValue, restrictSplit_counit] <;> rfl

private theorem completedAlgHom_comul (x : SplitFamily J R M) :
    (Algebra.TensorProduct.map (completedAlgHom J x) (completedAlgHom J x)).comp
      (comulAlgHom A R) =
    (comulAlgHom A (MonoidAlgebra A M)).comp (completedAlgHom J x) := by
  apply AlgHom.ext
  intro r
  let d := Coalgebra.Repr.arbitrary A r
  change Algebra.TensorProduct.map (completedAlgHom J x) (completedAlgHom J x)
    (comul (R := A) r) = comul (R := A) (completedValue J x r)
  rw [← d.eq, map_sum]
  apply tensorCoefficient_ext
  intro i j
  simp only [map_sum, Algebra.TensorProduct.map_tmul, tensorCoefficient_tmul,
    tensorCoefficient_comul]
  exact completedCoefficient_diagonal J x r d i j

private def completedHom (x : SplitFamily J R M) : R →ₐc[A] MonoidAlgebra A M :=
  BialgHom.ofAlgHom (completedAlgHom J x) (completedAlgHom_counit J x)
    (completedAlgHom_comul J x)

private theorem reduce_completedHom (x : SplitFamily J R M) (n : ℕ) :
    reduceHom J n (completedHom J x) = x.val n := by
  apply restrictSplit_injective
  rw [restrictSplit_reduceHom]
  exact AlgHom.ext fun r => reduce_completedValue J x r n

/-- Conrad (B.3.1) for (D_A(M)). This proof works without finite-generation
hypotheses on (M) or (R), since the finite-support argument is elementwise. -/
def adicSplitHomLimit : (R →ₐc[A] MonoidAlgebra A M) ≃ SplitFamily J R M where
  toFun f := ⟨fun n => reduceHom J n f, fun n => stepHom_reduceHom J n f⟩
  invFun := completedHom J
  left_inv _ := splitHom_ext_of_reductions J fun n => reduce_completedHom J _ n
  right_inv _ := Subtype.ext (funext (reduce_completedHom J _))

end LocalDensityMass.Foundations.ConradB35
