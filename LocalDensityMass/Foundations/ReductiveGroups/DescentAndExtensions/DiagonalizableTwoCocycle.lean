import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # `H²(D(X), Ga_χ) = 0` in coordinates (background for Milne 17.61)

Let `D(X) = Spec R[X]`, acting on `Ga` through a character `χ : X`. Since
`O(D(X)ⁿ) = R[Xⁿ]`, Hochschild cochains of `D(X)` with values in `Ga_χ` are elements of
`R[X]`, `R[X × X]`, `R[X × X × X]`, and the coboundaries are pushforwards along the face maps
(all injective on exponents):

* `coboundaryOne χ g` is `(x, y) ↦ χ(x) g(y) - g(x y) + g(x)`;
* `coboundaryTwo χ F` is `(x, y, z) ↦ χ(x) F(y, z) - F(x y, z) + F(x, y z) - F(x, y)`.

The twisted term `χ(x) F(y, z)` is the product of the coordinate function `χ ⊗ 1 ⊗ 1` with
`F(y, z)` (`single_mul_mapDomain_faceZero`); `coboundaryTwo_coboundaryOne` checks `δ ∘ δ = 0`
for these conventions. Main result:

* `eq_coboundaryOne_of_coboundaryTwo_eq_zero`: every 2-cocycle `F` is the coboundary of
  `g = twoCocycleSection F` (the coefficients `F(·, 1)`, i.e. `(id ⊗ ∫) F` for the normalized
  integral `∫` = coefficient at `1`).

`R` is an arbitrary commutative ring and `X` an arbitrary commutative monoid; `χ` is arbitrary
(no infinite-order, torus or characteristic condition). This is the coordinate core of
`Ext¹(D, Ga_χ) = 0` (Milne 15.31), used in 15.34(d) and 16.26(a).
-/

open MonoidAlgebra

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

variable {R X : Type*} [CommRing R] [CommMonoid X]

/-- Coboundary of a 1-cochain `g ∈ R[X]`: `(x, y) ↦ χ(x) g(y) - g(x y) + g(x)`. -/
noncomputable def coboundaryOne (χ : X) (g : MonoidAlgebra R X) : MonoidAlgebra R (X × X) :=
  mapDomain (fun v => (χ, v)) g - mapDomain (fun u => (u, u)) g + mapDomain (fun u => (u, 1)) g

/-- Coboundary of a 2-cochain `F ∈ R[X × X]`:
`(x, y, z) ↦ χ(x) F(y, z) - F(x y, z) + F(x, y z) - F(x, y)`. -/
noncomputable def coboundaryTwo (χ : X) (F : MonoidAlgebra R (X × X)) :
    MonoidAlgebra R (X × X × X) :=
  mapDomain (fun p => (χ, p.1, p.2)) F - mapDomain (fun p => (p.1, p.1, p.2)) F +
    mapDomain (fun p => (p.1, p.2, p.2)) F - mapDomain (fun p => (p.1, p.2, 1)) F

theorem injective_mk_one : Function.Injective fun u : X => (u, (1 : X)) :=
  fun _ _ h => congrArg Prod.fst h

/-- The candidate primitive of a 2-cocycle: `g(v) = F(v, 1)`. -/
noncomputable def twoCocycleSection (F : MonoidAlgebra R (X × X)) : MonoidAlgebra R X :=
  comapDomain (fun u => (u, (1 : X))) injective_mk_one F

theorem twoCocycleSection_coeff (F : MonoidAlgebra R (X × X)) (v : X) :
    (twoCocycleSection F).coeff v = F.coeff (v, 1) := by
  rw [twoCocycleSection, MonoidAlgebra.coeff_comapDomain, Finsupp.comapDomain_apply]

/-- The twisted face is the product with the coordinate function `χ ⊗ 1 ⊗ 1`. -/
theorem single_mul_mapDomain_faceZero (χ : X) (F : MonoidAlgebra R (X × X)) :
    single (χ, (1 : X), (1 : X)) (1 : R) * mapDomain (fun p => ((1 : X), p.1, p.2)) F =
      mapDomain (fun p => (χ, p.1, p.2)) F := by
  induction F using MonoidAlgebra.induction_linear with
  | zero => simp [mapDomain_zero]
  | add a b ha hb => rw [mapDomain_add, mul_add, ha, hb, mapDomain_add]
  | single p r =>
    rw [mapDomain_single, mapDomain_single, single_mul_single, one_mul]
    congr 1
    ext <;> simp

/-- Consistency of the conventions: `δ ∘ δ = 0`. -/
theorem coboundaryTwo_coboundaryOne (χ : X) (g : MonoidAlgebra R X) :
    coboundaryTwo χ (coboundaryOne χ g) = 0 := by
  refine MonoidAlgebra.ext ?_
  simp only [coboundaryTwo, coboundaryOne, coeff_add, coeff_sub, coeff_mapDomain,
    Finsupp.mapDomain_add, Finsupp.mapDomain_sub, ← Finsupp.mapDomain_comp, Function.comp_def,
    coeff_zero]
  abel

/-- Coefficient of a pushforward along an injective map. -/
private theorem coeff_mapDomain_of_injective {M N : Type*} {f : M → N}
    (hf : Function.Injective f) (x : MonoidAlgebra R M) (m : M) :
    (mapDomain f x).coeff (f m) = x.coeff m := by
  rw [coeff_mapDomain, Finsupp.mapDomain_apply_of_injective hf]

private theorem coeff_mapDomain_of_notMem_range {M N : Type*} {f : M → N}
    (x : MonoidAlgebra R M) {n : N} (hn : n ∉ Set.range f) :
    (mapDomain f x).coeff n = 0 := by
  rw [coeff_mapDomain, Finsupp.mapDomain_of_notMem_range _ _ hn]

open Classical in
private theorem coeff_coboundaryOne (χ : X) (g : MonoidAlgebra R X) (u v : X) :
    (coboundaryOne χ g).coeff (u, v) =
      (if u = χ then g.coeff v else 0) - (if u = v then g.coeff u else 0) +
        (if v = 1 then g.coeff u else 0) := by
  classical
  simp only [coboundaryOne, coeff_add, coeff_sub, Finsupp.add_apply, Finsupp.sub_apply]
  congr 1
  congr 1
  · split_ifs with h
    · subst h
      exact coeff_mapDomain_of_injective (f := fun v => (u, v))
        (fun _ _ h => (Prod.ext_iff.mp h).2) g v
    · exact coeff_mapDomain_of_notMem_range g fun ⟨w, hw⟩ => h (Prod.ext_iff.mp hw).1.symm
  · split_ifs with h
    · subst h
      exact coeff_mapDomain_of_injective (f := fun u => (u, u))
        (fun _ _ h => (Prod.ext_iff.mp h).1) g u
    · exact coeff_mapDomain_of_notMem_range g fun ⟨w, hw⟩ =>
        h ((Prod.ext_iff.mp hw).1.symm.trans (Prod.ext_iff.mp hw).2)
  · split_ifs with h
    · subst h
      exact coeff_mapDomain_of_injective (f := fun u => (u, (1 : X)))
        (fun _ _ h => (Prod.ext_iff.mp h).1) g u
    · exact coeff_mapDomain_of_notMem_range g fun ⟨w, hw⟩ => h (Prod.ext_iff.mp hw).2.symm

open Classical in
private theorem coeff_coboundaryTwo_one (χ : X) (F : MonoidAlgebra R (X × X)) (u v : X) :
    (coboundaryTwo χ F).coeff (u, v, 1) =
      (if u = χ then F.coeff (v, 1) else 0) - (if u = v then F.coeff (u, 1) else 0) +
        (if v = 1 then F.coeff (u, v) else 0) - F.coeff (u, v) := by
  classical
  simp only [coboundaryTwo, coeff_add, coeff_sub, Finsupp.add_apply, Finsupp.sub_apply]
  congr 1
  · congr 1
    congr 1
    · split_ifs with h
      · subst h
        exact coeff_mapDomain_of_injective (f := fun p : X × X => (u, p.1, p.2))
          (fun a b h => Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
            (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2) F (v, 1)
      · exact coeff_mapDomain_of_notMem_range F fun ⟨w, hw⟩ =>
          h (Prod.ext_iff.mp hw).1.symm
    · split_ifs with h
      · subst h
        exact coeff_mapDomain_of_injective (f := fun p : X × X => (p.1, p.1, p.2))
          (fun a b h => Prod.ext (Prod.ext_iff.mp h).1
            (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2) F (u, 1)
      · exact coeff_mapDomain_of_notMem_range F fun ⟨w, hw⟩ =>
          h ((Prod.ext_iff.mp hw).1.symm.trans (Prod.ext_iff.mp (Prod.ext_iff.mp hw).2).1)
    · split_ifs with h
      · subst h
        exact coeff_mapDomain_of_injective (f := fun p : X × X => (p.1, p.2, p.2))
          (fun a b h => Prod.ext (Prod.ext_iff.mp h).1
            (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1) F (u, 1)
      · exact coeff_mapDomain_of_notMem_range F fun ⟨w, hw⟩ =>
          h ((Prod.ext_iff.mp (Prod.ext_iff.mp hw).2).1.symm.trans
            (Prod.ext_iff.mp (Prod.ext_iff.mp hw).2).2)
  · exact coeff_mapDomain_of_injective (f := fun p : X × X => (p.1, p.2, (1 : X)))
      (fun a b h => Prod.ext (Prod.ext_iff.mp h).1
        (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1) F (u, v)

/-- **`H²(D(X), Ga_χ) = 0`.** Every 2-cocycle is the coboundary of its section
`g(v) = F(v, 1)`. -/
theorem eq_coboundaryOne_of_coboundaryTwo_eq_zero (χ : X) (F : MonoidAlgebra R (X × X))
    (hF : coboundaryTwo χ F = 0) : F = coboundaryOne χ (twoCocycleSection F) := by
  classical
  have key : ∀ u v : X,
      (if u = χ then F.coeff (v, 1) else 0) - (if u = v then F.coeff (u, 1) else 0) +
        (if v = 1 then F.coeff (u, v) else 0) - F.coeff (u, v) = 0 := by
    intro u v
    rw [← coeff_coboundaryTwo_one, hF]
    rfl
  have h11 := key 1 1
  simp only [ite_true] at h11
  refine MonoidAlgebra.ext (Finsupp.ext fun ⟨u, v⟩ => ?_)
  rw [coeff_coboundaryOne, twoCocycleSection_coeff, twoCocycleSection_coeff]
  have huv := key u v
  by_cases hv : v = 1
  · subst hv
    simp only [ite_true] at huv ⊢
    by_cases hχ : χ = 1
    · subst hχ
      by_cases hu : u = 1
      · subst hu; simp
      · simp [hu]
    · have h0 : F.coeff (1, 1) = 0 := by
        simp only [Ne.symm hχ, ite_false] at h11
        linear_combination -h11
      by_cases hu : u = 1
      · subst hu; simp [Ne.symm hχ, h0]
      · by_cases huχ : u = χ
        · subst huχ; simp [hu, h0]
        · simp [hu, huχ]
  · simp only [hv, ite_false, add_zero] at huv ⊢
    linear_combination -huv


end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
