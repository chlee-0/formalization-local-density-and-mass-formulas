import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DiagonalizableTwoCocycle
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.Convolution

/-! # Points form of `H²(D(X), Ga_χ) = 0` (background for Milne 17.61)

Points of `D(X) = Spec R[X]` with values in a commutative `R`-algebra `A` are algebra maps
`R[X] →ₐ[R] A`, multiplied by convolution. A pair (triple) of points evaluates the coordinate
ring `R[X × X]` (`R[X × X × X]`) of `D(X)²` (`D(X)³`) through `MonoidAlgebra.lift`:

* `pairEval g g' F = Σ F(u, v) g(u) g'(v)`, `tripleEval` likewise.
* The faces of `coboundaryOne`/`coboundaryTwo` (two-cocycle calculation) evaluate to the familiar point formulas
 (`tripleEval_coboundaryTwo`, `pairEval_coboundaryOne`).
* The canonical inclusions form the universal pair/triple: `pairEval_universal`,
 `tripleEval_universal`.
* `pairEval_eq_coboundary_of_points`: a 2-cochain satisfying the twisted cocycle law on all
 points (values in the universe of `R[X × X × X]`) is, on every point pair in every universe,
 the coboundary of the same `g = twoCocycleSection F` (coefficients `F(·, 1)`).

`R` is an arbitrary commutative ring, `X` an arbitrary commutative monoid, `χ` arbitrary.
-/

open MonoidAlgebra

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u v w

variable {R : Type u} {X : Type v} [CommRing R] [CommMonoid X]

section Eval

variable {A : Type w} [CommRing A] [Algebra R A]

/-- Evaluation of `R[X × X]` at a pair of points of `D(X)`. -/
noncomputable def pairEval (g g' : MonoidAlgebra R X →ₐ[R] A) :
    MonoidAlgebra R (X × X) →ₐ[R] A :=
  lift R A (X × X) ((g.toMonoidHom.comp (of R X)).coprod (g'.toMonoidHom.comp (of R X)))

/-- Evaluation of `R[X × X × X]` at a triple of points of `D(X)`. -/
noncomputable def tripleEval (g₁ g₂ g₃ : MonoidAlgebra R X →ₐ[R] A) :
    MonoidAlgebra R (X × X × X) →ₐ[R] A :=
  lift R A (X × X × X) ((g₁.toMonoidHom.comp (of R X)).coprod
    ((g₂.toMonoidHom.comp (of R X)).coprod (g₃.toMonoidHom.comp (of R X))))

theorem pairEval_single (g g' : MonoidAlgebra R X →ₐ[R] A) (p : X × X) (r : R) :
    pairEval g g' (single p r) = r • (g (of R X p.1) * g' (of R X p.2)) := by
  rw [pairEval, lift_single]
  rfl

theorem tripleEval_single (g₁ g₂ g₃ : MonoidAlgebra R X →ₐ[R] A) (p : X × X × X) (r : R) :
    tripleEval g₁ g₂ g₃ (single p r) =
      r • (g₁ (of R X p.1) * (g₂ (of R X p.2.1) * g₃ (of R X p.2.2))) := by
  rw [tripleEval, lift_single]
  rfl

/-- Convolution of points on a group-like element. -/
theorem convMul_of (g g' : WithConv (MonoidAlgebra R X →ₐ[R] A)) (x : X) :
    (g * g').ofConv (of R X x) = g.ofConv (of R X x) * g'.ofConv (of R X x) := by
  rw [of_apply]
  exact convMul_algHom_single_one g g' x

theorem tripleEval_mapDomain_faceZero (χ : X) (g₁ g₂ g₃ : MonoidAlgebra R X →ₐ[R] A)
    (F : MonoidAlgebra R (X × X)) :
    tripleEval g₁ g₂ g₃ (mapDomain (fun p => (χ, p.1, p.2)) F) =
      g₁ (of R X χ) * pairEval g₂ g₃ F := by
  induction F using MonoidAlgebra.induction_linear with
  | zero => simp [mapDomain_zero]
  | add a b ha hb => rw [mapDomain_add, map_add, ha, hb, map_add, mul_add]
  | single p r =>
    rw [mapDomain_single, tripleEval_single, pairEval_single, mul_smul_comm]

theorem tripleEval_mapDomain_faceOne (g₁ g₂ g₃ : WithConv (MonoidAlgebra R X →ₐ[R] A))
    (F : MonoidAlgebra R (X × X)) :
    tripleEval g₁.ofConv g₂.ofConv g₃.ofConv (mapDomain (fun p => (p.1, p.1, p.2)) F) =
      pairEval (g₁ * g₂).ofConv g₃.ofConv F := by
  induction F using MonoidAlgebra.induction_linear with
  | zero => simp [mapDomain_zero]
  | add a b ha hb => rw [mapDomain_add, map_add, ha, hb, map_add]
  | single p r =>
    rw [mapDomain_single, tripleEval_single, pairEval_single, convMul_of, mul_assoc]

theorem tripleEval_mapDomain_faceTwo (g₁ g₂ g₃ : WithConv (MonoidAlgebra R X →ₐ[R] A))
    (F : MonoidAlgebra R (X × X)) :
    tripleEval g₁.ofConv g₂.ofConv g₃.ofConv (mapDomain (fun p => (p.1, p.2, p.2)) F) =
      pairEval g₁.ofConv (g₂ * g₃).ofConv F := by
  induction F using MonoidAlgebra.induction_linear with
  | zero => simp [mapDomain_zero]
  | add a b ha hb => rw [mapDomain_add, map_add, ha, hb, map_add]
  | single p r =>
    rw [mapDomain_single, tripleEval_single, pairEval_single, convMul_of]

theorem tripleEval_mapDomain_faceThree (g₁ g₂ g₃ : MonoidAlgebra R X →ₐ[R] A)
    (F : MonoidAlgebra R (X × X)) :
    tripleEval g₁ g₂ g₃ (mapDomain (fun p => (p.1, p.2, (1 : X))) F) = pairEval g₁ g₂ F := by
  induction F using MonoidAlgebra.induction_linear with
  | zero => simp [mapDomain_zero]
  | add a b ha hb => rw [mapDomain_add, map_add, ha, hb, map_add]
  | single p r =>
    rw [mapDomain_single, tripleEval_single, pairEval_single, map_one, map_one, mul_one]

/-- The coboundary of a 2-cochain on points. -/
theorem tripleEval_coboundaryTwo (χ : X) (g₁ g₂ g₃ : WithConv (MonoidAlgebra R X →ₐ[R] A))
    (F : MonoidAlgebra R (X × X)) :
    tripleEval g₁.ofConv g₂.ofConv g₃.ofConv (coboundaryTwo χ F) =
      g₁.ofConv (of R X χ) * pairEval g₂.ofConv g₃.ofConv F -
        pairEval (g₁ * g₂).ofConv g₃.ofConv F + pairEval g₁.ofConv (g₂ * g₃).ofConv F -
          pairEval g₁.ofConv g₂.ofConv F := by
  rw [coboundaryTwo, map_sub, map_add, map_sub, tripleEval_mapDomain_faceZero,
    tripleEval_mapDomain_faceOne, tripleEval_mapDomain_faceTwo, tripleEval_mapDomain_faceThree]

/-- The coboundary of a 1-cochain on points. -/
theorem pairEval_coboundaryOne (χ : X) (g₁ g₂ : WithConv (MonoidAlgebra R X →ₐ[R] A))
    (g : MonoidAlgebra R X) :
    pairEval g₁.ofConv g₂.ofConv (coboundaryOne χ g) =
      g₁.ofConv (of R X χ) * g₂.ofConv g - (g₁ * g₂).ofConv g + g₁.ofConv g := by
  have h0 : ∀ g : MonoidAlgebra R X, pairEval g₁.ofConv g₂.ofConv (mapDomain (fun v => (χ, v)) g) =
      g₁.ofConv (of R X χ) * g₂.ofConv g := by
    intro g
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp [mapDomain_zero]
    | add a b ha hb => rw [mapDomain_add, map_add, ha, hb, map_add, mul_add]
    | single x r =>
      rw [mapDomain_single, pairEval_single, ← mul_smul_comm, ← map_smul]
      simp [of_apply, smul_single]
  have h1 : ∀ g : MonoidAlgebra R X, pairEval g₁.ofConv g₂.ofConv (mapDomain (fun u => (u, u)) g) =
      (g₁ * g₂).ofConv g := by
    intro g
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp [mapDomain_zero]
    | add a b ha hb => rw [mapDomain_add, map_add, ha, hb, map_add]
    | single x r =>
      rw [mapDomain_single, pairEval_single, ← convMul_of, ← map_smul]
      simp [of_apply, smul_single]
  have h2 : ∀ g : MonoidAlgebra R X, pairEval g₁.ofConv g₂.ofConv
      (mapDomain (fun u => (u, (1 : X))) g) = g₁.ofConv g := by
    intro g
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp [mapDomain_zero]
    | add a b ha hb => rw [mapDomain_add, map_add, ha, hb, map_add]
    | single x r =>
      rw [mapDomain_single, pairEval_single, map_one, map_one, mul_one, ← map_smul]
      simp [of_apply, smul_single]
  rw [coboundaryOne, map_add, map_sub, h0, h1, h2]

end Eval

section Universal

/-- The universal pair: the two inclusions `R[X] → R[X × X]`. -/
noncomputable def univPairFst : MonoidAlgebra R X →ₐ[R] MonoidAlgebra R (X × X) :=
  mapDomainAlgHom R R (MonoidHom.inl X X)

noncomputable def univPairSnd : MonoidAlgebra R X →ₐ[R] MonoidAlgebra R (X × X) :=
  mapDomainAlgHom R R (MonoidHom.inr X X)

/-- The universal triple: the three inclusions `R[X] → R[X × X × X]`. -/
noncomputable def univTripleFst : MonoidAlgebra R X →ₐ[R] MonoidAlgebra R (X × X × X) :=
  mapDomainAlgHom R R (MonoidHom.inl X (X × X))

noncomputable def univTripleSnd : MonoidAlgebra R X →ₐ[R] MonoidAlgebra R (X × X × X) :=
  mapDomainAlgHom R R ((MonoidHom.inr X (X × X)).comp (MonoidHom.inl X X))

noncomputable def univTripleThd : MonoidAlgebra R X →ₐ[R] MonoidAlgebra R (X × X × X) :=
  mapDomainAlgHom R R ((MonoidHom.inr X (X × X)).comp (MonoidHom.inr X X))

/-- A 2-cochain is recovered from its value at the universal pair. -/
theorem pairEval_universal (F : MonoidAlgebra R (X × X)) :
    pairEval univPairFst univPairSnd F = F := by
  induction F using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single p r =>
    rw [pairEval_single, univPairFst, univPairSnd, mapDomainAlgHom_apply, mapDomainAlgHom_apply,
      of_apply, of_apply, mapDomain_single, mapDomain_single, single_mul_single, smul_single,
      smul_eq_mul, mul_one]
    congr 1 <;> first | (ext <;> simp) | simp

/-- A 3-cochain is recovered from its value at the universal triple. -/
theorem tripleEval_universal (Z : MonoidAlgebra R (X × X × X)) :
    tripleEval univTripleFst univTripleSnd univTripleThd Z = Z := by
  induction Z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single p r =>
    rw [tripleEval_single, univTripleFst, univTripleSnd, univTripleThd, mapDomainAlgHom_apply,
      mapDomainAlgHom_apply, mapDomainAlgHom_apply, of_apply, of_apply, of_apply, mapDomain_single,
      mapDomain_single, mapDomain_single, single_mul_single, single_mul_single, smul_single,
      smul_eq_mul, mul_one, mul_one, mul_one]
    congr 1
    ext <;> simp

/-- **Points form of `H²(D(X), Ga_χ) = 0`.** If `F` satisfies the twisted cocycle law on all
points with values in all commutative `R`-algebras of the universe of `R[X × X × X]`, then on
every pair of points with values in every commutative `R`-algebra (any universe) it is the
coboundary of the same `g = twoCocycleSection F`. -/
theorem pairEval_eq_coboundary_of_points (χ : X) (F : MonoidAlgebra R (X × X))
    (hF : ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
        (g₁ g₂ g₃ : WithConv (MonoidAlgebra R X →ₐ[R] A)),
        g₁.ofConv (of R X χ) * pairEval g₂.ofConv g₃.ofConv F -
          pairEval (g₁ * g₂).ofConv g₃.ofConv F + pairEval g₁.ofConv (g₂ * g₃).ofConv F -
            pairEval g₁.ofConv g₂.ofConv F = 0)
    (A : Type w) [CommRing A] [Algebra R A] (g₁ g₂ : WithConv (MonoidAlgebra R X →ₐ[R] A)) :
    pairEval g₁.ofConv g₂.ofConv F =
      g₁.ofConv (of R X χ) * g₂.ofConv (twoCocycleSection F) -
        (g₁ * g₂).ofConv (twoCocycleSection F) + g₁.ofConv (twoCocycleSection F) := by
  have hcoc : coboundaryTwo χ F = 0 := by
    have h := hF (MonoidAlgebra R (X × X × X)) (WithConv.toConv univTripleFst)
      (WithConv.toConv univTripleSnd) (WithConv.toConv univTripleThd)
    rw [← tripleEval_coboundaryTwo, tripleEval_universal] at h
    exact h
  conv_lhs => rw [eq_coboundaryOne_of_coboundaryTwo_eq_zero χ F hcoc]
  exact pairEval_coboundaryOne χ g₁ g₂ (twoCocycleSection F)

end Universal

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
