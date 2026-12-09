import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.CorrectionPolynomialDescent
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.StageDiagonalCorrection

/-! # The root correction `σ'' = σ' - (χ ∘ p - 1) u` (background for Milne 17.61)

The `Ga` group is the same
`AdditiveGroupScheme.groupObject k`; `character χ` is diagonal defect coboundary's same `DiagonalDefect.character`.

Setting (as correction polynomial descent). `D(X) = affine k[X]` with its GIVEN `GrpObj`; a group `E`, a group map
`p : E ⟶ D(X)`, a group `N`, `n : N ⟶ E` with the whole kernel square `hk`, `j : N ⟶ Ga`, and
`σ : E ⟶ Ga` with the right crossed law `hcr` (weight `χ ∘ p`) and the translation law `htr`.

* `scalarPullback h` (`h : Y ⟶ D(X)`, every scheme `Y`) is the `k`-algebra map
 `k[X] → Γ(Y)`, `globalPullback h ∘ globalUnit`; `val_gaPt_comp`: `val (h ≫ gaPt w) =
  scalarPullback h w`; `val_principal`: `val (h ≫ gaPt (v • (of (χ ^ m) - 1))) =
  v (χ(h)^m - 1)`.
* `rootCorrection p χ σ u = σ - (χ ∘ p - 1) u` for ANY `u : k`: `val_rootCorrection_comp`;
 `rootCorrection_crossed` (the same right crossed law, with `hΔ`); `rootCorrection_translate`
 (the same translation law along the whole kernel); `polyMap_rootCorrection` (`hadd`, `hcov`):
 `P(σ''(e)) = P(σ(e)) - (χ(p e)^m - 1) P(u)`.
* `natDegree_pos` (any commutative `k`): an additive nonzero `P` has positive degree.
* `exists_root_correction` (`Field k`, `IsAlgClosed k`, `exists_principal` data): there is
 `u : k` with `P(σ''(e)) = 0` on every scheme test and `polyMap σ'' P = pt E 0`. Branches: `P = 0`
 gives `u = 0`; otherwise `hadd` forces `P(0) = 0`, so `0 < natDegree P` and `u` is a root of
 `P - C v`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RootCorrection

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaRootCorrection {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

variable {X : Type u} [CommGroup X]

/-- The monoid structure underlying the commutative group X. -/
local instance (priority := 10000) monoidOfCommGroupRootCorrection : Monoid X :=
  CommMonoid.toMonoid

section Scalar

variable {k : Type u} [CommRing k]

/-- The scalar coordinate pullback `k[X] → Γ(Y)` of a point `h : Y ⟶ D(X)`. -/
def scalarPullback {Y : Over (NaiveOrthogonal.Base (A := k))}
    (h : Y ⟶ affine (A := k) (MonoidAlgebra k X)) :
    MonoidAlgebra k X →ₐ[k] NaiveOrthogonal.globalRing Y :=
  (NaiveOrthogonal.globalPullback h).comp (OverGaExtension.globalUnit (MonoidAlgebra k X))

/-- The value of a constant regular function `gaPt w` at a point of `D(X)` on every scheme. -/
theorem val_gaPt_comp {Y : Over (NaiveOrthogonal.Base (A := k))}
    (h : Y ⟶ affine (A := k) (MonoidAlgebra k X)) (w : MonoidAlgebra k X) :
    TwistedDefect.val (h ≫ OverGaExtension.gaPt w) = scalarPullback h w := by
  rw [TwistedDefect.val_comp, DiagonalDefect.val_affine, OverGaExtension.gaVal_gaPt]
  rfl

theorem val_character_comp {Y : Over (NaiveOrthogonal.Base (A := k))}
    (h : Y ⟶ affine (A := k) (MonoidAlgebra k X)) (χ : X) :
    TwistedDefect.val (h ≫ DiagonalDefect.character χ) =
      scalarPullback h (MonoidAlgebra.of k X χ) :=
  val_gaPt_comp h _

/-- **The principal value** `v (χ(h)^m - 1)` on every scheme test. -/
theorem val_principal {Y : Over (NaiveOrthogonal.Base (A := k))}
    (h : Y ⟶ affine (A := k) (MonoidAlgebra k X)) (χ : X) (m : ℕ) (v : k) :
    TwistedDefect.val (h ≫ OverGaExtension.gaPt (v • (MonoidAlgebra.of k X (χ ^ m) - 1))) =
      algebraMap k _ v * (TwistedDefect.val (h ≫ DiagonalDefect.character χ) ^ m - 1) := by
  rw [val_gaPt_comp, val_character_comp, map_smul, map_sub, map_one, MonoidAlgebra.of_apply,
    ← MonoidAlgebra.of_apply, show MonoidAlgebra.of k X (χ ^ m) = MonoidAlgebra.of k X χ ^ m from
      map_pow _ _ _, map_pow, Algebra.smul_def]

end Scalar

section Correction

variable {k : Type u} [CommRing k]
  [GrpObj (affine (A := k) (MonoidAlgebra k X))] (χ : X)
  {E N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
  (p : E ⟶ affine (A := k) (MonoidAlgebra k X)) (σ : E ⟶ AdditiveGroupScheme.object k)

/-- The root correction `σ - (χ ∘ p - 1) u`. -/
def rootCorrection (u : k) : E ⟶ AdditiveGroupScheme.object k :=
  TwistedDefect.pt E (TwistedDefect.val σ -
    (TwistedDefect.val (p ≫ DiagonalDefect.character χ) - 1) * algebraMap k _ u)

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] [GrpObj E] in
theorem val_rootCorrection_comp (u : k) {Y : Over (NaiveOrthogonal.Base (A := k))} (e : Y ⟶ E) :
    TwistedDefect.val (e ≫ rootCorrection χ p σ u) =
      TwistedDefect.val (e ≫ σ) -
        (TwistedDefect.val (e ≫ p ≫ DiagonalDefect.character χ) - 1) * algebraMap k _ u := by
  rw [rootCorrection, TwistedDefect.val_comp, TwistedDefect.val_pt, map_sub, map_mul, map_sub,
    map_one, AlgHom.commutes, ← TwistedDefect.val_comp, ← TwistedDefect.val_comp]

/-- **The same right crossed law** for the root correction, for every `u`. -/
theorem rootCorrection_crossed [IsMonHom p]
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X))
    (hcr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e₁ e₂ : Y ⟶ E),
      TwistedDefect.val ((e₁ * e₂) ≫ σ) =
        TwistedDefect.val (e₂ ≫ p ≫ DiagonalDefect.character χ) * TwistedDefect.val (e₁ ≫ σ) +
          TwistedDefect.val (e₂ ≫ σ))
    (u : k) {Y : Over (NaiveOrthogonal.Base (A := k))} (e₁ e₂ : Y ⟶ E) :
    TwistedDefect.val ((e₁ * e₂) ≫ rootCorrection χ p σ u) =
      TwistedDefect.val (e₂ ≫ p ≫ DiagonalDefect.character χ) *
          TwistedDefect.val (e₁ ≫ rootCorrection χ p σ u) +
        TwistedDefect.val (e₂ ≫ rootCorrection χ p σ u) := by
  have hm : TwistedDefect.val ((e₁ * e₂) ≫ p ≫ DiagonalDefect.character χ) =
      TwistedDefect.val (e₁ ≫ p ≫ DiagonalDefect.character χ) *
        TwistedDefect.val (e₂ ≫ p ≫ DiagonalDefect.character χ) := by
    rw [← Category.assoc, MonObj.mul_comp, StageDiagonal.character_mul hΔ χ Y, Category.assoc,
      Category.assoc]
  rw [val_rootCorrection_comp, val_rootCorrection_comp, val_rootCorrection_comp, hcr, hm]
  ring

/-- **The same translation law** along the whole kernel, for every `u`. -/
theorem rootCorrection_translate [IsMonHom p] [GrpObj N] (n : N ⟶ E) [IsMonHom n]
    (hk : IsPullback n (toUnit N) p η[affine (A := k) (MonoidAlgebra k X)])
    (j : N ⟶ AdditiveGroupScheme.object k)
    (htr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
      (e * (a ≫ n)) ≫ σ = (e ≫ σ) * (a ≫ j))
    (u : k) {Y : Over (NaiveOrthogonal.Base (A := k))} (e : Y ⟶ E) (a : Y ⟶ N) :
    (e * (a ≫ n)) ≫ rootCorrection χ p σ u = (e ≫ rootCorrection χ p σ u) * (a ≫ j) := by
  have hp : (e * (a ≫ n)) ≫ p = e ≫ p := by
    rw [MonObj.mul_comp, KernelDifference.kernel_comp p n hk a, mul_one]
  apply TwistedDefect.val_injective
  rw [TwistedDefect.val_mul, val_rootCorrection_comp, val_rootCorrection_comp, htr,
    TwistedDefect.val_mul, ← Category.assoc, hp, Category.assoc]
  ring

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] [GrpObj E] in
/-- **`P(σ'') = P(σ) - (χ^m - 1) P(u)`** on every scheme test (`hadd`, `hcov`). -/
theorem polyMap_rootCorrection (P : Polynomial k)
    (hadd : ∀ (S : Type u) [CommRing S] [Algebra k S] (x y : S),
      Polynomial.aeval (x + y) P = Polynomial.aeval x P + Polynomial.aeval y P)
    (m : ℕ)
    (hcov : ∀ (Y : Over (NaiveOrthogonal.Base (A := k)))
      (h : Y ⟶ affine (A := k) (MonoidAlgebra k X)) (x : NaiveOrthogonal.globalRing Y),
      Polynomial.aeval (TwistedDefect.val (h ≫ DiagonalDefect.character χ) * x) P =
        TwistedDefect.val (h ≫ DiagonalDefect.character χ) ^ m * Polynomial.aeval x P)
    (u : k) {Y : Over (NaiveOrthogonal.Base (A := k))} (e : Y ⟶ E) :
    TwistedDefect.val (e ≫ PolynomialDescent.polyMap (rootCorrection χ p σ u) P) =
      TwistedDefect.val (e ≫ PolynomialDescent.polyMap σ P) -
        (TwistedDefect.val (e ≫ p ≫ DiagonalDefect.character χ) ^ m - 1) *
          algebraMap k _ (Polynomial.aeval u P) := by
  have hsub : ∀ x y : NaiveOrthogonal.globalRing Y,
      Polynomial.aeval (x - y) P = Polynomial.aeval x P - Polynomial.aeval y P := by
    intro x y
    have h := hadd _ (x - y) y
    rw [sub_add_cancel] at h
    rw [h]
    ring
  have hc := hcov Y (e ≫ p) (algebraMap k _ u)
  rw [Category.assoc] at hc
  rw [PolynomialDescent.val_polyMap_comp, PolynomialDescent.val_polyMap_comp,
    val_rootCorrection_comp, hsub, sub_one_mul, hsub, hc, Polynomial.aeval_algebraMap_apply]
  ring

end Correction

section Degree

variable {k : Type u} [CommRing k]

/-- An additive nonzero polynomial has positive degree. -/
theorem natDegree_pos (P : Polynomial k)
    (hadd : ∀ (S : Type u) [CommRing S] [Algebra k S] (x y : S),
      Polynomial.aeval (x + y) P = Polynomial.aeval x P + Polynomial.aeval y P)
    (hP : P ≠ 0) : 0 < P.natDegree := by
  rcases Nat.eq_zero_or_pos P.natDegree with h | h
  · exfalso
    have h0 := hadd k 0 0
    rw [add_zero] at h0
    have hz : Polynomial.aeval (0 : k) P = 0 := by linear_combination -h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hP hz
    rw [Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hz
    exact hP (by rw [hz, map_zero])
  · exact h

end Degree

section Root

variable {k : Type u} [Field k] [IsAlgClosed k]
  [GrpObj (affine (A := k) (MonoidAlgebra k X))] (χ : X)
  {E N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
  (p : E ⟶ affine (A := k) (MonoidAlgebra k X)) [IsMonHom p]
  (n : N ⟶ E)
  (hk : IsPullback n (toUnit N) p η[affine (A := k) (MonoidAlgebra k X)])
  (j : N ⟶ AdditiveGroupScheme.object k) (σ : E ⟶ AdditiveGroupScheme.object k)
  (hcr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e₁ e₂ : Y ⟶ E),
    TwistedDefect.val ((e₁ * e₂) ≫ σ) =
      TwistedDefect.val (e₂ ≫ p ≫ DiagonalDefect.character χ) * TwistedDefect.val (e₁ ≫ σ) +
        TwistedDefect.val (e₂ ≫ σ))
  (htr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
    (e * (a ≫ n)) ≫ σ = (e ≫ σ) * (a ≫ j))
  (P : Polynomial k)
  (hadd : ∀ (S : Type u) [CommRing S] [Algebra k S] (x y : S),
    Polynomial.aeval (x + y) P = Polynomial.aeval x P + Polynomial.aeval y P)
  (hjP : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (a : Y ⟶ N),
    Polynomial.aeval (TwistedDefect.val (a ≫ j)) P = 0)
  (m : ℕ)
  (hcov : ∀ (Y : Over (NaiveOrthogonal.Base (A := k)))
    (h : Y ⟶ affine (A := k) (MonoidAlgebra k X)) (x : NaiveOrthogonal.globalRing Y),
    Polynomial.aeval (TwistedDefect.val (h ≫ DiagonalDefect.character χ) * x) P =
      TwistedDefect.val (h ≫ DiagonalDefect.character χ) ^ m * Polynomial.aeval x P)

include hk hcr htr hadd hjP hcov in
/-- **A root correction kills `P`** on every scheme test: there is `u : k` with
`P(σ''(e)) = 0`, and `P ∘ σ'' = pt E 0`. -/
theorem exists_root_correction
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X))
    [IsAffine E.left] (hf : Flat p.left) (hs : Surjective p.left) :
    ∃ u : k,
      (∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E),
        TwistedDefect.val (e ≫ PolynomialDescent.polyMap (rootCorrection χ p σ u) P) = 0) ∧
      PolynomialDescent.polyMap (rootCorrection χ p σ u) P = TwistedDefect.pt E 0 := by
  obtain ⟨g, hg, v, hv⟩ := PolynomialDescent.exists_principal χ p n hk j σ hcr htr P hadd hjP m
    hcov hΔ hf hs
  have key : ∃ u : k, ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E),
      TwistedDefect.val (e ≫ PolynomialDescent.polyMap (rootCorrection χ p σ u) P) = 0 := by
    by_cases hP : P = 0
    · refine ⟨0, fun Y e => ?_⟩
      rw [PolynomialDescent.val_polyMap_comp, hP, map_zero]
    · have hpos := Polynomial.natDegree_pos_iff_degree_pos.mp (natDegree_pos P hadd hP)
      have hd : (P - Polynomial.C v).degree ≠ 0 := by
        rw [Polynomial.degree_sub_C hpos]
        exact hpos.ne'
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (P - Polynomial.C v) hd
      have huv : Polynomial.aeval u P = v := by
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hu
        rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, hu]
      refine ⟨u, fun Y e => ?_⟩
      have h1 : TwistedDefect.val (e ≫ PolynomialDescent.polyMap σ P) =
          algebraMap k _ v * (TwistedDefect.val (e ≫ p ≫ DiagonalDefect.character χ) ^ m - 1) := by
        rw [← hg, ← Category.assoc, hv, val_principal, Category.assoc]
      rw [polyMap_rootCorrection χ p σ P hadd m hcov, h1, huv]
      ring
  obtain ⟨u, hu⟩ := key
  refine ⟨u, hu, ?_⟩
  apply TwistedDefect.val_injective
  rw [TwistedDefect.val_pt]
  simpa using hu E (𝟙 E)

end Root

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RootCorrection
