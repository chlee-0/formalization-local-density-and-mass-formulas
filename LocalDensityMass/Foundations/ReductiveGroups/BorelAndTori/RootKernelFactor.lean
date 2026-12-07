import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.RootCorrection
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ClosedGaQuotientPolynomial

/-! # The root correction factors through the whole kernel (background for Milne 17.61)

Setting (as correction polynomial descent/root correction). `D(X) = affine k[X]` with its GIVEN `GrpObj` and `hΔ`, a group `E`, a group
map `p : E ⟶ D(X)`, a group `N`, a group map `n : N ⟶ E` with the whole kernel square `hk`, a group
map `j : N ⟶ Ga`, and `σ : E ⟶ Ga` with the right crossed law `hcr` (weight `χ ∘ p`) and the
translation law `htr`.

* Generic laws (`CommRing k`; `j` a monomorphism and a group map): for `x : E ⟶ Ga` with the right
 crossed law, `one_comp_eq_one` (`x(1) = 0`); for `r : E ⟶ N` with `r ≫ j = x` and the translation
 law of `x`: `factor_translate` (`r(e · n(a)) = r(e) · a`), `factor_one` (`r(1) = 1`) and
 `factor_kernel` (`r(n(a)) = a`), on every scheme test.
* `kernel_root` (finite branch, `N = affine R`, `Module.Finite k R`, `j` closed group map):
 `P(j(a)) = 0` for `P = polynomial R j` on every scheme test (`quotient_kernel_lifts`,
 `quotient_point_value`); `polynomial_additive` supplies `hadd`.
* `exists_root_factor` (finite branch, `Field k`, `IsAlgClosed k`, explicit `hcov` for the same
 `polynomial R j`): there are `u : k` and a UNIQUE `r : E ⟶ affine R` with
 `r ≫ j = rootCorrection χ p σ u` (root correction's same correction, via `root_lifts`), and `r` has the
 translation, unit and kernel laws.
* `isIso_factor` (`IsIso j`, no finiteness): the UNIQUE `r = σ ≫ inv j` with `r ≫ j = σ` and the
 same three laws (no correction). -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RootKernelFactor

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaRootKernelFactor {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

variable {X : Type u} [CommGroup X]

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupRootKernelFactor : Monoid X :=
  CommMonoid.toMonoid

section Laws

variable {k : Type u} [CommRing k]
  [GrpObj (affine (A := k) (MonoidAlgebra k X))] (χ : X)
  {E N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj N]
  (p : E ⟶ affine (A := k) (MonoidAlgebra k X)) [IsMonHom p]
  (n : N ⟶ E) (j : N ⟶ AdditiveGroupScheme.object k) [IsMonHom j] [Mono j]
  (x : E ⟶ AdditiveGroupScheme.object k)

omit [GrpObj N] [IsMonHom j] [Mono j] in
/-- A map with the right crossed law vanishes at the unit (`χ(1) = 1`). -/
theorem one_comp_eq_one
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X))
    (hcx : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e₁ e₂ : Y ⟶ E),
      TwistedDefect.val ((e₁ * e₂) ≫ x) =
        TwistedDefect.val (e₂ ≫ p ≫ DiagonalDefect.character χ) * TwistedDefect.val (e₁ ≫ x) +
          TwistedDefect.val (e₂ ≫ x))
    (Y : Over (NaiveOrthogonal.Base (A := k))) :
    (1 : Y ⟶ E) ≫ x = 1 := by
  have h := hcx Y 1 1
  rw [mul_one, ← Category.assoc, MonObj.one_comp (f := p), StageDiagonal.character_one hΔ χ Y,
    one_mul] at h
  apply TwistedDefect.val_injective
  have h0 : TwistedDefect.val (1 : Y ⟶ AdditiveGroupScheme.object k) = 0 := by
    simp [TwistedDefect.val]
  rw [h0]
  linear_combination -h

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] [IsMonHom p] in
/-- **Translation law of a factor**: `r(e · n(a)) = r(e) · a` on every scheme test. -/
theorem factor_translate
    (htx : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
      (e * (a ≫ n)) ≫ x = (e ≫ x) * (a ≫ j))
    (r : E ⟶ N) (hr : r ≫ j = x) {Y : Over (NaiveOrthogonal.Base (A := k))} (e : Y ⟶ E)
    (a : Y ⟶ N) : (e * (a ≫ n)) ≫ r = (e ≫ r) * a := by
  apply (cancel_mono j).mp
  rw [Category.assoc, hr, MonObj.mul_comp (g := j), Category.assoc, hr]
  exact htx Y e a

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] [IsMonHom p] in
/-- A factor of a map vanishing at the unit sends the unit to the unit. -/
theorem factor_one (r : E ⟶ N) (hr : r ≫ j = x) {Y : Over (NaiveOrthogonal.Base (A := k))}
    (h1 : (1 : Y ⟶ E) ≫ x = 1) : (1 : Y ⟶ E) ≫ r = 1 := by
  apply (cancel_mono j).mp
  rw [Category.assoc, hr, h1, MonObj.one_comp (f := j)]

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] [IsMonHom p] in
/-- **Kernel law of a factor**: `r(n(a)) = a` on every scheme test. -/
theorem factor_kernel
    (htx : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
      (e * (a ≫ n)) ≫ x = (e ≫ x) * (a ≫ j))
    (r : E ⟶ N) (hr : r ≫ j = x) {Y : Over (NaiveOrthogonal.Base (A := k))}
    (h1 : (1 : Y ⟶ E) ≫ x = 1) (a : Y ⟶ N) : (a ≫ n) ≫ r = a := by
  have h := factor_translate n j x htx r hr (1 : Y ⟶ E) a
  rw [one_mul, factor_one j x r hr h1, one_mul] at h
  exact h

end Laws

section Finite

variable {k : Type u} [Field k]
  (R : Type u) [CommRing R] [Algebra k R] [Module.Finite k R] [GrpObj (affine (A := k) R)]
  (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]

/-- **The kernel points are roots of the same defining polynomial** on every scheme test. -/
theorem kernel_root (Y : Over (NaiveOrthogonal.Base (A := k))) (a : Y ⟶ affine (A := k) R) :
    Polynomial.aeval (TwistedDefect.val (a ≫ j)) (AffineFiniteAdditiveSubgroup.polynomial R j) =
      0 := by
  have : Mono j := Over.mono_of_mono_left _
  have h1 : (a ≫ j) ≫ ClosedGaQuotientPolynomial.map (AffineFiniteAdditiveSubgroup.polynomial R j) =
      1 :=
    (AffineFiniteAdditiveSubgroup.quotient_kernel_lifts R j Y (a ≫ j)).mpr
      ⟨a, rfl, fun z hz => (cancel_mono j).mp hz⟩
  change Polynomial.aeval (AdditiveGroupScheme.schemePointsMulEquiv k Y (a ≫ j)).toAdd
    (AffineFiniteAdditiveSubgroup.polynomial R j) = 0
  rw [← AffineFiniteAdditiveSubgroup.quotient_point_value R j Y (a ≫ j), h1,
    AdditiveGroupScheme.schemePoints_one]

variable [IsAlgClosed k] [GrpObj (affine (A := k) (MonoidAlgebra k X))] (χ : X)
  {E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
  (p : E ⟶ affine (A := k) (MonoidAlgebra k X)) [IsMonHom p]
  (n : affine (A := k) R ⟶ E) [IsMonHom n]
  (hk : IsPullback n (toUnit _) p η[affine (A := k) (MonoidAlgebra k X)])
  (σ : E ⟶ AdditiveGroupScheme.object k)
  (hcr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e₁ e₂ : Y ⟶ E),
    TwistedDefect.val ((e₁ * e₂) ≫ σ) =
      TwistedDefect.val (e₂ ≫ p ≫ DiagonalDefect.character χ) * TwistedDefect.val (e₁ ≫ σ) +
        TwistedDefect.val (e₂ ≫ σ))
  (htr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ affine (A := k) R),
    (e * (a ≫ n)) ≫ σ = (e ≫ σ) * (a ≫ j))
  (m : ℕ)
  (hcov : ∀ (Y : Over (NaiveOrthogonal.Base (A := k)))
    (h : Y ⟶ affine (A := k) (MonoidAlgebra k X)) (x : NaiveOrthogonal.globalRing Y),
    Polynomial.aeval (TwistedDefect.val (h ≫ DiagonalDefect.character χ) * x)
        (AffineFiniteAdditiveSubgroup.polynomial R j) =
      TwistedDefect.val (h ≫ DiagonalDefect.character χ) ^ m *
        Polynomial.aeval x (AffineFiniteAdditiveSubgroup.polynomial R j))

include hk hcr htr hcov in
/-- **The root correction factors uniquely through the whole finite kernel** (`root_lifts`). -/
theorem exists_root_factor
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X))
    [IsAffine E.left] (hf : Flat p.left) (hs : Surjective p.left) :
    ∃ u : k, ∃ r : E ⟶ affine (A := k) R,
      r ≫ j = RootCorrection.rootCorrection χ p σ u ∧
      (∀ r' : E ⟶ affine (A := k) R, r' ≫ j = RootCorrection.rootCorrection χ p σ u → r' = r) ∧
      (∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ affine (A := k) R),
        (e * (a ≫ n)) ≫ r = (e ≫ r) * a) ∧
      (∀ Y : Over (NaiveOrthogonal.Base (A := k)), (1 : Y ⟶ E) ≫ r = 1) ∧
      (∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (a : Y ⟶ affine (A := k) R),
        (a ≫ n) ≫ r = a) := by
  have : Mono j := Over.mono_of_mono_left _
  obtain ⟨u, hu, -⟩ := RootCorrection.exists_root_correction χ p n hk j σ hcr htr
    (AffineFiniteAdditiveSubgroup.polynomial R j) (AffineFiniteAdditiveSubgroup.polynomial_additive R j)
    (kernel_root R j) m hcov hΔ hf hs
  let x := RootCorrection.rootCorrection χ p σ u
  have hx : Polynomial.aeval (AdditiveGroupScheme.schemePointsMulEquiv k E x).toAdd
      (AffineFiniteAdditiveSubgroup.polynomial R j) = 0 := by
    have h := hu E (𝟙 E)
    rw [PolynomialDescent.val_polyMap_comp, Category.id_comp] at h
    exact h
  obtain ⟨r, hr, huniq⟩ := AffineFiniteAdditiveSubgroup.root_lifts R j E x hx
  have htx : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ affine (A := k) R),
      (e * (a ≫ n)) ≫ x = (e ≫ x) * (a ≫ j) :=
    fun Y e a => RootCorrection.rootCorrection_translate χ p σ n hk j htr u e a
  have h1 : ∀ Y : Over (NaiveOrthogonal.Base (A := k)), (1 : Y ⟶ E) ≫ x = 1 :=
    one_comp_eq_one χ p x hΔ (fun Y e₁ e₂ => RootCorrection.rootCorrection_crossed χ p σ hΔ hcr u e₁ e₂)
  exact ⟨u, r, hr, huniq, fun Y e a => factor_translate n j x htx r hr e a,
    fun Y => factor_one j x r hr (h1 Y), fun Y a => factor_kernel n j x htx r hr (h1 Y) a⟩

end Finite

section Iso

variable {k : Type u} [CommRing k] [GrpObj (affine (A := k) (MonoidAlgebra k X))] (χ : X)
  {E N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj N]
  (p : E ⟶ affine (A := k) (MonoidAlgebra k X)) [IsMonHom p]
  (n : N ⟶ E) (j : N ⟶ AdditiveGroupScheme.object k) [IsMonHom j] [IsIso j]
  (σ : E ⟶ AdditiveGroupScheme.object k)
  (hcr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e₁ e₂ : Y ⟶ E),
    TwistedDefect.val ((e₁ * e₂) ≫ σ) =
      TwistedDefect.val (e₂ ≫ p ≫ DiagonalDefect.character χ) * TwistedDefect.val (e₁ ≫ σ) +
        TwistedDefect.val (e₂ ≫ σ))
  (htr : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
    (e * (a ≫ n)) ≫ σ = (e ≫ σ) * (a ≫ j))

include hcr htr in
/-- **The entire-`Ga` branch**: for `IsIso j`, `r = σ ≫ inv j` is the unique factor, with the
same laws (no root correction). -/
theorem isIso_factor
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X)) :
    ∃ r : E ⟶ N, r ≫ j = σ ∧ (∀ r' : E ⟶ N, r' ≫ j = σ → r' = r) ∧
      (∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ N),
        (e * (a ≫ n)) ≫ r = (e ≫ r) * a) ∧
      (∀ Y : Over (NaiveOrthogonal.Base (A := k)), (1 : Y ⟶ E) ≫ r = 1) ∧
      (∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (a : Y ⟶ N), (a ≫ n) ≫ r = a) := by
  have hr : (σ ≫ inv j) ≫ j = σ := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h1 : ∀ Y : Over (NaiveOrthogonal.Base (A := k)), (1 : Y ⟶ E) ≫ σ = 1 :=
    one_comp_eq_one χ p σ hΔ hcr
  exact ⟨σ ≫ inv j, hr, fun r' h' => (cancel_mono j).mp (h'.trans hr.symm),
    fun Y e a => factor_translate n j σ htr _ hr e a, fun Y => factor_one j σ _ hr (h1 Y),
    fun Y a => factor_kernel n j σ htr _ hr (h1 Y) a⟩

end Iso

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RootKernelFactor
