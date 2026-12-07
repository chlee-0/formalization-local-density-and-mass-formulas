import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.RootKernelFactor
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.KernelSectionDescent

/-! # The homomorphic section of a closed `Ga`-layer extension (background for Milne 17.61)

Setting. `k` an algebraically closed field, `X` a commutative group, one universe `u`.
`D = affine k[X]` with its GIVEN `GrpObj` and `hΔ`; `character χ` is diagonal defect coboundary's same
`DiagonalDefect.character`. `E` is a group with an affine scheme and `p : E ⟶ D` a flat surjective
group map. The layer is `affine R` with a closed immersion group map `j : affine R ⟶ Ga`; NEITHER
finiteness of `R` NOR `IsIso j` is assumed. `n : affine R ⟶ E` is a group map with the whole
kernel square `hk`, and `σ : E ⟶ Ga` has root kernel factorization's right crossed law `hcr` and translation law `htr`.

* `rootCorrection_zero`: `RootCorrection.rootCorrection χ p σ 0 = σ`.
* `exists_layer_factor`: `finite_or_isIso R j` dispatches between the finite case of root kernel factorization
 `exists_root_factor` (with the covariance `hcov` of the same polynomial `polynomial R j`, needed
 only there and stated under the instance binder `[Module.Finite k R]`) and `isIso_factor`
 (with `u = 0`). In both cases: some `u : k` and `r` with `r ≫ j = rootCorrection χ p σ u`,
 uniqueness of `r` for that composite and the root kernel factorization translation/unit/kernel laws.
* `exists_layer_homSection`: with kernel section descent's conjugation law `hconj` for `n`, `j` and
 `w = character χ`, the same `u` and `r` give kernel section descent's UNIQUE homomorphic section `s` of `p` through
 `KernelSection.tau n r` (`hcx` is `rootCorrection_crossed`; `Mono j` from the closed
 immersion). -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerHomSection

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaLayerHomSection {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

variable {X : Type u} [CommGroup X]

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupLayerHomSection : Monoid X :=
  CommMonoid.toMonoid

section Zero

variable {k : Type u} [CommRing k] [GrpObj (affine (A := k) (MonoidAlgebra k X))] (χ : X)
  {E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
  (p : E ⟶ affine (A := k) (MonoidAlgebra k X)) (σ : E ⟶ AdditiveGroupScheme.object k)

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] [GrpObj E] in
/-- The root correction with `u = 0` is the map. -/
theorem rootCorrection_zero : RootCorrection.rootCorrection χ p σ 0 = σ := by
  apply TwistedDefect.val_injective
  rw [RootCorrection.rootCorrection, TwistedDefect.val_pt, map_zero, mul_zero, sub_zero]

end Zero

section Layer

variable {k : Type u} [Field k] [IsAlgClosed k]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
  [GrpObj (affine (A := k) (MonoidAlgebra k X))] (χ : X)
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
  (hcov : ∀ [Module.Finite k R] (Y : Over (NaiveOrthogonal.Base (A := k)))
    (h : Y ⟶ affine (A := k) (MonoidAlgebra k X)) (x : NaiveOrthogonal.globalRing Y),
    Polynomial.aeval (TwistedDefect.val (h ≫ DiagonalDefect.character χ) * x)
        (AffineFiniteAdditiveSubgroup.polynomial R j) =
      TwistedDefect.val (h ≫ DiagonalDefect.character χ) ^ m *
        Polynomial.aeval x (AffineFiniteAdditiveSubgroup.polynomial R j))
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))

include hk hcr htr hcov hΔ in
/-- **The layer factor in both branches** of `finite_or_isIso`. -/
theorem exists_layer_factor [IsAffine E.left] (hf : Flat p.left) (hs : Surjective p.left) :
    ∃ u : k, ∃ r : E ⟶ affine (A := k) R,
      r ≫ j = RootCorrection.rootCorrection χ p σ u ∧
      (∀ r' : E ⟶ affine (A := k) R, r' ≫ j = RootCorrection.rootCorrection χ p σ u → r' = r) ∧
      (∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a : Y ⟶ affine (A := k) R),
        (e * (a ≫ n)) ≫ r = (e ≫ r) * a) ∧
      (∀ Y : Over (NaiveOrthogonal.Base (A := k)), (1 : Y ⟶ E) ≫ r = 1) ∧
      (∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (a : Y ⟶ affine (A := k) R),
        (a ≫ n) ≫ r = a) := by
  rcases AffineFiniteAdditiveSubgroup.finite_or_isIso R j with hfin | hiso
  · have := hfin
    exact RootKernelFactor.exists_root_factor R j χ p n hk σ hcr htr m hcov hΔ hf hs
  · have := hiso
    obtain ⟨r, hr, huniq, htr', h1, hker⟩ :=
      RootKernelFactor.isIso_factor χ p n j σ hcr htr hΔ
    refine ⟨0, r, ?_, ?_, htr', h1, hker⟩
    · rw [rootCorrection_zero, hr]
    · intro r' h'
      rw [rootCorrection_zero] at h'
      exact huniq r' h'

include hk hcr htr hcov hΔ in
/-- **The UNIQUE homomorphic section of the layer extension** through `τ = 𝟙 E * (r ≫ n)⁻¹`. -/
theorem exists_layer_homSection [IsAffine E.left] (hf : Flat p.left) (hs : Surjective p.left)
    (hconj : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E)
      (a b : Y ⟶ affine (A := k) R),
      b ≫ n = e⁻¹ * ((a ≫ n) * e) →
        TwistedDefect.val (b ≫ j) =
          TwistedDefect.val (e ≫ p ≫ DiagonalDefect.character χ) * TwistedDefect.val (a ≫ j)) :
    ∃ u : k, ∃ r : E ⟶ affine (A := k) R,
      r ≫ j = RootCorrection.rootCorrection χ p σ u ∧
      (∀ r' : E ⟶ affine (A := k) R, r' ≫ j = RootCorrection.rootCorrection χ p σ u → r' = r) ∧
      ∃ s : affine (A := k) (MonoidAlgebra k X) ⟶ E,
        p ≫ s = KernelSection.tau n r ∧ s ≫ p = 𝟙 _ ∧ IsMonHom s ∧
          ∀ s' : affine (A := k) (MonoidAlgebra k X) ⟶ E, p ≫ s' = KernelSection.tau n r →
            s' = s := by
  have : Mono j := Over.mono_of_mono_left _
  have : IsAffine (affine (A := k) (MonoidAlgebra k X)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MonoidAlgebra k X))))
  obtain ⟨u, r, hr, huniq, htr', -, -⟩ :=
    exists_layer_factor R j χ p n hk σ hcr htr m hcov hΔ hf hs
  obtain ⟨s, hs1, hs2, hsm, hsu⟩ := KernelSection.exists_homSection p n hk r j
    (DiagonalDefect.character χ) (RootCorrection.rootCorrection χ p σ u) hf hs htr' hr
    (fun Y e₁ e₂ => RootCorrection.rootCorrection_crossed χ p σ hΔ hcr u e₁ e₂) hconj
  exact ⟨u, r, hr, huniq, s, hs1, hs2, hsm, hsu⟩

end Layer

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerHomSection
