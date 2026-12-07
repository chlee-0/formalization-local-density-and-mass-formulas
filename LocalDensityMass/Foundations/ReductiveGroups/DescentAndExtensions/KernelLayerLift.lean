import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.LayerSectionLift

/-! # The torus lift for a GENERAL kernel layer (background for Milne 17.61)

* `exists_lift`: lifts a torus through a general group `N` over `Spec k` with the whole
 kernel square of `q`, a closed immersion group map `j : N ⟶ Ga`, and the inverse-right
 conjugation law in the exact triangular layer conjugation clause (ii) shape. No affineness of `N` and no ring `R` is
 assumed: `N` is affine by `kernel_isAffine`; `affine Γ(N)` carries transported group
 `AffineExtensionCoordinates.group N`; the Γ-Spec inverse `iN` is a group map; `iN ≫ j` and
 `iN ≫ n`, the whole square (`IsPullback.of_iso` at the corner) and the conjugation law transport;
 then one call of `exists_lift`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.KernelLayerLift

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaKernelLayerLift {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

variable {X : Type u} [CommGroup X]

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupKernelLayerLift : Monoid X :=
  CommMonoid.toMonoid

variable {k : Type u} [Field k] [IsAlgClosed k]
  [GrpObj (affine (A := k) (MonoidAlgebra k X))]
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))
  (χ : X)
  {E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H] [GrpObj N]
  [IsAffine E.left] [IsAffine H.left]
  (q : E ⟶ H) [IsMonHom q] (s : affine (A := k) (MonoidAlgebra k X) ⟶ H) [IsMonHom s] [Mono s]
  (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) q η[H])
  (j : N ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
  (w : H ⟶ AdditiveGroupScheme.object k) (hw : s ≫ w = DiagonalDefect.character χ)
  (hconj : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a b : Y ⟶ N),
    b ≫ n = e⁻¹ * ((a ≫ n) * e) →
      TwistedDefect.val (b ≫ j) = TwistedDefect.val (e ≫ q ≫ w) * TwistedDefect.val (a ≫ j))

include hΔ hk hw hconj in
/-- **The torus lifts through a GENERAL kernel layer**: a group map `s' : D(X) ⟶ E` with
`s' ≫ q = s` (and `s'` is a monomorphism). -/
theorem exists_lift [Flat q.left] [Surjective q.left] :
    ∃ s' : affine (A := k) (MonoidAlgebra k X) ⟶ E, IsMonHom s' ∧ Mono s' ∧ s' ≫ q = s := by
  have : IsAffine N.left := StageDefect.kernel_isAffine q n hk
  let := AffineExtensionCoordinates.group N
  have := AffineExtensionCoordinates.inv_isMonHom N
  let iN := (ComponentAffine.globalIso N).inv
  have : IsIso iN.left := by
    change IsIso ((Over.forget _).map iN)
    infer_instance
  have : IsClosedImmersion (iN ≫ j).left := by
    change IsClosedImmersion (iN.left ≫ j.left)
    infer_instance
  have hk' : IsPullback (iN ≫ n) (toUnit _) q η[H] :=
    hk.of_iso (ComponentAffine.globalIso N) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [iN]) (by simp) (by simp) (by simp)
  have hconj' : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E)
      (a b : Y ⟶ affine (A := k) (NaiveOrthogonal.globalRing N)),
      b ≫ (iN ≫ n) = e⁻¹ * ((a ≫ (iN ≫ n)) * e) →
        TwistedDefect.val (b ≫ (iN ≫ j)) =
          TwistedDefect.val (e ≫ q ≫ w) * TwistedDefect.val (a ≫ (iN ≫ j)) := by
    intro Y e a b hb
    rw [← Category.assoc, ← Category.assoc] at hb ⊢
    rw [← Category.assoc]
    exact hconj Y e (a ≫ iN) (b ≫ iN) hb
  exact LayerSectionLift.exists_lift (NaiveOrthogonal.globalRing N) (iN ≫ j) hΔ χ q s (iN ≫ n) hk'
    w hw hconj'

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.KernelLayerLift
