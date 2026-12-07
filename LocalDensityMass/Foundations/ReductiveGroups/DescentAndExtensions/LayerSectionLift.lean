import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.StageDiagonalCorrection
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.LayerCovarianceBinding

/-! # Lifting a torus through one layer extension (background for Milne 17.61)

* `hconj_transport`: the inverse-right conjugation law on `E` (weight `e ≫ q ≫ w`) gives the same law
 on pullback extension's pulled-back stage `object q s` for `ns q s n hk`, with weight `e ≫ ps ≫ s ≫ w`
 (compose with the homomorphism `pullback.fst`, then `pullback.condition`).
* `exists_lift`: for `D(X) = affine k[X]` (its GIVEN group, `hΔ`), a flat surjective group map
 `q : E ⟶ H` of affine groups, a monomorphic group map `s : D(X) ⟶ H`, the whole kernel
 `n : affine R ⟶ E` of `q` with a closed immersion group map `j : affine R ⟶ Ga`, a
 weight `w : H ⟶ Ga` with `s ≫ w = character χ`, and the inverse-right law on `E`: there is a group
 map `s' : D(X) ⟶ E` with `s' ≫ q = s` (and `s'` is a monomorphism). Proof: `hconj_transport`;
 `exists_stage_crossed` (corrected `σ'`); `exists_layer_homSection_of_conj` (section `s₀`
 of `ps`); `s' = s₀ ≫ pullback.fst q s`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerSectionLift

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaLayerSectionLift {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

section Transport

variable {k : Type u} [Field k]
  {D E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj D] [GrpObj E] [GrpObj H] [GrpObj N]
  (q : E ⟶ H) [IsMonHom q] (s : D ⟶ H) [IsMonHom s] [Mono s]
  (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) q η[H])
  (j : N ⟶ AdditiveGroupScheme.object k) (w : H ⟶ AdditiveGroupScheme.object k)

/-- The group structure of the pulled-back extension (`ClosedGroupPreimage`). -/
local instance objectGroupLayerSectionLift : GrpObj (SectionPullback.object q s) :=
  ClosedGroupPreimage.groupObject q s

/-- **The conjugation law descends to the pulled-back stage**, weight `e ≫ ps ≫ s ≫ w`. -/
theorem hconj_transport
    (hconj : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a b : Y ⟶ N),
      b ≫ n = e⁻¹ * ((a ≫ n) * e) →
        TwistedDefect.val (b ≫ j) = TwistedDefect.val (e ≫ q ≫ w) * TwistedDefect.val (a ≫ j))
    (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ SectionPullback.object q s)
    (a b : Y ⟶ N)
    (hb : b ≫ SectionPullback.ns q s n hk = e⁻¹ * ((a ≫ SectionPullback.ns q s n hk) * e)) :
    TwistedDefect.val (b ≫ j) =
      TwistedDefect.val (e ≫ SectionPullback.ps q s ≫ s ≫ w) * TwistedDefect.val (a ≫ j) := by
  have := SectionPullback.fst_isMonHom' q s
  have h1 : b ≫ n = (e ≫ pullback.fst q s)⁻¹ * ((a ≫ n) * (e ≫ pullback.fst q s)) := by
    have h := congrArg (fun t => t ≫ pullback.fst q s) hb
    simp only [Category.assoc, SectionPullback.ns_fst, MonObj.mul_comp, GrpObj.inv_comp] at h
    exact h
  have hw : e ≫ pullback.fst q s ≫ q ≫ w = e ≫ SectionPullback.ps q s ≫ s ≫ w := by
    rw [← Category.assoc (pullback.fst q s), pullback.condition, Category.assoc]
    rfl
  rw [hconj Y _ a b h1, Category.assoc, hw]

end Transport

variable {X : Type u} [CommGroup X]

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupLayerSectionLift : Monoid X :=
  CommMonoid.toMonoid

section Lift

variable {k : Type u} [Field k] [IsAlgClosed k]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  (j : affine (A := k) R ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
  [GrpObj (affine (A := k) (MonoidAlgebra k X))]
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))
  (χ : X)
  {E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  [IsAffine E.left] [IsAffine H.left]
  (q : E ⟶ H) [IsMonHom q] (s : affine (A := k) (MonoidAlgebra k X) ⟶ H) [IsMonHom s] [Mono s]
  (n : affine (A := k) R ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) q η[H])
  (w : H ⟶ AdditiveGroupScheme.object k) (hw : s ≫ w = DiagonalDefect.character χ)
  (hconj : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E)
    (a b : Y ⟶ affine (A := k) R),
    b ≫ n = e⁻¹ * ((a ≫ n) * e) →
      TwistedDefect.val (b ≫ j) = TwistedDefect.val (e ≫ q ≫ w) * TwistedDefect.val (a ≫ j))

/-- The group structure of the pulled-back extension (`ClosedGroupPreimage`). -/
local instance objectGroupLayerSectionLiftTorus : GrpObj (SectionPullback.object q s) :=
  ClosedGroupPreimage.groupObject q s

include hΔ hk hw hconj in
/-- **The torus lifts through the layer**: a group map `s' : D(X) ⟶ E` with `s' ≫ q = s`. -/
theorem exists_lift [Flat q.left] [Surjective q.left] :
    ∃ s' : affine (A := k) (MonoidAlgebra k X) ⟶ E, IsMonHom s' ∧ Mono s' ∧ s' ≫ q = s := by
  have := SectionPullback.object_isAffine (MonoidAlgebra k X) q s
  have := SectionPullback.ps_isMonHom q s
  have := SectionPullback.ns_isMonHom q s n hk
  have := SectionPullback.fst_isMonHom' q s
  have hst : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ SectionPullback.object q s)
      (a b : Y ⟶ affine (A := k) R),
      b ≫ SectionPullback.ns q s n hk = e⁻¹ * ((a ≫ SectionPullback.ns q s n hk) * e) →
        TwistedDefect.val (b ≫ j) =
          TwistedDefect.val (e ≫ SectionPullback.ps q s ≫ DiagonalDefect.character χ) *
            TwistedDefect.val (a ≫ j) := by
    intro Y e a b hb
    rw [← hw]
    exact hconj_transport q s n hk j w hconj Y e a b hb
  obtain ⟨c₀, -, -, c, -, -, hcr, htr, -, -⟩ :=
    StageDiagonal.exists_stage_crossed hΔ χ q s n hk j hst
  obtain ⟨_u, _r, -, -, s₀, -, hs₀, hsm, -⟩ :=
    LayerCovariance.exists_layer_homSection_of_conj R j χ (SectionPullback.ps q s)
      (SectionPullback.ns q s n hk) (SectionPullback.ns_isPullback q s n hk) hst
      (DiagonalDefect.correction c (SectionPullback.ps q s) (TwistedDefect.pt _ c₀)) hcr htr hΔ
      (SectionPullback.ps_flat q s) (SectionPullback.ps_surjective q s)
  have := hsm
  have hlift : (s₀ ≫ pullback.fst q s) ≫ q = s := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (s₀ ≫ SectionPullback.ps q s) ≫ s = s
    rw [hs₀, Category.id_comp]
  refine ⟨s₀ ≫ pullback.fst q s, inferInstance, ?_, hlift⟩
  have : Mono ((s₀ ≫ pullback.fst q s) ≫ q) := by rw [hlift]; infer_instance
  exact mono_of_mono _ q

end Lift

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerSectionLift
