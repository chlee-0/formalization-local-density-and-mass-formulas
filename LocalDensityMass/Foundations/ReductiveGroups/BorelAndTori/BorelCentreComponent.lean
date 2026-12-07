import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.NilpotentBorelInduction
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelTorusComparison
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.CentreIdeal
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.SpecHopfGroup
import LocalDensityMass.Foundations.GroupCentres.ZeroCenterCommutator
import TauCeti.Algebra.AlgebraicGroup.Center.Reduced
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Regularity
import TauCeti.RingTheory.TensorProduct.Reduced
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! # A positive-dimensional central component of a nilpotent group (background for Milne 17.61(a))

Let `Q` be the coordinate Hopf algebra of a smooth geometrically connected Borel subgroup
of positive dimension over an algebraically closed field `K`. Assume its `K)-points are nilpotent.

* `defect_eq`, `nativeIdeal_eq` (field only): on the Spec group of a commutative Hopf algebra (`specGroup`)
  the centre ideal `AffineGroupCenter.ideal` is the TauCeti centre ideal `centerDefiningIdeal`, as
  WHOLE ideals (defect = cocommutativity defect, by `comultiplication_specGroup`).
* `exists_upperCentralSeries_eq_top` (field only): nilpotent `K`-points give a finite upper central series
  of the terminal points of the Spec group ( `pointsEquiv`, project `unitPoints`).
* `centre_dim_pos_core`, `centre_dim_pos`: the WHOLE (possibly nonreduced) centre has positive
  dimension. Otherwise project `ZeroCenterCommutator.wholeCenterIso` identifies the Spec group with its
  centre, so `dim Q = 0`.
* `ringKrullDim_quotient_radical` (Mathlib only): `dim (R ⧸ √I) = dim (R ⧸ I)`.
* `component Q`: `J0 = (reducedCenterDefiningIdeal Q).identityComponent`, the ideal of the identity
  component of the reduced centre, a Hopf ideal of `Q` with `centerDefiningIdeal Q ≤ J0`.
  `reduced_smooth`, `component_smooth`, `component_connected`: `Q ⧸ Jred` and `Q ⧸ J0` are smooth;
  `Q ⧸ J0` is geometrically connected. `component_dim_eq`: `dim (Q ⧸ J0) = dim (Q ⧸ centre)` (equal Lie
  algebras of `N` and `N°`, both smooth; radical).
* `exists_central_component`: the conclusion shape of the `hstep` for the Hopf algebra `Q` itself.

The result concerns the centre of the Borel subgroup in arbitrary characteristic. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti
open scoped TensorProduct CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelCentreComponent

open NilpotentBorelInduction

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

section Comparison

variable {K : Type u} [Field K] (H : Type u) [CommRing H] [_root_.HopfAlgebra K H]

/-- The centre defect of the Spec group of `H` is the cocommutativity defect `Δx - τ(Δx)`. -/
theorem defect_eq (x : H) :
    AffineGroupCenter.defect (k := K) H x =
      LocalDensityMass.Foundations.ReductiveGroups.cocommDefect (k := K) x := by
  rw [AffineGroupCenter.defect, LocalDensityMass.Foundations.ReductiveGroups.cocommDefect,
    LocalDensityMass.Foundations.ReductiveGroups.comultiplication_specGroup]

/-- **and Hopf centre ideals agree** on the Spec group of `H`, as whole ideals. -/
theorem nativeIdeal_eq :
    AffineGroupCenter.ideal (k := K) H =
      (TauCeti.CommHopfAlgCat.centerDefiningIdeal (_root_.CommHopfAlgCat.of K H)).toIdeal := by
  have key : ∀ (A : Type u) [CommRing A] [Algebra K A] (f : H →ₐ[K] A),
      AffineGroupCenter.ideal (k := K) H ≤ RingHom.ker f ↔
        (TauCeti.CommHopfAlgCat.centerDefiningIdeal (_root_.CommHopfAlgCat.of K H)).toIdeal ≤
          RingHom.ker f := by
    intro A _ _ f
    rw [AffineGroupCenter.ideal_le_ker_iff,
      LocalDensityMass.Foundations.ReductiveGroups.centerDefiningIdeal_le_ker_iff]
    simp only [defect_eq]
  apply le_antisymm
  · exact ((key _ (Ideal.Quotient.mkₐ K
      (TauCeti.CommHopfAlgCat.centerDefiningIdeal (_root_.CommHopfAlgCat.of K H)).toIdeal)).2
        (Ideal.Quotient.mkₐ_ker K _).ge).trans (Ideal.Quotient.mkₐ_ker K _).le
  · exact ((key _ (Ideal.Quotient.mkₐ K (AffineGroupCenter.ideal (k := K) H))).1
      (Ideal.Quotient.mkₐ_ker K _).ge).trans (Ideal.Quotient.mkₐ_ker K _).le

end Comparison

section Points

variable {K : Type u} [Field K]

/-- **Nilpotent `K`-points give a finite upper central series of the terminal points** of the Spec group
of `Q` (convolution points = affine field points = terminal points). -/
theorem exists_upperCentralSeries_eq_top (Q : _root_.CommHopfAlgCat.{u} K)
    (hnil : Group.IsNilpotent (kPoints Q)) :
    ∃ N : ℕ, Subgroup.upperCentralSeries
      (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ affine (A := K) Q) N = ⊤ := by
  have h1 : Group.IsNilpotent (affine (A := K) K ⟶ affine (A := K) Q) :=
    Group.nilpotent_of_mulEquiv (G := kPoints Q) (BorelTorusComparison.pointsEquiv Q K)
  have h2 : Group.IsNilpotent (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ affine (A := K) Q) :=
    Group.nilpotent_of_mulEquiv (ZeroCenterCommutator.unitPoints (affine (A := K) Q)).symm
  exact h2.nilpotent'

end Points

section Positive

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- For a reduced, connected, finite-type commutative Hopf algebra `R` over an
algebraically closed field with a finite upper central series on terminal points and `0 < dim R`, the
quotient by the whole centre ideal has positive dimension. -/
theorem centre_dim_pos_core (R : Type u) [CommRing R] [_root_.HopfAlgebra K R]
    [Algebra.FiniteType K R] [IsReduced R] [ConnectedSpace (PrimeSpectrum R)] (N : ℕ)
    (hN : Subgroup.upperCentralSeries
      (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ affine (A := K) R) N = ⊤)
    (hpos : 0 < ringKrullDim R) :
    0 < ringKrullDim (R ⧸ AffineGroupCenter.ideal (k := K) R) := by
  let Q := AffineGroupCenter.Ring (k := K) R
  letI : GrpObj (affine (A := K) Q) := AffineGroupCenter.groupObject (k := K) R
  letI : Nontrivial Q := (AffineEtaleReduction.counit (A := K) Q).toRingHom.domain_nontrivial
  have h0 : 0 ≤ ringKrullDim Q := ringKrullDim_nonneg_of_nontrivial
  by_contra h
  have hd0 : ringKrullDim Q = 0 := le_antisymm (le_of_not_gt h) h0
  have hd : topologicalKrullDim (AffineGroupCenter.object (k := K) R).left = 0 := by
    change topologicalKrullDim (PrimeSpectrum Q) = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact hd0
  let e := ZeroCenterCommutator.wholeCenterIso R hd N hN
  have he := e.hom.left.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom.left
  have hR : topologicalKrullDim (affine (A := K) R).left = ringKrullDim R := by
    change topologicalKrullDim (PrimeSpectrum R) = _
    exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R
  exact (ne_of_gt hpos) (hR.symm.trans (he.trans hd))

/-- A smooth, geometrically connected, finite-type `Q` of positive dimension with nilpotent
`K`-points has a whole (possibly nonreduced) Hopf centre of positive dimension. -/
theorem centre_dim_pos (Q : FiniteTypeCommHopfAlgCat.{u, u} K)
    (hs : smoothCommHopfAlgProperty K Q.obj)
    (hc : geometricallyConnectedCommHopfAlgProperty K Q.obj)
    (hnil : Group.IsNilpotent (kPoints Q.obj)) (hpos : 0 < ringKrullDim Q.obj) :
    0 < ringKrullDim (Q.obj ⧸ (TauCeti.CommHopfAlgCat.centerDefiningIdeal Q.obj).toIdeal) := by
  haveI : Algebra.FiniteType K Q.obj := Q.property
  haveI : Algebra.Smooth K Q.obj := hs
  haveI : Algebra.IsGeometricallyReduced K Q.obj := TauCeti.isGeometricallyReduced_of_smooth K Q.obj
  haveI : IsReduced Q.obj := Algebra.isReduced_of_isGeometricallyReduced K
  haveI : ConnectedSpace (PrimeSpectrum Q.obj) :=
    geometricallyConnectedCommHopfAlgProperty.connectedSpace (k := K) hc
  obtain ⟨N, hN⟩ := exists_upperCentralSeries_eq_top Q.obj hnil
  have h := centre_dim_pos_core (K := K) Q.obj N hN hpos
  rw [nativeIdeal_eq] at h
  exact h

end Positive

/-- Mathlib only: the quotients by an ideal and by its radical have the same Krull dimension. -/
theorem ringKrullDim_quotient_radical {R : Type u} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I.radical) = ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]

section Component

variable {K : Type u} [Field K] [IsAlgClosed K] (Q : FiniteTypeCommHopfAlgCat.{u, u} K)

/-- `J0 = (Z(Q)_red)°`: the identity component of the reduced centre of `Q`, as a Hopf ideal of
`Q` (TauCeti `reducedCenterDefiningIdeal` and `HopfIdeal.identityComponent`). -/
def component : HopfIdeal K Q.obj :=
  HopfIdeal.identityComponent (H := Q) (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj)

/-- The whole centre ideal of `Q` lies in `J0`: `Spec (Q ⧸ J0)` is central in `Spec Q`. -/
theorem centerDefiningIdeal_le_component :
    TauCeti.CommHopfAlgCat.centerDefiningIdeal Q.obj ≤ component Q :=
  (TauCeti.CommHopfAlgCat.centerDefiningIdeal_le_reducedCenterDefiningIdeal Q.obj).trans
    (HopfIdeal.le_identityComponent (H := Q)
      (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj))

/-- The reduced centre `Q ⧸ Jred` is smooth (reduced, finite type, `K` algebraically closed). -/
theorem reduced_smooth :
    Algebra.Smooth K (FiniteTypeCommHopfAlgCat.quotient Q
      (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj)) := by
  haveI : IsReduced (Q.obj ⧸ (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj).toIdeal) :=
    TauCeti.CommHopfAlgCat.isReduced_quotient_reducedCenterDefiningIdeal Q.obj
  exact (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_isAlgClosed_of_isReduced K _)

/-- `Q ⧸ J0` is smooth. -/
theorem component_smooth :
    smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient Q.obj (component Q)) := by
  haveI := reduced_smooth Q
  exact (smoothCommHopfAlgProperty_iff _).mpr (HopfIdeal.smooth_identityComponent (H := Q)
    (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj))

/-- `Q ⧸ J0` is geometrically connected. -/
theorem component_connected :
    geometricallyConnectedCommHopfAlgProperty K
      (_root_.CommHopfAlgCat.quotient Q.obj (component Q)) :=
  HopfIdeal.geometricallyConnected_identityComponent (H := Q)
    (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj)

/-- **Dimension of `J0`**: `dim (Q ⧸ J0) = dim (Q ⧸ centre)` (equal Lie algebras of the reduced centre and
its identity component, both smooth; then the radical). -/
theorem component_dim_eq :
    ringKrullDim (Q.obj ⧸ (component Q).toIdeal) =
      ringKrullDim (Q.obj ⧸ (TauCeti.CommHopfAlgCat.centerDefiningIdeal Q.obj).toIdeal) := by
  haveI : Algebra.FiniteType K Q.obj := Q.property
  haveI hr0 := reduced_smooth Q
  have hr : Algebra.Smooth K (Q.obj ⧸
      (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj).toIdeal) := hr0
  have h0 : Algebra.Smooth K (Q.obj ⧸ (component Q).toIdeal) :=
    HopfIdeal.smooth_identityComponent (H := Q)
      (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj)
  have e0 := TauCeti.HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim.mp h0
  have er := TauCeti.HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim.mp hr
  have hA := (HopfIdeal.quotientLieEquiv (B := K) (component Q)).toLinearEquiv.finrank_eq
  have hB := (HopfIdeal.quotientLieEquiv (B := K)
    (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj)).toLinearEquiv.finrank_eq
  have hS := congrArg
    (fun S : LieSubalgebra K (Derivation K Q.obj (Bialgebra.CounitAlgebra K Q.obj K)) =>
      Module.finrank K S)
    (HopfIdeal.lieSubalgebra_identityComponent (H := Q)
      (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj))
  have hlie : Module.finrank K (Derivation K (Q.obj ⧸ (component Q).toIdeal)
        (Bialgebra.CounitAlgebra K (Q.obj ⧸ (component Q).toIdeal) K)) =
      Module.finrank K (Derivation K
        (Q.obj ⧸ (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj).toIdeal)
        (Bialgebra.CounitAlgebra K
          (Q.obj ⧸ (TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal Q.obj).toIdeal) K)) :=
    hA.trans (hS.trans hB.symm)
  refine e0.symm.trans ((congrArg (fun n : ℕ => (n : WithBot ℕ∞)) hlie).trans (er.trans ?_))
  rw [TauCeti.CommHopfAlgCat.reducedCenterDefiningIdeal_toIdeal]
  exact ringKrullDim_quotient_radical _

/-- For `Q` smooth, geometrically connected, of positive dimension, with nilpotent
`K`-points: the Hopf ideal `J0 = component Q` contains the whole centre ideal of `Q`, and `Q ⧸ J0` is
smooth, geometrically connected and of positive dimension (the `hstep` conclusion shape, for `Q`). -/
theorem exists_central_component (hs : smoothCommHopfAlgProperty K Q.obj)
    (hc : geometricallyConnectedCommHopfAlgProperty K Q.obj)
    (hnil : Group.IsNilpotent (kPoints Q.obj)) (hpos : 0 < ringKrullDim Q.obj) :
    ∃ J : HopfIdeal K Q.obj, TauCeti.CommHopfAlgCat.centerDefiningIdeal Q.obj ≤ J ∧
      smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient Q.obj J) ∧
      geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient Q.obj J) ∧
      0 < ringKrullDim (Q.obj ⧸ J.toIdeal) := by
  refine ⟨component Q, centerDefiningIdeal_le_component Q, component_smooth Q,
    component_connected Q, ?_⟩
  rw [component_dim_eq]
  exact centre_dim_pos Q hs hc hnil hpos

end Component

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelCentreComponent
