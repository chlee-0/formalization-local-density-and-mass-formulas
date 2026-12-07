import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenter
import LocalDensityMass.Geometry.Smoothening.AffineHopf
import TauCeti.Algebra.AlgebraicGroup.Center.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import TauCeti.Algebra.Coalgebra.Convolution

/-! # The native centre ideal is the TauCeti centre ideal

* `centerDefiningIdeal_le_ker_iff`: for a commutative Hopf algebra `H` over a field `k` and any
  algebra map `f : H →ₐ[k] A`, the TauCeti centre ideal lies in `ker f` exactly when `f` kills
  the WHOLE cocommutativity defect `Δx - τ(Δx)` in the first tensor factor, for every `x`.
* `centerDefiningIdeal_nativeHopfAlgCat`: for the coordinate ring `R` of an actual affine group
  (`GrpObj (affine R)`) with its native Hopf structure `AffineHopf.hopf`, the TauCeti centre
  ideal equals the project's literal centre ideal `AffineGroupCenter.ideal R`, as WHOLE ideals.

Both ideals have the same universal property (the native one is
`AffineGroupCenter.ideal_le_ker_iff`), so each lies in the kernel of the quotient map of the
other. No reducedness, smoothness or rational-point argument is used; nilpotents are kept.

The convolution calculations follow the arguments of
`TauCeti.CommHopfAlgCat.tensorMap_comul_eq_convMul`,
`TauCeti.CommHopfAlgCat.tensorMap_comm_comul_eq_convMul` and
`TauCeti.CommHopfAlgCat.map_centerDefect_eq_zero_iff_isCentralPoint` (private upstream).
Copyright (c) 2026 The Tau Ceti contributors, released under the Apache 2.0 license.
-/

open CategoryTheory WithConv
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

section Defect

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [_root_.HopfAlgebra k H]

/-- The cocommutativity defect `Δx - τ(Δx)` of a bialgebra. -/
noncomputable def cocommDefect (x : H) : H ⊗[k] H :=
  _root_.Bialgebra.comulAlgHom k H x -
    Algebra.TensorProduct.comm k H H (_root_.Bialgebra.comulAlgHom k H x)

/-- Follows the argument of `TauCeti.CommHopfAlgCat.tensorMap_comul_eq_convMul` (private upstream). -/
theorem cocomm_tensorMap_comul_eq_convMul {A : Type u} [CommRing A] [Algebra k A]
    (g : WithConv (H →ₐ[k] A)) :
    toConv ((Algebra.TensorProduct.map g.ofConv (AlgHom.id k H)).comp
      (_root_.Bialgebra.comulAlgHom k H)) =
      AlgHom.mapValue
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := H)) g *
        toConv (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := H)) := by
  rw [TauCeti.Bialgebra.toConv_comp_comulAlgHom]
  simp only [AlgHom.mapValue_apply]
  rw [Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]

/-- Follows the argument of `TauCeti.CommHopfAlgCat.tensorMap_comm_comul_eq_convMul` (private upstream). -/
theorem cocomm_tensorMap_comm_comul_eq_convMul {A : Type u} [CommRing A] [Algebra k A]
    (g : WithConv (H →ₐ[k] A)) :
    toConv ((Algebra.TensorProduct.map g.ofConv (AlgHom.id k H)).comp
      ((Algebra.TensorProduct.comm k H H).toAlgHom.comp
        (_root_.Bialgebra.comulAlgHom k H))) =
      toConv (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := H)) *
        AlgHom.mapValue
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := H)) g := by
  have h := congrArg
    (AlgHom.mapValue (H := H) (Algebra.TensorProduct.map g.ofConv (AlgHom.id k H)))
    (TauCeti.HopfAlgebra.convMul_includeRight_includeLeft (R := k) (H := H))
  symm
  simpa only [map_mul, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_assoc,
    Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id] using h

/-- A point kills every cocommutativity defect exactly when it is universally central. -/
theorem map_cocommDefect_eq_zero_iff_isCentralPoint {A : Type u} [CommRing A] [Algebra k A]
    (g : WithConv (H →ₐ[k] A)) :
    (∀ x : H, Algebra.TensorProduct.map g.ofConv (AlgHom.id k H) (cocommDefect (k := k) x) = 0) ↔
      TauCeti.HopfAlgebra.IsCentralPoint g := by
  rw [TauCeti.HopfAlgebra.isCentralPoint_iff_commute_includeRight, commute_iff_eq]
  constructor
  · intro h
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    have hx := h x
    rw [cocommDefect, map_sub, sub_eq_zero] at hx
    have h₁ := DFunLike.congr_fun
      (WithConv.toConv_injective (cocomm_tensorMap_comul_eq_convMul g)) x
    have h₂ := DFunLike.congr_fun
      (WithConv.toConv_injective (cocomm_tensorMap_comm_comul_eq_convMul g)) x
    exact h₁.symm.trans (hx.trans h₂)
  · intro h x
    have hx := DFunLike.congr_fun (WithConv.toConv_injective h) x
    rw [cocommDefect, map_sub, sub_eq_zero]
    have h₁ := DFunLike.congr_fun
      (WithConv.toConv_injective (cocomm_tensorMap_comul_eq_convMul g)) x
    have h₂ := DFunLike.congr_fun
      (WithConv.toConv_injective (cocomm_tensorMap_comm_comul_eq_convMul g)) x
    exact h₁.trans (hx.trans h₂.symm)

/-- **Universal property of the TauCeti centre ideal.** It lies in `ker f` exactly when `f` kills
the whole cocommutativity defect of every element. -/
theorem centerDefiningIdeal_le_ker_iff {A : Type u} [CommRing A] [Algebra k A]
    (f : H →ₐ[k] A) :
    (TauCeti.CommHopfAlgCat.centerDefiningIdeal (_root_.CommHopfAlgCat.of k H)).toIdeal ≤
        RingHom.ker f ↔
      ∀ x : H, Algebra.TensorProduct.map f (AlgHom.id k H) (cocommDefect (k := k) x) = 0 := by
  let Hc := _root_.CommHopfAlgCat.of k H
  let Ac : CommAlgCat.{u} k := CommAlgCat.of k A
  let g : WithConv (Hc →ₐ[k] Ac) := toConv f
  have hpts := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff Hc
      (TauCeti.CommHopfAlgCat.centerDefiningIdeal Hc) Ac g).symm.trans
    (TauCeti.CommHopfAlgCat.mem_centerPointsSubgroup_iff Hc Ac g)
  refine Iff.trans ?_ (hpts.trans
    (map_cocommDefect_eq_zero_iff_isCentralPoint (H := H) (A := A) (toConv f)).symm)
  constructor
  · intro hle h hh
    exact RingHom.mem_ker.mp (hle (TauCeti.HopfIdeal.mem_toIdeal.mpr hh))
  · intro hf h hh
    exact RingHom.mem_ker.mpr (hf h (TauCeti.HopfIdeal.mem_toIdeal.mp hh))

end Defect

section CoordinateAlgebra

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k) R)]

/-- The coordinate ring of the affine group with its Hopf structure
(`AffineHopf.hopf`: the group's comultiplication, counit and inverse), bundled. -/
noncomputable def nativeHopfAlgCat : _root_.CommHopfAlgCat.{u} k :=
  letI : _root_.HopfAlgebra k R := LocalDensityMass.AffineHopf.hopf (k := k) R
  _root_.CommHopfAlgCat.of k R

/-- For the Hopf structure of an affine group, the TauCeti centre ideal is
the project's centre ideal, as whole ideals. -/
theorem centerDefiningIdeal_nativeHopfAlgCat :
    (TauCeti.CommHopfAlgCat.centerDefiningIdeal (nativeHopfAlgCat (k := k) R)).toIdeal =
      LocalDensityMass.AffineGroupCenter.ideal (k := k) R := by
  letI : _root_.HopfAlgebra k R := LocalDensityMass.AffineHopf.hopf (k := k) R
  have key : ∀ (A : Type u) [CommRing A] [Algebra k A] (f : R →ₐ[k] A),
      (TauCeti.CommHopfAlgCat.centerDefiningIdeal (nativeHopfAlgCat (k := k) R)).toIdeal ≤
          RingHom.ker f ↔ LocalDensityMass.AffineGroupCenter.ideal (k := k) R ≤ RingHom.ker f := by
    intro A _ _ f
    exact (centerDefiningIdeal_le_ker_iff (H := R) f).trans
      (LocalDensityMass.AffineGroupCenter.ideal_le_ker_iff f).symm
  apply le_antisymm
  · exact ((key _ (Ideal.Quotient.mkₐ k (LocalDensityMass.AffineGroupCenter.ideal (k := k) R))).2
      (Ideal.Quotient.mkₐ_ker k _).ge).trans (Ideal.Quotient.mkₐ_ker k _).le
  · let J : Ideal R :=
      (TauCeti.CommHopfAlgCat.centerDefiningIdeal (nativeHopfAlgCat (k := k) R)).toIdeal
    exact ((key _ (Ideal.Quotient.mkₐ k J)).1
      (Ideal.Quotient.mkₐ_ker k J).ge).trans (Ideal.Quotient.mkₐ_ker k J).le

end CoordinateAlgebra

end LocalDensityMass.Foundations.ReductiveGroups
