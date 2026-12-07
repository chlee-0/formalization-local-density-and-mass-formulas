import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.GroupTheory.Solvable
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelCentreCentrality

/-! # Positive dimension of the Borel quotient under strict induction

In characteristic two, the ambient centrality theorem rules out dimension zero for the
Borel quotient under the strict-dimension induction and non-solvability hypotheses.
A dimension-zero domain with a rational augmentation has just one rational point. Applied
to the smooth connected Borel quotient, this makes the Borel point subgroup trivial, so
all ambient points centralize it. The ambient centrality theorem then implies that every
ambient point is central. Abelianity of the rational points gives geometric solvability,
contradicting the non-solvability hypothesis.

The dimension-zero criterion for augmented domains applies in every characteristic. The
centrality theorem is used over an algebraically closed field of characteristic two.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry WithConv TauCeti TauCeti.HopfIdeal TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelPositiveDimension
open NilpotentBorelInduction StabilizerBorel
universe u

/-- A dimension-zero domain with an augmentation has only one rational point. -/
theorem points_subsingleton_of_dim_zero {k Q : Type u} [Field k] [CommRing Q]
    [IsDomain Q] [Algebra k Q] (c : Q →ₐ[k] k) (hd : ringKrullDim Q = 0) :
    Subsingleton (WithConv (Q →ₐ[k] k)) := by
  letI : Ring.KrullDimLE 0 Q := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hd
  letI : Field Q := (Ring.KrullDimLE.isField_of_isDomain (R := Q)).toField
  have hcinj : Function.Injective c := c.toRingHom.injective
  have hsurj : Function.Surjective (algebraMap k Q) := by
    intro q
    refine ⟨c q, hcinj ?_⟩
    exact c.commutes (c q)
  refine ⟨fun f g ↦ WithConv.ofConv_injective ?_⟩
  ext q
  obtain ⟨a, rfl⟩ := hsurj q
  rw [f.ofConv.commutes, g.ofConv.commutes]

/-- Every ambient point commutes with the range of a singleton point group. -/
theorem commute_range_of_subsingleton {P Q : Type*} [Group P] [Group Q] [Subsingleton Q]
    (f : Q →* P) (z : P) : ∀ h ∈ f.range, h * z = z * h := by
  rintro h ⟨q, rfl⟩
  have hq : q = 1 := Subsingleton.elim _ _
  simp [hq]

/-- Centrality of every point implies solvability of the group. -/
theorem solvable_of_forall_commute {P : Type*} [Group P]
    (h : ∀ a b : P, Commute a b) : Group.IsSolvable P := by
  letI : IsMulCommutative P := IsMulCommutative.of_comm fun a b ↦ (h a b).eq
  infer_instance

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- Bind the Borel quotient domain and its counit. No characteristic premise. -/
theorem borel_points_subsingleton_of_dim_zero {B : HopfIdeal k G.obj}
    (hB : HopfIdeal.IsBorelOverAlgClosed k G B)
    (hd : ringKrullDim (G.obj ⧸ B.toIdeal) = 0) :
    Subsingleton (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) := by
  let Q := FiniteTypeCommHopfAlgCat.quotient G B
  letI : Algebra.Smooth k Q.obj := hB.2.prop.smooth
  letI : _root_.IsReduced Q.obj := isReduced_of_smooth k Q.obj
  letI : IrreducibleSpace (PrimeSpectrum Q.obj) :=
    hB.2.prop.geometricallyConnected.irreducibleSpace k Q.obj
  letI : IsDomain Q.obj := FiniteOrbitCentrality.domain_of_reduced_irreducible
  exact points_subsingleton_of_dim_zero (Bialgebra.counitAlgHom k Q.obj) hd

/-- The Borel quotient has positive dimension under the strict-dimension induction hypothesis. -/
theorem borel_dim_pos_of_strictIH [CharP k 2]
    (hs : smoothCommHopfAlgProperty k G.obj)
    (hc : geometricallyConnectedCommHopfAlgProperty k G.obj) {B : HopfIdeal k G.obj}
    (hB : HopfIdeal.IsBorelOverAlgClosed k G B)
    (hnil : Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)))
    (hIH : ∀ (G' : FiniteTypeCommHopfAlgCat.{u, u} k), smoothCommHopfAlgProperty k G'.obj →
      geometricallyConnectedCommHopfAlgProperty k G'.obj →
      ringKrullDim G'.obj < ringKrullDim G.obj → ∀ B' : HopfIdeal k G'.obj,
      HopfIdeal.IsBorelOverAlgClosed k G' B' →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G'.obj B')) →
      geometricallySolvablePointsCommHopfAlgProperty k G'.obj)
    (hns : ¬ geometricallySolvablePointsCommHopfAlgProperty k G.obj) :
    0 < ringKrullDim (G.obj ⧸ B.toIdeal) := by
  by_contra hpos
  let Q := _root_.CommHopfAlgCat.quotient G.obj B
  letI : Nontrivial (G.obj ⧸ B.toIdeal) :=
    (Bialgebra.counitAlgHom k Q).toRingHom.domain_nontrivial
  have hnonneg : 0 ≤ ringKrullDim (G.obj ⧸ B.toIdeal) := ringKrullDim_nonneg_of_nontrivial
  have hd : ringKrullDim (G.obj ⧸ B.toIdeal) = 0 :=
    le_antisymm (le_of_not_gt hpos) hnonneg
  letI : Subsingleton (kPoints Q) := borel_points_subsingleton_of_dim_zero G hB hd
  let f : kPoints Q →* kPoints G.obj :=
    ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
      (_root_.CommHopfAlgCat.mkQuotient G.obj B)).app (CommAlgCat.of k k)).hom
  letI : Algebra.Smooth k G.obj := hs
  letI : _root_.IsReduced G := isReduced_of_smooth k G.obj
  letI : IrreducibleSpace (PrimeSpectrum G) := hc.irreducibleSpace k G.obj
  obtain ⟨M, hAdd, hModule, hComodule, hFinite, m, hm, hclosed, hD, _hconj, hcontain⟩ :=
    OrbitWitness.exists_closedOrbit_of_not_geometricallySolvable (H := G) hc hns
  letI := hAdd
  letI := hModule
  letI := hComodule
  letI := hFinite
  obtain ⟨t, hP⟩ := stabilizerComponent_eq_conjugate G hs hc hB hnil hIH hD hcontain
  have hcent : ∀ z g : kPoints G.obj, Commute z g := by
    intro z g
    apply BorelCentreCentrality.point_central_of_stabilizerComponent_eq_conjugate
      G m hm hclosed B t hP z
    change ∀ h ∈ f.range, h * z = z * h
    exact commute_range_of_subsingleton f z
  have hsolv : Group.IsSolvable (WithConv (G →ₐ[k] k)) := solvable_of_forall_commute hcent
  exact hns
    ((geometricallySolvablePointsCommHopfAlgProperty.iff_exists_derivedSeriesDefiningIdeal_eq_augmentation
        G.obj).mpr
      (G.obj.isSolvable_points_iff_exists_derivedSeriesDefiningIdeal_eq_augmentation.mp hsolv))

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelPositiveDimension
