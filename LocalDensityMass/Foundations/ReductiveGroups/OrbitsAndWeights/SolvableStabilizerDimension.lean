import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelConjugacy
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Tangent.KrullDimension
import TauCeti.RingTheory.FiniteType.PointSeparation

/-! # Dimension of a whole solvable stabilizer

Over an algebraically closed field, a closed subgroup with solvable geometric
points has dimension at most that of any Borel. Its reduced identity component
has the same Krull dimension. It lies in a Borel, and conjugate Borels have
isomorphic coordinate rings.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SolvableStabilizerDimension

universe u

section Dimension

/-- An open immersion identifies the local dimensions at a point and its image. -/
theorem stalk_dimension_eq_of_openImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) :=
  (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm

/-- A quotient and its radical quotient have the same prime-spectrum dimension. -/
theorem quotient_radical_dimension {R : Type u} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I.radical) = ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]

/-- A ring equivalence preserves the dimension of the quotient by the transported ideal. -/
theorem quotient_comap_equiv_dimension {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal S) :
    ringKrullDim (R ⧸ I.comap (e : R →+* S)) = ringKrullDim (S ⧸ I) := by
  apply ringKrullDim_eq_of_ringEquiv
  refine Ideal.quotientEquiv _ I e ?_
  exact (Ideal.map_comap_of_surjective (e : R →+* S) e.surjective I).symm

end Dimension

section Hopf

open WithConv TauCeti TauCeti.HopfIdeal

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- The quotient to the identity component preserves the dimension. -/
theorem identityComponent_dimension :
    ringKrullDim (FiniteTypeCommHopfAlgCat.identityComponent G) = ringKrullDim G := by
  let C := FiniteTypeCommHopfAlgCat.identityComponent G
  let q := FiniteTypeCommHopfAlgCat.toBialgHom
    (FiniteTypeCommHopfAlgCat.identityComponentCoordinateMap G)
  let f : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of G) :=
    Spec.map (CommRingCat.ofHom q.toAlgHom.toRingHom)
  have hq : Function.Surjective q := CommHopfAlgCat.mkQuotient_surjective G.obj _
  have hker := FiniteTypeCommHopfAlgCat.identityComponentCoordinateMap_ker G
  let _ : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing k G
  let _ : LocallyConnectedSpace (PrimeSpectrum G) := inferInstance
  let e := PrimeSpectrum.connectedComponentIdempotent (TauCeti.Bialgebra.augmentationPoint k G)
  letI : IsOpenImmersion f :=
    (isOpenImmersion_SpecMap_iff_of_surjective
      (CommRingCat.ofHom q.toAlgHom.toRingHom) hq).mpr
      ⟨1 - e, (PrimeSpectrum.isIdempotentElem_connectedComponentIdempotent _).one_sub, hker⟩
  have hunit : f (TauCeti.Bialgebra.augmentationPoint k C) =
      TauCeti.Bialgebra.augmentationPoint k G := by
    change PrimeSpectrum.comap q.toAlgHom.toRingHom
      (TauCeti.Bialgebra.augmentationPoint k C) = TauCeti.Bialgebra.augmentationPoint k G
    exact (AlgHom.comap_kernelPoint (_root_.Bialgebra.counitAlgHom k C) q.toAlgHom).trans
      (congrArg AlgHom.kernelPoint (BialgHom.counitAlgHom_comp q))
  have hdim := stalk_dimension_eq_of_openImmersion f (TauCeti.Bialgebra.augmentationPoint k C)
  rw [hunit, TauCeti.HopfAlgebra.ringKrullDim_augmentationStalk (k := k),
    TauCeti.HopfAlgebra.ringKrullDim_augmentationStalk (k := k)] at hdim
  exact hdim

/-- The Hopf ideal of the reduction is the vanishing ideal of the rational points. -/
abbrev reducedIdeal (D : HopfIdeal k G) : HopfIdeal k G :=
  vanishingIdeal (CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k))

theorem reducedIdeal_toIdeal (D : HopfIdeal k G) :
    (reducedIdeal G D).toIdeal = D.toIdeal.radical := by
  ext x
  rw [HopfIdeal.mem_toIdeal, reducedIdeal, HopfIdeal.mem_vanishingIdeal]
  rw [TauCeti.mem_radical_iff_forall_algHom_apply_eq_zero (k := k) (K := k)]
  constructor
  · intro hx g hg
    exact hx ⟨WithConv.toConv g, (CommHopfAlgCat.mem_quotientPointsSubgroup_iff
      G.obj D (CommAlgCat.of k k) (WithConv.toConv g)).mpr
      (fun y hy ↦ RingHom.mem_ker.mp (hg hy))⟩
  · intro hx g
    exact hx g.val.ofConv fun y hy ↦ RingHom.mem_ker.mpr
      ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff
        G.obj D (CommAlgCat.of k k) g.val).mp g.property y hy)

/-- The reduced identity component has the dimension of the whole quotient. -/
theorem reducedIdentityComponent_dimension (D : HopfIdeal k G) :
    ringKrullDim (G ⧸ (reducedIdeal G D).identityComponent.toIdeal) =
      ringKrullDim (G ⧸ D.toIdeal) := by
  let N := reducedIdeal G D
  let Q := FiniteTypeCommHopfAlgCat.quotient G N
  let e := (_root_.CommHopfAlgCat.ofIso N.identityComponentQuotientIso).toAlgEquiv.toRingEquiv
  calc
    ringKrullDim (G ⧸ N.identityComponent.toIdeal) =
        ringKrullDim (FiniteTypeCommHopfAlgCat.identityComponent Q) :=
      ringKrullDim_eq_of_ringEquiv e
    _ = ringKrullDim Q := identityComponent_dimension Q
    _ = ringKrullDim (G ⧸ D.toIdeal) := by
      change ringKrullDim (G ⧸ N.toIdeal) = _
      rw [reducedIdeal_toIdeal]
      exact quotient_radical_dimension D.toIdeal

/-- The whole subgroup's solvability descends to its reduced identity component. -/
theorem reducedIdentityComponent_isBorelCandidate (D : HopfIdeal k G)
    (hD : geometricallySolvablePointsCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient G.obj D)) :
    IsBorelCandidate k G (reducedIdeal G D).identityComponent := by
  let N := reducedIdeal G D
  have hDN : D ≤ N := (le_vanishingIdeal_iff _ D).mpr le_rfl
  letI : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G N) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_isAlgClosed_of_isReduced k _)
  have hDP := hDN.trans N.le_identityComponent
  exact (isBorelCandidate_iff k G _).mpr
    ⟨(smoothCommHopfAlgProperty_iff _).mpr N.smooth_identityComponent,
      N.geometricallyConnected_identityComponent,
      geometricallySolvablePointsCommHopfAlgProperty_of_surjective k
        (_root_.CommHopfAlgCat.quotientMapOfLe G.obj hDP)
        (_root_.CommHopfAlgCat.quotientMapOfLe_surjective G.obj hDP) hD⟩

/-- The dimension of a whole closed solvable subgroup is bounded by the dimension of the
retained Borel, even when the subgroup is disconnected or nonreduced. -/
theorem solvableSubgroup_dimension_le_borel {B D : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B)
    (hD : geometricallySolvablePointsCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient G.obj D)) :
    ringKrullDim (G ⧸ D.toIdeal) ≤ ringKrullDim (G ⧸ B.toIdeal) := by
  let P := (reducedIdeal G D).identityComponent
  obtain ⟨J, hJP, hJ⟩ := exists_minimal_isBorelCandidate_le G
    (reducedIdentityComponent_isBorelCandidate G D hD)
  have hJB : IsBorelOverAlgClosed k G J :=
    (isBorelOverAlgClosed_iff k G J).mpr ⟨inferInstance, hJ⟩
  obtain ⟨g, hg⟩ := isBorelOverAlgClosed_exists_conjugate_eq hJB hB
  let e := (TauCeti.HopfAlgebra.pointConjugationBialgEquiv g).toAlgEquiv.toRingEquiv
  have he : (J.conjugate g).toIdeal = J.toIdeal.comap (e : G →+* G) := by
    rw [HopfIdeal.conjugate, HopfIdeal.comapOfSurjective_toIdeal] <;> rfl
  have hdim : ringKrullDim (G ⧸ B.toIdeal) = ringKrullDim (G ⧸ J.toIdeal) := by
    rw [← hg, he]
    exact quotient_comap_equiv_dimension e J.toIdeal
  let f := _root_.CommHopfAlgCat.quotientMapOfLe G.obj hJP
  rw [← reducedIdentityComponent_dimension G D, hdim]
  exact ringKrullDim_le_of_surjective f.hom.toAlgHom.toRingHom
    (_root_.CommHopfAlgCat.quotientMapOfLe_surjective G.obj hJP)

end Hopf

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SolvableStabilizerDimension
