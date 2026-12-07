import LocalDensityMass.Foundations.HopfAlgebras.TauCetiCoinvariants
import LocalDensityMass.Foundations.HopfAlgebras.TauCetiCoordinateGroup
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroupFactor
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient

/-! The same invariant quotient receives its group comparison.
Compatibility is proved from the existing factor-group theorem, not supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.TauCetiInvariantGroupComparison
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
variable {N G : Over (NaiveOrthogonal.Base (A := k))}
  [GrpObj N] [GrpObj G] [IsAffine N.left] [IsAffine G.left]
variable (j : N ⟶ G) [IsMonHom j] [IsClosedImmersion j.left]
variable (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)),
  (GroupSchemeKernel.pointHom j X).range.Normal)

/-- Both quotient group triangles retain the same old projection. -/
def Comparison : Prop :=
  TauCetiCoinvariants.Comparison j ∧
  let originalIdeal := RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom
  let originalInvariants := RightInvariantAffine.invariants j
  letI : Algebra k originalInvariants := inferInstance
  let originalProjection := RightInvariantAffine.projection j
  letI : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  letI : IsMonHom originalProjection := RightInvariantAffine.projection_isMonHom j hN
  let QOld : Grp (Over (NaiveOrthogonal.Base (A := k))) := Grp.mk (RightInvariantAffine.object j)
  let pOld : Grp.mk G ⟶ QOld := Grp.homMk originalProjection
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  ∃ I : TauCeti.HopfIdeal k (NaiveOrthogonal.globalRing G),
    I.toIdeal = originalIdeal ∧ ∃ hn : I.IsNormal,
    ∃ e : originalInvariants ≃ₐ[k] I.coinvariants,
    ∃ E : (hopfSpec (CommRingCat.of k)).obj
        (.op (TauCeti.CommHopfAlgCat.coinvariants
          (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) hn)) ≅ QOld,
      E.hom.hom.hom.left = Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ∧
      E.inv.hom.hom.left = Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) ∧
      ((TauCetiCoordinateGroup.coordinateIso G).inv ≫
        (hopfSpec (CommRingCat.of k)).map
          (TauCeti.CommHopfAlgCat.coinvariantsι
          (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) hn).op) ≫ E.hom = pOld ∧
      pOld ≫ E.inv = (TauCetiCoordinateGroup.coordinateIso G).inv ≫
        (hopfSpec (CommRingCat.of k)).map
          (TauCeti.CommHopfAlgCat.coinvariantsι
          (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) hn).op

/-- The old invariant factor theorem constructs compatibility on the same witness. -/
theorem comparison : Comparison j hN := by
  have hComparison := TauCetiCoinvariants.comparison j hN
  refine ⟨hComparison, ?_⟩
  let originalIdeal := RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom
  let originalInvariants := RightInvariantAffine.invariants j
  letI : Algebra k originalInvariants := inferInstance
  let originalProjection := RightInvariantAffine.projection j
  letI : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  letI : IsMonHom originalProjection := RightInvariantAffine.projection_isMonHom j hN
  let QOld : Grp (Over (NaiveOrthogonal.Base (A := k))) := Grp.mk (RightInvariantAffine.object j)
  let pOld : Grp.mk G ⟶ QOld := Grp.homMk originalProjection
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  obtain ⟨I, hI, hn, e, hleft, hright, hforward, hbackward⟩ := hComparison.2
  let QNative := (hopfSpec (CommRingCat.of k)).obj
    (.op (TauCeti.CommHopfAlgCat.coinvariants
          (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) hn))
  let pNative : Grp.mk G ⟶ QNative :=
    (TauCetiCoordinateGroup.coordinateIso G).inv ≫
      (hopfSpec (CommRingCat.of k)).map
        (TauCeti.CommHopfAlgCat.coinvariantsι
          (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) hn).op
  letI : GrpObj QNative.X := QNative.grp
  letI : GrpObj QOld.X := QOld.grp
  letI : IsAffine QNative.X.left := by
    exact inferInstanceAs (IsAffine (Spec _))
  let eOver : QNative.X ≅ QOld.X :=
    (algSpec (CommRingCat.of k)).mapIso (CommAlgCat.isoMk e).op
  have htriangle : originalProjection ≫ eOver.inv = pNative.hom.hom := by
    apply Over.OverMorphism.ext
    change originalProjection.left ≫
      Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) =
      (TauCetiCoordinateGroup.coordinateIso G).inv.hom.hom.left ≫
        Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)
    rw [TauCetiCoordinateGroup.coordinateIso_inv_left]
    exact hbackward
  letI : IsMonHom pNative.hom.hom := pNative.hom.isMonHom_hom
  letI : IsMonHom eOver.inv :=
    RightInvariantAffine.scheme_factor_isMonHom j hN pNative.hom.hom eOver.inv htriangle
  letI : IsMonHom eOver.symm.hom := by
    change IsMonHom eOver.inv
    infer_instance
  let E : QNative ≅ QOld := (Grp.mkIso' eOver.symm).symm
  have hE : pOld ≫ E.inv = pNative := by
    apply (Grp.forget _).map_injective
    change originalProjection ≫ eOver.inv = pNative.hom.hom
    exact htriangle
  refine ⟨I, hI, hn, e, E, ?_, ?_, ?_, hE⟩
  · rfl
  · rfl
  · change pNative ≫ E.hom = pOld
    rw [← hE, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end LocalDensityMass.TauCetiInvariantGroupComparison
