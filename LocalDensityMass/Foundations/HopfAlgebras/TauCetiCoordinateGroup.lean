import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPullbackInitial

/-! The coordinate dictionary, composed with the identity transport.
This retains the group object before installing the coordinate parents. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.TauCetiCoordinateGroup
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [CommRing k]
variable (G : Over (NaiveOrthogonal.Base (A := k))) [IsAffine G.left] [GrpObj G]

/-- The imported coordinate group is the same group. -/
def coordinateIso :
    let GG : Grp (Over (NaiveOrthogonal.Base (A := k))) := Grp.mk G
    letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
    (hopfSpec (CommRingCat.of k)).obj
      (.op (.of k (NaiveOrthogonal.globalRing G))) ≅ GG := by
  let GG : Grp (Over (NaiveOrthogonal.Base (A := k))) := Grp.mk G
  let e : G ≅ Over.mk G.hom := Over.isoMk (Iso.refl _) (by simp)
  let groupG : GrpObj (Over.mk G.hom) := GrpObj.ofIso e
  letI : GrpObj (Over.mk G.hom) := groupG
  let eG := TauCetiGammaPullback.transportIso GG e
  letI : G.left.Over (Spec (CommRingCat.of k)) := ⟨G.hom⟩
  letI : GrpObj (G.left.asOver (Spec (CommRingCat.of k))) := groupG
  exact TauCetiGammaPullback.coordinateIso (CommRingCat.of k) G.left ≪≫ eG.symm

/-- Its forward Scheme map is exactly the old Gamma--Spec inverse. -/
theorem coordinateIso_hom_left :
    letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
    (coordinateIso G).hom.hom.hom.left = G.left.isoSpec.inv := by
  change G.left.isoSpec.inv ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- Its inverse Scheme map is exactly the old Gamma--Spec forward map. -/
theorem coordinateIso_inv_left :
    letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
    (coordinateIso G).inv.hom.hom.left = G.left.isoSpec.hom := by
  change 𝟙 _ ≫ G.left.isoSpec.hom = _
  exact Category.id_comp _

end LocalDensityMass.TauCetiCoordinateGroup
