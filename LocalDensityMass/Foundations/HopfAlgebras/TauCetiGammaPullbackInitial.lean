import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPullback
import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGamma

/-! The Over formulation is separately from the dictionary
core. It retains the exact imported structures and globalPullback. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.TauCetiGammaPullback
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [CommRing k]
variable {X Y : Over (NaiveOrthogonal.Base (A := k))}
variable [IsAffine X.left] [IsAffine Y.left] [GrpObj X] [GrpObj Y]

/-- Package the existing identity-transport dictionary before its objects can
become definitionally equal in the formulation. -/
def transportIso (G : Grp (Over (NaiveOrthogonal.Base (A := k))))
    {Z : Over (NaiveOrthogonal.Base (A := k))} (e : G.X ≅ Z) :
    letI : GrpObj Z := GrpObj.ofIso e
    G ≅ Grp.mk Z := by
  letI : GrpObj Z := GrpObj.ofIso e
  letI : IsMonHom e.hom := isMonHom_ofIso e
  exact Grp.mkIso' e

/-- The same pullback has an imported Hopf-map structure.
No coalgebra or Hopf compatibility certificate is requested. -/
theorem exists_originalPullback (j : X ⟶ Y) [IsMonHom j] :
    let oldPullback := (NaiveOrthogonal.globalPullback j).toRingHom
    letI : HopfAlgebra k (NaiveOrthogonal.globalRing X) := TauCetiGamma.hopfAlgebra X
    letI : HopfAlgebra k (NaiveOrthogonal.globalRing Y) := TauCetiGamma.hopfAlgebra Y
    letI : Algebra k (NaiveOrthogonal.globalRing X) :=
      (TauCetiGamma.hopfAlgebra X).toBialgebra.toAlgebra
    letI : Algebra k (NaiveOrthogonal.globalRing Y) :=
      (TauCetiGamma.hopfAlgebra Y).toBialgebra.toAlgebra
    letI : Coalgebra k (NaiveOrthogonal.globalRing X) :=
      (TauCetiGamma.hopfAlgebra X).toBialgebra.toCoalgebra
    letI : Coalgebra k (NaiveOrthogonal.globalRing Y) :=
      (TauCetiGamma.hopfAlgebra Y).toBialgebra.toCoalgebra
    ∃ p : NaiveOrthogonal.globalRing Y →ₐc[k] NaiveOrthogonal.globalRing X,
      p.toAlgHom.toRingHom = oldPullback := by
  let GX : Grp (Over (NaiveOrthogonal.Base (A := k))) := Grp.mk X
  let GY : Grp (Over (NaiveOrthogonal.Base (A := k))) := Grp.mk Y
  let jf : GX ⟶ GY := Grp.homMk j
  let eX : X ≅ Over.mk X.hom := Over.isoMk (Iso.refl _) (by simp)
  let eY : Y ≅ Over.mk Y.hom := Over.isoMk (Iso.refl _) (by simp)
  let groupX : GrpObj (Over.mk X.hom) := GrpObj.ofIso eX
  let groupY : GrpObj (Over.mk Y.hom) := GrpObj.ofIso eY
  letI : GrpObj (Over.mk X.hom) := groupX
  letI : GrpObj (Over.mk Y.hom) := groupY
  let eGX : GX ≅ Grp.mk (Over.mk X.hom) :=
    transportIso GX eX
  let eGY : GY ≅ Grp.mk (Over.mk Y.hom) :=
    transportIso GY eY
  let jf' := eGX.inv ≫ jf ≫ eGY.hom
  letI : X.left.Over (Spec (CommRingCat.of k)) := ⟨X.hom⟩
  letI : Y.left.Over (Spec (CommRingCat.of k)) := ⟨Y.hom⟩
  letI : GrpObj (X.left.asOver (Spec (CommRingCat.of k))) := groupX
  letI : GrpObj (Y.left.asOver (Spec (CommRingCat.of k))) := groupY
  letI : j.left.IsOver (Spec (CommRingCat.of k)) := ⟨Over.w j⟩
  letI : IsMonHom (j.left.asOver (Spec (CommRingCat.of k))) := by
    have h : jf'.hom.hom = j.left.asOver (Spec (CommRingCat.of k)) := by
      apply Over.OverMorphism.ext
      simp [jf', eGX, eGY, transportIso, jf, eX, eY]
      exact Category.comp_id _
    rw [← h]
    exact jf'.hom.isMonHom_hom
  exact ⟨pullback (CommRingCat.of k) j.left, pullback_ringHom (CommRingCat.of k) j.left⟩

end LocalDensityMass.TauCetiGammaPullback
