import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPoints
import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPullbackInitial

/-! Over point candidate. The group is captured before
identity transport, and the old coefficient map before scalar parents. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.InitialTauCetiGammaPoints
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [CommRing k]
variable (G : Over (NaiveOrthogonal.Base (A := k))) [IsAffine G.left] [GrpObj G]
variable (B : Type u) [CommRing B] [Algebra k B]

/-- Direct points on same Over group. No compatibility input. -/
def pointsMulEquiv :
    letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
    letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
      (TauCetiGamma.hopfAlgebra G).toBialgebra
    letI : Algebra k (NaiveOrthogonal.globalRing G) :=
      (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
    letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
      (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
    WithConv (NaiveOrthogonal.globalRing G →ₐ[k] B) ≃*
      (AffineEtaleReduction.affine (A := k) B ⟶ G) := by
  let GG : Grp (Over (NaiveOrthogonal.Base (A := k))) := Grp.mk G
  let e : G ≅ Over.mk G.hom := Over.isoMk (Iso.refl _) (by simp)
  let groupG : GrpObj (Over.mk G.hom) := GrpObj.ofIso e
  letI : GrpObj (Over.mk G.hom) := groupG
  let eG := TauCetiGammaPullback.transportIso GG e
  letI : G.left.Over (Spec (CommRingCat.of k)) := ⟨G.hom⟩
  letI : GrpObj (G.left.asOver (Spec (CommRingCat.of k))) := groupG
  let E : Over.mk G.hom ≅ G := (Grp.forget _).mapIso eG.symm
  exact (TauCetiGammaPoints.pointsMulEquiv (CommRingCat.of k) G.left B).trans
    (@CategoryTheory.Hom.mulEquivCongrRight
      (Over (NaiveOrthogonal.Base (A := k))) _ _ (Over.mk G.hom) G
      groupG.toMonObj GG.grp.toMonObj E
      eG.inv.hom.isMonHom_hom (AffineEtaleReduction.affine (A := k) B))

/-- The whole Scheme point is Spec of the receiving map. -/
theorem pointsMulEquiv_left :
    letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
    letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
      (TauCetiGamma.hopfAlgebra G).toBialgebra
    letI : Algebra k (NaiveOrthogonal.globalRing G) :=
      (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
    letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
      (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
    ∀ p : WithConv (NaiveOrthogonal.globalRing G →ₐ[k] B),
      (pointsMulEquiv G B p).left =
        Spec.map (CommRingCat.ofHom p.ofConv.toRingHom) ≫ G.left.isoSpec.inv := by
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  intro p
  change (Spec.map (CommRingCat.ofHom p.ofConv.toRingHom) ≫ G.left.isoSpec.inv) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- Old evaluation is captured BEFORE the scalar parent is installed. -/
def Points : Prop :=
  let oldCoordinates : (AffineEtaleReduction.affine (A := k) B ⟶ G) →
      (NaiveOrthogonal.globalRing G →+* B) := fun p =>
    (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
      (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  ∃ E : WithConv (NaiveOrthogonal.globalRing G →ₐ[k] B) ≃*
      (AffineEtaleReduction.affine (A := k) B ⟶ G),
    ∀ p, oldCoordinates (E p) = p.ofConv.toRingHom

/-- Canonical point evaluation retains every receiving-algebra coefficient. -/
theorem coefficients :
  let oldCoordinates : (AffineEtaleReduction.affine (A := k) B ⟶ G) →
      (NaiveOrthogonal.globalRing G →+* B) := fun p =>
    (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
      (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  ∀ p : WithConv (NaiveOrthogonal.globalRing G →ₐ[k] B),
    oldCoordinates (pointsMulEquiv G B p) = p.ofConv.toRingHom := by
  let oldCoordinates : (AffineEtaleReduction.affine (A := k) B ⟶ G) →
      (NaiveOrthogonal.globalRing G →+* B) := fun p =>
    (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
      (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom
  have oldCoordinates_spec (p : AffineEtaleReduction.affine (A := k) B ⟶ G) :
      Spec.map (CommRingCat.ofHom (oldCoordinates p)) = p.left ≫ G.left.isoSpec.hom := by
    exact congrArg (fun f => f.left)
      (AffineEtaleReduction.affineMap_coordinates (NaiveOrthogonal.globalRing G)
        (p ≫ (ComponentAffine.globalIso G).hom))
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  change ∀ p : WithConv (NaiveOrthogonal.globalRing G →ₐ[k] B),
    oldCoordinates (pointsMulEquiv G B p) = p.ofConv.toRingHom
  intro p
  have h : CommRingCat.ofHom (oldCoordinates (pointsMulEquiv G B p)) =
      CommRingCat.ofHom p.ofConv.toRingHom := by
    apply Spec.map_injective
    rw [oldCoordinates_spec]
    have hp := congrArg
      (fun f : Spec (CommRingCat.of B) ⟶ G.left => f ≫ G.left.isoSpec.hom)
      (pointsMulEquiv_left G B p)
    exact hp.trans (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact congrArg (fun f => f.hom) h

/-- The old existential point output uses the same canonical equivalence. -/
theorem points : Points G B := by
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  exact ⟨pointsMulEquiv G B, coefficients G B⟩

end LocalDensityMass.InitialTauCetiGammaPoints
