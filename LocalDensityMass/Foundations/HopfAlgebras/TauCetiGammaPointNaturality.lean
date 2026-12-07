import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPointsInitial

/-! Naturality for the same group morphism and Hopf pullback.
The RingHom comparison is constructed, not supplied as a compatibility input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.TauCetiGammaPointNaturality
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [CommRing k]
variable {N G : Over (NaiveOrthogonal.Base (A := k))}
variable [IsAffine N.left] [IsAffine G.left] [GrpObj N] [GrpObj G]
variable (j : N ⟶ G) [IsMonHom j]

/-- Constructed Hopf pullback with its RingHom and every point triangle. -/
def Natural : Prop :=
  let originalPullback := (NaiveOrthogonal.globalPullback j).toRingHom
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing N) := TauCetiGamma.hopfAlgebra N
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toAlgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toCoalgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  ∃ p : NaiveOrthogonal.globalRing G →ₐc[k] NaiveOrthogonal.globalRing N,
    p.toAlgHom.toRingHom = originalPullback ∧
    ∀ (B : Type u) [CommRing B] [Algebra k B]
      (ψ : WithConv (NaiveOrthogonal.globalRing N →ₐ[k] B)),
      InitialTauCetiGammaPoints.pointsMulEquiv G B
        (WithConv.toConv (ψ.ofConv.comp p.toAlgHom)) =
      InitialTauCetiGammaPoints.pointsMulEquiv N B ψ ≫ j

/-- Affine Gamma--Spec naturality identifies the whole Scheme maps. -/
theorem natural : Natural j := by
  let originalPullback := (NaiveOrthogonal.globalPullback j).toRingHom
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing N) := TauCetiGamma.hopfAlgebra N
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toAlgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toCoalgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  obtain ⟨p, hp⟩ := TauCetiGammaPullback.exists_originalPullback j
  refine ⟨p, hp, ?_⟩
  intro B _ _ ψ
  apply Over.OverMorphism.ext
  change (InitialTauCetiGammaPoints.pointsMulEquiv G B
      (WithConv.toConv (ψ.ofConv.comp p.toAlgHom))).left =
    (InitialTauCetiGammaPoints.pointsMulEquiv N B ψ).left ≫ j.left
  rw [InitialTauCetiGammaPoints.pointsMulEquiv_left,
    InitialTauCetiGammaPoints.pointsMulEquiv_left]
  have hparent : CommRingCat.ofHom p.toAlgHom.toRingHom = j.left.appTop := by
    rw [hp]
    rfl
  change Spec.map (CommRingCat.ofHom (ψ.ofConv.toRingHom.comp p.toAlgHom.toRingHom)) ≫
      G.left.isoSpec.inv =
    (Spec.map (CommRingCat.ofHom ψ.ofConv.toRingHom) ≫ N.left.isoSpec.inv) ≫ j.left
  have hcomp : CommRingCat.ofHom (ψ.ofConv.toRingHom.comp p.toAlgHom.toRingHom) =
      CommRingCat.ofHom p.toAlgHom.toRingHom ≫ CommRingCat.ofHom ψ.ofConv.toRingHom := rfl
  rw [hcomp, Spec.map_comp, Category.assoc, hparent, Scheme.isoSpec_inv_naturality,
    ← Category.assoc]

end LocalDensityMass.TauCetiGammaPointNaturality
