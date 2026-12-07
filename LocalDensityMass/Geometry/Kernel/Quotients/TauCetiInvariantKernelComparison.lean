import LocalDensityMass.Foundations.HopfAlgebras.TauCetiInvariantGroupComparison
import LocalDensityMass.Geometry.Kernel.SchemeKernel.TauCetiKernel

/-! The imported whole kernel compares to the same invariant-projection kernel.
This does not yet identify the imported augmentation-extension ideal with the subgroup ideal. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.TauCetiInvariantKernelComparison
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
variable {N G : Over (NaiveOrthogonal.Base (A := k))}
  [GrpObj N] [GrpObj G] [IsAffine N.left] [IsAffine G.left]
variable (j : N ⟶ G) [IsMonHom j] [IsClosedImmersion j.left]
variable (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)),
  (GroupSchemeKernel.pointHom j X).range.Normal)

/-- Both ambient-inclusion group triangles retain the same whole kernel. -/
def Comparison : Prop :=
  TauCetiInvariantGroupComparison.Comparison j hN ∧
  let originalIdeal := RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom
  let originalProjection := RightInvariantAffine.projection j
  letI : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  letI : IsMonHom originalProjection := RightInvariantAffine.projection_isMonHom j hN
  let QOld : Grp (Over (NaiveOrthogonal.Base (A := k))) := Grp.mk (RightInvariantAffine.object j)
  let pOld : Grp.mk G ⟶ QOld := Grp.homMk originalProjection
  letI : GrpObj (GroupSchemeKernel.object originalProjection) :=
    GroupSchemeKernel.groupObject originalProjection
  letI : IsMonHom (GroupSchemeKernel.inclusion originalProjection) :=
    GroupSchemeKernel.inclusion_isMonHom originalProjection
  let KOld : Grp (Over (NaiveOrthogonal.Base (A := k))) :=
    Grp.mk (GroupSchemeKernel.object originalProjection)
  let iOld : KOld ⟶ Grp.mk G := Grp.homMk (GroupSchemeKernel.inclusion originalProjection)
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  ∃ I : TauCeti.HopfIdeal k (NaiveOrthogonal.globalRing G),
    I.toIdeal = originalIdeal ∧ ∃ hn : I.IsNormal,
    ∃ β : TauCeti.CommHopfAlgCat.kernelSpec
        (TauCeti.CommHopfAlgCat.coinvariantsι
          (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) hn) ≅ KOld,
      β.hom ≫ iOld = TauCeti.CommHopfAlgCat.kernelSpecι
        (TauCeti.CommHopfAlgCat.coinvariantsι
          (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) hn) ≫
          (TauCetiCoordinateGroup.coordinateIso G).hom ∧
      β.inv ≫ (TauCeti.CommHopfAlgCat.kernelSpecι
        (TauCeti.CommHopfAlgCat.coinvariantsι
          (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) hn) ≫
          (TauCetiCoordinateGroup.coordinateIso G).hom) = iOld

/-- Existing whole kernel squares and pullback uniqueness construct both directions. -/
theorem comparison : Comparison j hN := by
  have hGroup := TauCetiInvariantGroupComparison.comparison j hN
  refine ⟨hGroup, ?_⟩
  let originalIdeal := RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom
  let originalProjection := RightInvariantAffine.projection j
  letI : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  letI : IsMonHom originalProjection := RightInvariantAffine.projection_isMonHom j hN
  let QOld : Grp (Over (NaiveOrthogonal.Base (A := k))) := Grp.mk (RightInvariantAffine.object j)
  let pOld : Grp.mk G ⟶ QOld := Grp.homMk originalProjection
  letI : GrpObj (GroupSchemeKernel.object originalProjection) :=
    GroupSchemeKernel.groupObject originalProjection
  letI : IsMonHom (GroupSchemeKernel.inclusion originalProjection) :=
    GroupSchemeKernel.inclusion_isMonHom originalProjection
  let KOld : Grp (Over (NaiveOrthogonal.Base (A := k))) :=
    Grp.mk (GroupSchemeKernel.object originalProjection)
  let iOld : KOld ⟶ Grp.mk G := Grp.homMk (GroupSchemeKernel.inclusion originalProjection)
  have hOriginal := TauCetiKernel.isPullback originalProjection
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  obtain ⟨I, hI, hn, e, E, he, hi, hp, hpi⟩ := hGroup.2
  let φ := TauCeti.CommHopfAlgCat.coinvariantsι
          (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) hn
  let γ := TauCetiCoordinateGroup.coordinateIso G
  have hprojection : (hopfSpec (CommRingCat.of k)).map φ.op ≫ E.hom = γ.hom ≫ pOld := by
    have h := congrArg (fun f : Grp.mk G ⟶ QOld => γ.hom ≫ f) hp
    change γ.hom ≫ γ.inv ≫ (hopfSpec (CommRingCat.of k)).map φ.op ≫ E.hom =
      γ.hom ≫ pOld at h
    simpa only [Iso.hom_inv_id_assoc] using h
  have hNative : IsPullback
      (TauCeti.CommHopfAlgCat.kernelSpecι φ ≫ γ.hom)
      (0 : TauCeti.CommHopfAlgCat.kernelSpec φ ⟶ Grp.trivial (Over (NaiveOrthogonal.Base (A := k))))
      pOld (0 : Grp.trivial (Over (NaiveOrthogonal.Base (A := k))) ⟶ QOld) := by
    exact (TauCeti.CommHopfAlgCat.isPullback_kernelSpec φ).of_iso
      (Iso.refl _) γ (Iso.refl _) E (by simp) (by simp) hprojection (by simp)
  let β := hNative.isoIsPullback _ _ hOriginal
  exact ⟨I, hI, hn, β,
    IsPullback.isoIsPullback_hom_fst _ _ hNative hOriginal,
    IsPullback.isoIsPullback_inv_fst _ _ hNative hOriginal⟩

end LocalDensityMass.TauCetiInvariantKernelComparison
