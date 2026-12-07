import LocalDensityMass.Foundations.HopfAlgebras.TauCetiExactness

/-! The subgroup itself represents the whole kernel.
Equality of entire Hopf ideals transports the existing coordinate quotient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.TauCetiSubgroupKernel
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
variable {N G : Over (NaiveOrthogonal.Base (A := k))}
  [GrpObj N] [GrpObj G] [IsAffine N.left] [IsAffine G.left] [Smooth G.hom]
variable (j : N ⟶ G) [IsMonHom j] [IsClosedImmersion j.left]
variable (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)),
  (GroupSchemeKernel.pointHom j X).range.Normal)

/-- Both inclusion equations identify the entire subgroup. -/
def Comparison : Prop :=
  TauCetiExactness.Exact j hN ∧
  let originalIdeal := RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom
  let NN := Grp.mk N
  let GG := Grp.mk G
  let jj : NN ⟶ GG := Grp.homMk j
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
  ∃ I : TauCeti.HopfIdeal k (NaiveOrthogonal.globalRing G),
    I.toIdeal = originalIdeal ∧ ∃ hn : I.IsNormal,
    let φ := TauCeti.CommHopfAlgCat.coinvariantsι
      (H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)) hn
    TauCeti.CommHopfAlgCat.kernelHopfIdeal φ = I ∧
    ∃ α : NN ≅ TauCeti.CommHopfAlgCat.kernelSpec φ,
      α.hom ≫ (TauCeti.CommHopfAlgCat.kernelSpecι φ ≫
        (TauCetiCoordinateGroup.coordinateIso G).hom) = jj ∧
      α.inv ≫ jj = TauCeti.CommHopfAlgCat.kernelSpecι φ ≫
        (TauCetiCoordinateGroup.coordinateIso G).hom

/-- Use the ordinary quotient equivalence, fixed Exactness and fixed equality transport. -/
theorem comparison : Comparison j hN := by
  have hExact := TauCetiExactness.exactness j hN
  have hWhole := TauCetiHopfIdeal.wholeKernel j
  let originalIdeal := RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom
  let originalPullback := (NaiveOrthogonal.globalPullback j).toRingHom
  let NN := Grp.mk N
  let GG := Grp.mk G
  let jj : NN ⟶ GG := Grp.homMk j
  refine ⟨hExact, ?_⟩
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
  obtain ⟨I, hI, hn, hkernel⟩ := hExact.2
  obtain ⟨p, hsurj, hp, hI0, e, he, hei⟩ := hWhole
  let H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)
  let I0 := TauCeti.HopfIdeal.kerOfSurjective p hsurj
  let φ := TauCeti.CommHopfAlgCat.coinvariantsι (H := H) hn
  have hIdeals : I0 = I := by
    apply TauCeti.HopfIdeal.ext
    intro a
    change a ∈ I0.toIdeal ↔ a ∈ I.toIdeal
    rw [hI0, hI]
  have htransport : I0 = TauCeti.CommHopfAlgCat.kernelHopfIdeal φ :=
    hIdeals.trans hkernel.symm
  let t := eqToIso (congrArg (TauCeti.CommHopfAlgCat.quotientSpec H) htransport)
  let E := (hopfSpec (CommRingCat.of k)).mapIso (CommHopfAlgCat.isoMk e).op
  let γN := TauCetiCoordinateGroup.coordinateIso N
  let γG := TauCetiCoordinateGroup.coordinateIso G
  let α : NN ≅ TauCeti.CommHopfAlgCat.kernelSpec φ := γN.symm ≪≫ E ≪≫ t
  have ht : t.hom ≫ TauCeti.CommHopfAlgCat.kernelSpecι φ =
      TauCeti.CommHopfAlgCat.quotientSpecι H I0 :=
    TauCeti.CommHopfAlgCat.eqToHom_comp_quotientSpecι H htransport
  have hcat : CommHopfAlgCat.mkQuotient H I0 ≫
      CommHopfAlgCat.ofHom e.toBialgHom = CommHopfAlgCat.ofHom p := by
    apply CommHopfAlgCat.hom_ext
    exact he
  have hquotient : E.hom ≫ TauCeti.CommHopfAlgCat.quotientSpecι H I0 =
      (hopfSpec (CommRingCat.of k)).map (CommHopfAlgCat.ofHom p).op := by
    change (hopfSpec (CommRingCat.of k)).map (CommHopfAlgCat.ofHom e.toBialgHom).op ≫
      TauCeti.CommHopfAlgCat.quotientSpecι H I0 = _
    calc
      _ = (hopfSpec (CommRingCat.of k)).map
          (CommHopfAlgCat.mkQuotient H I0 ≫ CommHopfAlgCat.ofHom e.toBialgHom).op :=
        TauCeti.CommHopfAlgCat.hopfSpec_map_comp_quotientSpecι
          (H := H) (K := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing N)) I0
          (CommHopfAlgCat.ofHom e.toBialgHom)
      _ = _ := by rw [hcat]
  have hcoordinates : (hopfSpec (CommRingCat.of k)).map
      (CommHopfAlgCat.ofHom p).op ≫ γG.hom = γN.hom ≫ jj := by
    apply (Grp.forget _).map_injective
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom p.toAlgHom.toRingHom) ≫
      γG.hom.hom.hom.left = γN.hom.hom.hom.left ≫ j.left
    rw [TauCetiCoordinateGroup.coordinateIso_hom_left,
      TauCetiCoordinateGroup.coordinateIso_hom_left]
    have hparent : CommRingCat.ofHom p.toAlgHom.toRingHom = j.left.appTop := by
      rw [hp]
      rfl
    rw [hparent, Scheme.isoSpec_inv_naturality]
    rfl
  have hforward : α.hom ≫ (TauCeti.CommHopfAlgCat.kernelSpecι φ ≫ γG.hom) = jj := by
    calc
      α.hom ≫ (TauCeti.CommHopfAlgCat.kernelSpecι φ ≫ γG.hom) =
          γN.inv ≫ E.hom ≫ (t.hom ≫ TauCeti.CommHopfAlgCat.kernelSpecι φ) ≫ γG.hom := by
        simp only [α, Iso.trans_hom, Iso.symm_hom, Category.assoc]
      _ = γN.inv ≫ E.hom ≫ TauCeti.CommHopfAlgCat.quotientSpecι H I0 ≫ γG.hom := by rw [ht]
      _ = γN.inv ≫ (E.hom ≫ TauCeti.CommHopfAlgCat.quotientSpecι H I0) ≫ γG.hom := by
        simp only [Category.assoc]
      _ = γN.inv ≫ (hopfSpec (CommRingCat.of k)).map
          (CommHopfAlgCat.ofHom p).op ≫ γG.hom := by rw [hquotient]
      _ = γN.inv ≫ (γN.hom ≫ jj) := by rw [hcoordinates]
      _ = jj := by simp only [Iso.inv_hom_id_assoc]
  refine ⟨I, hI, hn, hkernel, α, hforward, ?_⟩
  change α.inv ≫ jj = TauCeti.CommHopfAlgCat.kernelSpecι φ ≫ γG.hom
  rw [← hforward, Iso.inv_hom_id_assoc]

end LocalDensityMass.TauCetiSubgroupKernel
