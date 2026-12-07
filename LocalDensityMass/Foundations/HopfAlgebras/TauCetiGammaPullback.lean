import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGamma

/-! Pullback comparison for the fully faithful Hopf spectrum functor.
The bundled base carries the scalar structure on the global
sections. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace LocalDensityMass.TauCetiGammaPullback
attribute [local instance] Over.cartesianMonoidalCategory
universe u

variable (R : CommRingCat.{u}) (G : Scheme.{u})
variable [G.Over (Spec R)] [GrpObj (G.asOver (Spec R))] [IsAffine G]

/-- The imported Gamma structure, with the bundled base retained explicitly. -/
@[instance_reducible] def nativeHopf : HopfAlgebra R Γ(G, ⊤) := by
  letI : GrpObj (Over.mk (G ↘ Spec R)) :=
    inferInstanceAs (GrpObj (G.asOver (Spec R)))
  exact TauCeti.hopfAlgebraGamma (G ↘ Spec R)

/-- The existing Gamma Hopf structure recovers the group under Spec. -/
def coordinateIso :
    letI : HopfAlgebra R Γ(G, ⊤) := nativeHopf R G
    (hopfSpec R).obj (.op (.of R Γ(G, ⊤))) ≅ Grp.mk (G.asOver (Spec R)) := by
  letI : HopfAlgebra R Γ(G, ⊤) := nativeHopf R G
  let A : CommAlgCat R := .of R Γ(G, ⊤)
  let e : G.asOver (Spec R) ≅ (algSpec R).obj (.op A) :=
    G.isoSpec.asOver (Spec R)
  letI : GrpObj ((algSpec R).obj (.op A)) := GrpObj.ofIso e
  letI : GrpObj (Opposite.op A) := algSpec.fullyFaithful.grpObj _
  change (algSpec R).mapGrp.obj (Grp.mk (Opposite.op A)) ≅ Grp.mk (G.asOver (Spec R))
  refine Grp.mkIso e.symm ?_ ?_
  · change (Functor.LaxMonoidal.ε (algSpec R) ≫
      (algSpec R).map (algSpec.fullyFaithful.preimage
        (Functor.OplaxMonoidal.η (algSpec R) ≫ (η ≫ e.hom)))) ≫ e.inv = η
    simp
  · change (Functor.LaxMonoidal.μ (algSpec R) (Opposite.op A) (Opposite.op A) ≫
      (algSpec R).map (algSpec.fullyFaithful.preimage
        (Functor.OplaxMonoidal.δ (algSpec R) (Opposite.op A) (Opposite.op A) ≫
          MonoidalCategory.tensorHom e.inv e.inv ≫ μ ≫ e.hom))) ≫ e.inv =
        MonoidalCategory.tensorHom e.inv e.inv ≫ μ
    simp

/-- The forward group comparison retains the Gamma--Spec inverse. -/
theorem coordinateIso_hom_left :
    letI : HopfAlgebra R Γ(G, ⊤) := nativeHopf R G
    (coordinateIso R G).hom.hom.hom.left = G.isoSpec.inv := by
  rfl

variable {G} {H : Scheme.{u}}
variable [H.Over (Spec R)] [GrpObj (H.asOver (Spec R))] [IsAffine H]
variable (f : G ⟶ H) [f.IsOver (Spec R)] [IsMonHom (f.asOver (Spec R))]

/-- Pullback of the group morphism, using the existing full Hopf dictionary. -/
def pullback :
    letI : HopfAlgebra R Γ(G, ⊤) := nativeHopf R G
    letI : HopfAlgebra R Γ(H, ⊤) := nativeHopf R H
    letI : Algebra R Γ(G, ⊤) := (nativeHopf R G).toBialgebra.toAlgebra
    letI : Algebra R Γ(H, ⊤) := (nativeHopf R H).toBialgebra.toAlgebra
    letI : Coalgebra R Γ(G, ⊤) := (nativeHopf R G).toBialgebra.toCoalgebra
    letI : Coalgebra R Γ(H, ⊤) := (nativeHopf R H).toBialgebra.toCoalgebra
    Γ(H, ⊤) →ₐc[R] Γ(G, ⊤) := by
  letI : HopfAlgebra R Γ(G, ⊤) := nativeHopf R G
  letI : HopfAlgebra R Γ(H, ⊤) := nativeHopf R H
  letI : Algebra R Γ(G, ⊤) := (nativeHopf R G).toBialgebra.toAlgebra
  letI : Algebra R Γ(H, ⊤) := (nativeHopf R H).toBialgebra.toAlgebra
  letI : Coalgebra R Γ(G, ⊤) := (nativeHopf R G).toBialgebra.toCoalgebra
  letI : Coalgebra R Γ(H, ⊤) := (nativeHopf R H).toBialgebra.toCoalgebra
  exact (hopfSpec.fullyFaithful.preimage
    ((coordinateIso R G).hom ≫ Grp.homMk (f.asOver (Spec R)) ≫
      (coordinateIso R H).inv)).unop.hom

/-- Its underlying ring map is the global-section pullback. -/
theorem pullback_ringHom :
    letI : HopfAlgebra R Γ(G, ⊤) := nativeHopf R G
    letI : HopfAlgebra R Γ(H, ⊤) := nativeHopf R H
    letI : Algebra R Γ(G, ⊤) := (nativeHopf R G).toBialgebra.toAlgebra
    letI : Algebra R Γ(H, ⊤) := (nativeHopf R H).toBialgebra.toAlgebra
    letI : Coalgebra R Γ(G, ⊤) := (nativeHopf R G).toBialgebra.toCoalgebra
    letI : Coalgebra R Γ(H, ⊤) := (nativeHopf R H).toBialgebra.toCoalgebra
    (pullback R f).toAlgHom.toRingHom = f.appTop.hom := by
  letI : HopfAlgebra R Γ(G, ⊤) := nativeHopf R G
  letI : HopfAlgebra R Γ(H, ⊤) := nativeHopf R H
  letI : Algebra R Γ(G, ⊤) := (nativeHopf R G).toBialgebra.toAlgebra
  letI : Algebra R Γ(H, ⊤) := (nativeHopf R H).toBialgebra.toAlgebra
  letI : Coalgebra R Γ(G, ⊤) := (nativeHopf R G).toBialgebra.toCoalgebra
  letI : Coalgebra R Γ(H, ⊤) := (nativeHopf R H).toBialgebra.toCoalgebra
  have h := hopfSpec.fullyFaithful.map_preimage
    ((coordinateIso R G).hom ≫ Grp.homMk (f.asOver (Spec R)) ≫
      (coordinateIso R H).inv)
  have hs := congrArg (fun t => t.hom.hom.left) h
  have hr : CommRingCat.ofHom (pullback R f).toAlgHom.toRingHom = f.appTop := by
    apply Spec.map_injective
    change Spec.map (CommRingCat.ofHom (pullback R f).toAlgHom.toRingHom) =
      G.isoSpec.inv ≫ f ≫ H.isoSpec.hom at hs
    rw [← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc] at hs
    exact hs
  exact congrArg (fun t : Γ(H, ⊤) ⟶ Γ(G, ⊤) => t.hom) hr

end LocalDensityMass.TauCetiGammaPullback
