import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPullback

/-! Candidate point comparison for the Gamma Hopf structure. This
composes the existing Spec point equivalence with the coordinate group
isomorphism. The Over scalar/evaluation comparison is a separate step. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace LocalDensityMass.TauCetiGammaPoints
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable (R : CommRingCat.{u}) (G : Scheme.{u})
variable [G.Over (Spec R)] [GrpObj (G.asOver (Spec R))] [IsAffine G]
variable (B : Type u) [CommRing B] [Algebra R B]

/-- Convolution points recover the same scheme group. -/
def pointsMulEquiv :
    letI : HopfAlgebra R Γ(G, ⊤) := TauCetiGammaPullback.nativeHopf R G
    letI : Bialgebra R Γ(G, ⊤) :=
      (TauCetiGammaPullback.nativeHopf R G).toBialgebra
    letI : Algebra R Γ(G, ⊤) :=
      (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toAlgebra
    letI : Coalgebra R Γ(G, ⊤) :=
      (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toCoalgebra
    WithConv (Γ(G, ⊤) →ₐ[R] B) ≃*
      ((Spec (CommRingCat.of B)).asOver (Spec R) ⟶ G.asOver (Spec R)) := by
  letI : HopfAlgebra R Γ(G, ⊤) := TauCetiGammaPullback.nativeHopf R G
  letI : Bialgebra R Γ(G, ⊤) :=
    (TauCetiGammaPullback.nativeHopf R G).toBialgebra
  letI : Algebra R Γ(G, ⊤) :=
    (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toAlgebra
  letI : Coalgebra R Γ(G, ⊤) :=
    (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toCoalgebra
  let e := TauCetiGammaPullback.coordinateIso R G
  let s := Spec.mapMulEquiv (R := R) (S := Γ(G, ⊤)) (T := B)
  refine
    { toFun := fun p => s p ≫ e.hom.hom.hom
      invFun := fun p => s.symm (p ≫ e.inv.hom.hom)
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · intro p
    apply s.injective
    simp only [MulEquiv.apply_symm_apply, Category.assoc]
    change s p ≫ (e.hom ≫ e.inv).hom.hom = s p
    rw [Iso.hom_inv_id]
    exact Category.comp_id _
  · intro p
    simp only [MulEquiv.apply_symm_apply, Category.assoc]
    change p ≫ (e.inv ≫ e.hom).hom.hom = p
    rw [Iso.inv_hom_id]
    exact Category.comp_id _
  · intro p q
    rw [map_mul]
    exact @MonObj.mul_comp _ _ _ _ _ _ _ _
      (s p) (s q) e.hom.hom.hom e.hom.hom.isMonHom_hom

/-- The point comparison has the literal Gamma--Spec inverse as its last map. -/
theorem pointsMulEquiv_left :
    letI : HopfAlgebra R Γ(G, ⊤) := TauCetiGammaPullback.nativeHopf R G
    letI : Bialgebra R Γ(G, ⊤) :=
      (TauCetiGammaPullback.nativeHopf R G).toBialgebra
    letI : Algebra R Γ(G, ⊤) :=
      (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toAlgebra
    letI : Coalgebra R Γ(G, ⊤) :=
      (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toCoalgebra
    ∀ p : WithConv (Γ(G, ⊤) →ₐ[R] B),
      (pointsMulEquiv R G B p).left =
        Spec.map (CommRingCat.ofHom p.ofConv.toRingHom) ≫ G.isoSpec.inv := by
  letI : HopfAlgebra R Γ(G, ⊤) := TauCetiGammaPullback.nativeHopf R G
  letI : Bialgebra R Γ(G, ⊤) :=
    (TauCetiGammaPullback.nativeHopf R G).toBialgebra
  letI : Algebra R Γ(G, ⊤) :=
    (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toAlgebra
  letI : Coalgebra R Γ(G, ⊤) :=
    (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toCoalgebra
  intro p
  rfl

/-- The full receiving-algebra map is retained before the Over binding. -/
theorem pointsMulEquiv_coordinates :
    letI : HopfAlgebra R Γ(G, ⊤) := TauCetiGammaPullback.nativeHopf R G
    letI : Bialgebra R Γ(G, ⊤) :=
      (TauCetiGammaPullback.nativeHopf R G).toBialgebra
    letI : Algebra R Γ(G, ⊤) :=
      (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toAlgebra
    letI : Coalgebra R Γ(G, ⊤) :=
      (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toCoalgebra
    ∀ p : WithConv (Γ(G, ⊤) →ₐ[R] B),
      (pointsMulEquiv R G B p).left ≫ G.isoSpec.hom =
        Spec.map (CommRingCat.ofHom p.ofConv.toRingHom) := by
  letI : HopfAlgebra R Γ(G, ⊤) := TauCetiGammaPullback.nativeHopf R G
  letI : Bialgebra R Γ(G, ⊤) :=
    (TauCetiGammaPullback.nativeHopf R G).toBialgebra
  letI : Algebra R Γ(G, ⊤) :=
    (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toAlgebra
  letI : Coalgebra R Γ(G, ⊤) :=
    (TauCetiGammaPullback.nativeHopf R G).toBialgebra.toCoalgebra
  intro p
  have h := congrArg
    (fun f : Spec (CommRingCat.of B) ⟶ G => f ≫ G.isoSpec.hom)
    (pointsMulEquiv_left R G B p)
  exact h.trans (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])

end LocalDensityMass.TauCetiGammaPoints
