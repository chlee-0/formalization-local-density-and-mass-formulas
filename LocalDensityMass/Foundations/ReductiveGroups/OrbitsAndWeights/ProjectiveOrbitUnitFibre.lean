import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelProjectiveModel

/-! The pullback of the projective orbit map along its counit point.
The two legs are the inclusion and structure map of the whole Hopf quotient. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv TauCeti TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitUnitFibre

universe u

variable {k : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  (I : HopfIdeal k G)

/-- The inclusion of the whole line stabilizer via its quotient algebra. -/
def inclusion : Spec (.of (G ⧸ I.toIdeal)) ⟶ Spec (.of G) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ k I.toIdeal).toRingHom)

/-- The structure map of the whole stabilizer over the base field. -/
def structureMap : Spec (.of (G ⧸ I.toIdeal)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (G ⧸ I.toIdeal)))

/-- The rational point of the fibre induced by the quotient counit. -/
def unitPoint : Spec (.of k) ⟶ Spec (.of (G ⧸ I.toIdeal)) :=
  Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k (G ⧸ I.toIdeal)).toRingHom)

private theorem specAlgPoint_section {R : Type u} [CommRing R] [Algebra k R]
    (a : R →ₐ[k] k) :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) =
      𝟙 (Spec (.of k)) := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  ext x
  exact a.commutes x

theorem unitPoint_inclusion :
    unitPoint G I ≫ inclusion G I =
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k G).toRingHom) := by
  have h := BialgHom.counitAlgHom_comp (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)
  unfold unitPoint inclusion
  rw [← Spec.map_comp]
  exact congrArg (fun f : G →ₐ[k] k => Spec.map (CommRingCat.ofHom f.toRingHom)) h

theorem unitPoint_structureMap : unitPoint G I ≫ structureMap G I = 𝟙 _ :=
  specAlgPoint_section (Bialgebra.counitAlgHom k (G ⧸ I.toIdeal))

variable [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module k M]
  [Comodule k G M] [Module.Finite k M] (m : M) (hm : Module.IsUnimodular k m)

theorem basePoint_structure :
    BorelProjectiveModel.basePoint G m hm ≫ projectiveOrbitToSpec (H := G) m hm = 𝟙 _ := by
  rw [BorelProjectiveModel.basePoint, Category.assoc, toProjectiveOrbit_projectiveOrbitToSpec]
  exact specAlgPoint_section (Bialgebra.counitAlgHom k G)

private theorem affinePoint_condition_iff (hI : (k ∙ m).stabilizerHopfIdeal G = I)
    {A : Type u} [CommRing A] [Algebra k A] (a : G →ₐ[k] A) :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ toProjectiveOrbit (H := G) m hm =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) ≫ BorelProjectiveModel.basePoint G m hm ↔
      ∀ x ∈ I.toIdeal, a x = 0 := by
  let g := WithConv.toConv a
  exact (BorelProjectiveModel.borel_basePoint_fiber_iff G I m hm hI
    (CommAlgCat.of k A) g).trans
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj I (CommAlgCat.of k A) g)

/-- The orbit map has the whole line stabilizer as its fibre at
the counit point, with the inclusion and scalar projection. -/
theorem isPullback (hI : (k ∙ m).stabilizerHopfIdeal G = I) :
    IsPullback (inclusion G I) (structureMap G I) (toProjectiveOrbit (H := G) m hm)
      (BorelProjectiveModel.basePoint G m hm) := by
  let q := toProjectiveOrbit (H := G) m hm
  let y := BorelProjectiveModel.basePoint G m hm
  let j := inclusion G I
  let p := structureMap G I
  have hj : j ≫ q = p ≫ y :=
    (affinePoint_condition_iff G I m hm hI (Ideal.Quotient.mkₐ k I.toIdeal)).mpr
      fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let : IsAffineHom q := by dsimp [q]; infer_instance
  let E : Over (Spec (.of k)) := Over.mk (pullback.snd q y)
  let : IsAffine E.left := by
    change IsAffine (pullback q y)
    infer_instance
  let π : E ⟶ AffineEtaleReduction.affine (A := k) G :=
    Over.homMk (pullback.fst q y) (by
      change pullback.fst q y ≫ Spec.map (CommRingCat.ofHom (algebraMap k G)) =
        pullback.snd q y
      rw [← toProjectiveOrbit_projectiveOrbitToSpec (H := G) m hm]
      change pullback.fst q y ≫ (q ≫ projectiveOrbitToSpec (H := G) m hm) = _
      rw [← Category.assoc, pullback.condition, Category.assoc]
      change pullback.snd q y ≫
        (BorelProjectiveModel.basePoint G m hm ≫ projectiveOrbitToSpec (H := G) m hm) = _
      rw [basePoint_structure, Category.comp_id])
  let e := ComponentAffine.globalIso E
  let a := AffineEtaleReduction.coordinates G (e.inv ≫ π)
  have ha : Spec.map (CommRingCat.ofHom a.toRingHom) = e.inv.left ≫ pullback.fst q y :=
    congrArg (fun f => f.left) (AffineEtaleReduction.affineMap_coordinates G (e.inv ≫ π))
  have hs : e.inv.left ≫ pullback.snd q y =
      Spec.map (CommRingCat.ofHom (algebraMap k (NaiveOrthogonal.globalRing E))) := Over.w e.inv
  have hzero : ∀ x ∈ I.toIdeal, a x = 0 :=
    (affinePoint_condition_iff G I m hm hI a).mp (by
      rw [ha, ← hs, Category.assoc, Category.assoc]
      exact congrArg (e.inv.left ≫ ·) (pullback.condition (f := q) (g := y)))
  let b := Ideal.Quotient.liftₐ I.toIdeal a hzero
  let v := e.hom.left ≫ (AffineEtaleReduction.affineMap b).left
  have hvj : v ≫ j = pullback.fst q y := by
    have hb := congrArg (fun f => (AffineEtaleReduction.affineMap f).left)
      (Ideal.Quotient.liftₐ_comp I.toIdeal a hzero)
    rw [AffineEtaleReduction.affineMap_comp] at hb
    change (AffineEtaleReduction.affineMap b).left ≫ j =
      Spec.map (CommRingCat.ofHom a.toRingHom) at hb
    change (e.hom.left ≫ (AffineEtaleReduction.affineMap b).left) ≫ j = _
    rw [Category.assoc, hb, ha, ← Category.assoc]
    have he : e.hom.left ≫ e.inv.left = 𝟙 E.left :=
      congrArg (fun f => f.left) e.hom_inv_id
    rw [he, Category.id_comp]
  have hvp : v ≫ p = pullback.snd q y := by
    have hb : (AffineEtaleReduction.affineMap b).left ≫ p =
        Spec.map (CommRingCat.ofHom (algebraMap k (NaiveOrthogonal.globalRing E))) :=
      Over.w (AffineEtaleReduction.affineMap b)
    change (e.hom.left ≫ (AffineEtaleReduction.affineMap b).left) ≫ p = _
    rw [Category.assoc, hb]
    exact Over.w e.hom
  let u := pullback.lift j p hj
  let : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have huv : u ≫ v = 𝟙 _ := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hvj, pullback.lift_fst, Category.id_comp]
  have hvu : v ≫ u = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, hvj]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, hvp]
  exact IsPullback.of_iso_pullback ⟨hj⟩ ⟨u, v, huv, hvu⟩
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitUnitFibre
