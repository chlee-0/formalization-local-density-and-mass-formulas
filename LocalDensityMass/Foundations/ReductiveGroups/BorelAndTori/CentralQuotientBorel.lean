import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Exactness
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Dimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Properties
import TauCeti.Algebra.AlgebraicGroup.Connected.Extension
import TauCeti.Algebra.AlgebraicGroup.Solvable.Extension
import TauCeti.Algebra.AlgebraicGroup.Solvable.Reduced
import TauCeti.Algebra.AlgebraicGroup.Center.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.GroupTheory.Nilpotent

/-! # The central quotient and its Borel subgroups (background for Milne 17.61(a))

Setting: `K` a field, `H` a finite-type geometrically reduced commutative Hopf algebra (`G = Spec H`), and
`I` a Hopf ideal containing the centre ideal (`hZ : centerDefiningIdeal H ≤ I`, i.e. `Z = Spec(H/I)` is a
central closed subgroup). `I` is central, hence normal (`isNormal_of_le`, derived from `hZ`, report item 2).
`C = coinvariants` is `O(G/Z)` (`quotientObj`, finite type) and `p = coinvariantsι` the projection `G → G/Z`.

* `liftMap J`: for a Hopf ideal `J` of `C`, the whole preimage `L = J.map p` and the induced
 `C/J ⟶ H/L` (`liftMap_mk`); it is faithfully flat (`liftMap_faithfullyFlat`, base change of `p` by
 `quotIdealMapEquivTensorQuot`) and injective; `map_le : L ≤ I`; its kernel is `I.map (H → H/L)`
 (`kernelHopfIdeal_liftMap`) and the quotient by it is `H/I` (`kernelIso`).
* (a) `preimage_isBorelCandidate`: if `Z` is smooth and geometrically connected, the whole preimage of
 every Borel candidate `J` of `C` is a Borel candidate of `H`.
* (b) `image_isBorelOverAlgClosed`: for every Borel `B` of `H` (over algebraically closed `K`), with
 `J_B := HopfIdeal.ker (p ≫ (H → H/B))` (report item 1: the ONE definition), `J_B` is a Borel of `C`
 and `J_B.map p = B`. `B ≤ I` is not needed: minimality of `B` forces `J_B.map p = B`.
 `image_points_nilpotent`: nilpotent `K`-points of `H/B` give nilpotent `K`-points of `C/J_B`.
* (c) `solvable_exit`: geometric solvability of `C` gives that of `H` (central, so commutative, kernel).
* (d) `dim_add`: `dim (H/I) + dim C = dim H` over algebraically closed `K`.

No characteristic premise. -/

open CategoryTheory WithConv TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CentralQuotientBorel

universe u

section Mathlib

/-- Faithful flatness of `A ⧸ J → B ⧸ J B` from faithful flatness of `A → B` (base change by
`Algebra.TensorProduct.quotIdealMapEquivTensorQuot`). -/
theorem quotientMap_faithfullyFlat {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.FaithfullyFlat) (J : Ideal A) :
    (Ideal.quotientMap (J.map f) f Ideal.le_comap_map).FaithfullyFlat := by
  let := f.toAlgebra
  have : Module.FaithfullyFlat A B := hf
  have h1 : (algebraMap (A ⧸ J) ((A ⧸ J) ⊗[A] B)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  let e : (A ⧸ J) ⊗[A] B ≃+* B ⧸ J.map f :=
    (Algebra.TensorProduct.comm A (A ⧸ J) B).toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B J).symm.toRingEquiv
  have h2 : (e : (A ⧸ J) ⊗[A] B →+* B ⧸ J.map f).FaithfullyFlat :=
    RingHom.FaithfullyFlat.of_bijective e.bijective
  have hc := RingHom.FaithfullyFlat.stableUnderComposition _ _ h1 h2
  convert hc using 1
  apply Ideal.Quotient.ringHom_ext
  ext a
  simp only [e, RingHom.coe_comp, RingEquiv.coe_toRingHom, Function.comp_apply,
    RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.comm_tmul, Ideal.quotientMap_mk]
  rw [eq_comm, AlgEquiv.symm_apply_eq]
  change _ = (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B J)
    ((Ideal.Quotient.mk (Ideal.map (algebraMap A B) J)) (algebraMap A B a))
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  rfl

/-- The same for any ideal equal to the extension `J.map f`. -/
theorem quotientMap_faithfullyFlat' {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.FaithfullyFlat) (J : Ideal A) (L : Ideal B) (hL : L = J.map f) :
    (Ideal.quotientMap L f (hL ▸ Ideal.le_comap_map)).FaithfullyFlat := by
  subst hL
  exact quotientMap_faithfullyFlat f hf J

/-- An `R`-algebra receiving a smooth `R`-algebra hom from a smooth `R`-algebra is smooth. -/
theorem smooth_of_smooth_hom {R B C : Type u} [CommRing R] [CommRing B] [CommRing C] [Algebra R B]
    [Algebra R C] (g : B →ₐ[R] C) [Algebra.Smooth R B] (hg : g.toRingHom.Smooth) :
    Algebra.Smooth R C := by
  have hB : (algebraMap R B).Smooth := RingHom.smooth_algebraMap.mpr inferInstance
  rw [← RingHom.smooth_algebraMap]
  have h : algebraMap R C = g.toRingHom.comp (algebraMap R B) := (g.comp_algebraMap).symm
  rw [h]
  exact RingHom.Smooth.comp hB hg

end Mathlib

variable {K : Type u} [Field K] (H : FiniteTypeCommHopfAlgCat.{u, u} K)
  [Algebra.IsGeometricallyReduced K H] {I : HopfIdeal K H.obj}

section Centre

/-- `hZ` makes `I` central (`centerDefiningIdeal_le_iff`). -/
theorem isCentral_of_le (hZ : TauCeti.CommHopfAlgCat.centerDefiningIdeal H.obj ≤ I) : I.IsCentral :=
  (TauCeti.CommHopfAlgCat.centerDefiningIdeal_le_iff H.obj I).mp hZ

/-- `hZ` makes `I` normal (report item 2: `hI` is derived from `hZ`). -/
theorem isNormal_of_le (hZ : TauCeti.CommHopfAlgCat.centerDefiningIdeal H.obj ≤ I) : I.IsNormal :=
  (isCentral_of_le H hZ).isNormal

/-- A central closed subgroup has solvable geometric points (it is commutative). -/
theorem central_solvable (hZ : TauCeti.CommHopfAlgCat.centerDefiningIdeal H.obj ≤ I) :
    geometricallySolvablePointsCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient H.obj I) := by
  have := (isCentral_of_le H hZ).isCocomm_quotient
  exact geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm K _

end Centre

section Quotient

variable (hI : I.IsNormal)

/-- `C = O(G/Z)`: the coinvariants of `I`, a finite-type commutative Hopf algebra. A plain (non-reducible)
definition: its Hopf structure is the bundled one of `TauCeti.CommHopfAlgCat.coinvariants hI`, that is
`(TauCeti.CommHopfAlgCat.coinvariants hI).hopfAlgebra`; every statement below is typed on `(quotientObj H hI).obj`. -/
noncomputable def quotientObj : FiniteTypeCommHopfAlgCat.{u, u} K :=
  ⟨TauCeti.CommHopfAlgCat.coinvariants hI, hI.finiteType_coinvariants⟩

/-- For consumers: the object of `quotientObj` is literally the coinvariants object. -/
theorem quotientObj_obj : (quotientObj H hI).obj = TauCeti.CommHopfAlgCat.coinvariants hI := rfl

/-- The projection `G → G/Z` in coordinates (the same `coinvariantsι hI`). -/
noncomputable def proj : (quotientObj H hI).obj ⟶ H.obj :=
  TauCeti.CommHopfAlgCat.coinvariantsι hI

theorem proj_faithfullyFlat : (proj H hI).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  TauCeti.CommHopfAlgCat.faithfullyFlat_coinvariantsι hI

/-- The kernel of `p` is `I`. -/
theorem kernelHopfIdeal_proj : TauCeti.CommHopfAlgCat.kernelHopfIdeal (proj H hI) = I :=
  TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq hI

variable (J : HopfIdeal K (quotientObj H hI).obj)

/-- `J.map p ≤ I`: the whole preimage contains `Z`. -/
theorem map_le : J.map (proj H hI).hom ≤ I := by
  calc J.map (proj H hI).hom
      ≤ (HopfIdeal.augmentation K (quotientObj H hI).obj).map (proj H hI).hom :=
        HopfIdeal.map_mono _ (HopfIdeal.le_augmentation (R := K) _ J)
    _ = TauCeti.CommHopfAlgCat.kernelHopfIdeal (proj H hI) :=
        (TauCeti.CommHopfAlgCat.kernelHopfIdeal_def (proj H hI)).symm
    _ = I := kernelHopfIdeal_proj H hI

theorem kill : J.toIdeal ≤ RingHom.ker ((proj H hI) ≫
    _root_.CommHopfAlgCat.mkQuotient H.obj (J.map (proj H hI).hom)).hom.toAlgHom.toRingHom := by
  intro x hx
  rw [RingHom.mem_ker]
  change (_root_.CommHopfAlgCat.mkQuotient H.obj (J.map (proj H hI).hom)).hom ((proj H hI).hom x) = 0
  exact (_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj _ _).mpr
    (HopfIdeal.mem_map_of_mem (proj H hI).hom (HopfIdeal.mem_toIdeal.mp hx))

/-- The induced map `C/J ⟶ H/L`, `L = J.map p` the whole preimage. -/
noncomputable abbrev liftMap :
    _root_.CommHopfAlgCat.quotient (quotientObj H hI).obj J ⟶
      _root_.CommHopfAlgCat.quotient H.obj (J.map (proj H hI).hom) :=
  TauCeti.CommHopfAlgCat.liftQuotient J
    ((proj H hI) ≫ _root_.CommHopfAlgCat.mkQuotient H.obj (J.map (proj H hI).hom)) (kill H hI J)

/-- The quotient square: `(C → C/J) ≫ liftMap = p ≫ (H → H/L)`. -/
theorem mkQuotient_comp_liftMap :
    _root_.CommHopfAlgCat.mkQuotient (quotientObj H hI).obj J ≫ liftMap H hI J =
      (proj H hI) ≫ _root_.CommHopfAlgCat.mkQuotient H.obj (J.map (proj H hI).hom) :=
  _root_.CommHopfAlgCat.mkQuotient_comp_liftQuotient J _ (kill H hI J)

/-- `liftMap` is the ring-level `Ideal.quotientMap` of `p`. -/
theorem liftMap_eq_quotientMap :
    (liftMap H hI J).hom.toAlgHom.toRingHom =
      Ideal.quotientMap (J.map (proj H hI).hom).toIdeal (proj H hI).hom.toAlgHom.toRingHom
        (fun x hx => by
          rw [Ideal.mem_comap]
          exact HopfIdeal.mem_toIdeal.mpr
            (HopfIdeal.mem_map_of_mem (proj H hI).hom (HopfIdeal.mem_toIdeal.mp hx))) := by
  apply Ideal.Quotient.ringHom_ext
  ext x
  have h1 := TauCeti.CommHopfAlgCat.liftQuotient_mk J
    ((proj H hI) ≫ _root_.CommHopfAlgCat.mkQuotient H.obj (J.map (proj H hI).hom)) (kill H hI J) x
  rw [Ideal.Quotient.mkₐ_eq_mk] at h1
  rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.quotientMap_mk]
  exact h1

/-- **Faithful flatness** of `liftMap` (base change of the faithfully flat `p`). -/
theorem liftMap_faithfullyFlat : (liftMap H hI J).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  rw [liftMap_eq_quotientMap]
  exact quotientMap_faithfullyFlat' _ (proj_faithfullyFlat H hI) J.toIdeal _
    (by rw [HopfIdeal.map_toIdeal]; rfl)

theorem liftMap_injective : Function.Injective (liftMap H hI J).hom :=
  (liftMap_faithfullyFlat H hI J).injective

-- The quotient-map rewrite needs more than the default heartbeats on Lean 4.36.
set_option maxHeartbeats 400000 in
/-- **The kernel of `liftMap`** is the image of `I` in `H/L`. -/
theorem kernelHopfIdeal_liftMap :
    TauCeti.CommHopfAlgCat.kernelHopfIdeal (liftMap H hI J) =
      I.map (_root_.CommHopfAlgCat.mkQuotient H.obj (J.map (proj H hI).hom)).hom := by
  rw [← TauCeti.CommHopfAlgCat.kernelHopfIdeal_comp_of_surjective
      (_root_.CommHopfAlgCat.mkQuotient (quotientObj H hI).obj J)
      (_root_.CommHopfAlgCat.mkQuotient_surjective _ _) (liftMap H hI J),
    mkQuotient_comp_liftMap, TauCeti.CommHopfAlgCat.kernelHopfIdeal_comp, kernelHopfIdeal_proj]

/-- **The whole kernel quotient of `liftMap` is `H/I`.** -/
noncomputable def kernelIso :
    _root_.CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.quotient H.obj (J.map (proj H hI).hom))
        (TauCeti.CommHopfAlgCat.kernelHopfIdeal (liftMap H hI J)) ≅
      _root_.CommHopfAlgCat.quotient H.obj I :=
  eqToIso (congrArg (_root_.CommHopfAlgCat.quotient _) (kernelHopfIdeal_liftMap H hI J)) ≪≫
    _root_.CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq
      (_root_.CommHopfAlgCat.quotientMapOfLe H.obj (map_le H hI J))
      (_root_.CommHopfAlgCat.quotientMapOfLe_surjective H.obj (map_le H hI J))
      ((_root_.CommHopfAlgCat.kerOfSurjective_quotientMapOfLe H.obj (map_le H hI J)).trans
        (by rw [_root_.CommHopfAlgCat.hom_mkQuotient]))

end Quotient

/-- **(a) The whole preimage of a Borel candidate** of `C = O(G/Z)` is a Borel candidate of `H`, when
`Z = Spec(H/I)` is central, smooth and geometrically connected. -/
theorem preimage_isBorelCandidate (hZ : TauCeti.CommHopfAlgCat.centerDefiningIdeal H.obj ≤ I)
    (hZs : smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient H.obj I))
    (hZc : geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient H.obj I))
    {J : HopfIdeal K (quotientObj H (isNormal_of_le H hZ)).obj}
    (hJ : HopfIdeal.IsBorelCandidate K (quotientObj H (isNormal_of_le H hZ)) J) :
    HopfIdeal.IsBorelCandidate K H (J.map (proj H (isNormal_of_le H hZ)).hom) := by
  let hI := isNormal_of_le H hZ
  let f := liftMap H hI J
  have hff := liftMap_faithfullyFlat H hI J
  let e := kernelIso H hI J
  have hNs : smoothCommHopfAlgProperty K
      (_root_.CommHopfAlgCat.quotient _ (TauCeti.CommHopfAlgCat.kernelHopfIdeal f)) :=
    (smoothCommHopfAlgProperty K).prop_of_iso e.symm hZs
  have hNc : geometricallyConnectedCommHopfAlgProperty K
      (_root_.CommHopfAlgCat.quotient _ (TauCeti.CommHopfAlgCat.kernelHopfIdeal f)) :=
    (geometricallyConnectedCommHopfAlgProperty K).prop_of_iso e.symm hZc
  have hNsolv : geometricallySolvablePointsCommHopfAlgProperty K
      (_root_.CommHopfAlgCat.quotient _ (TauCeti.CommHopfAlgCat.kernelHopfIdeal f)) :=
    (geometricallySolvablePointsCommHopfAlgProperty K).prop_of_iso e.symm (central_solvable H hZ)
  have hfs : f.hom.toAlgHom.toRingHom.Smooth :=
    (_root_.CommHopfAlgCat.smooth_iff_algebraSmooth_quotient_kernelHopfIdeal f hff).mpr hNs
  have hDs : Algebra.Smooth K
      (_root_.CommHopfAlgCat.quotient (quotientObj H hI).obj J) := hJ.smooth
  refine HopfIdeal.IsBorelCandidate.mk ?_ ?_ ?_
  · exact smooth_of_smooth_hom f.hom.toAlgHom hfs
  · exact geometricallyConnectedCommHopfAlgProperty.of_kernel hJ.geometricallyConnected f hff hNc
  · exact geometricallySolvablePointsCommHopfAlgProperty_of_kernel K f hJ.geometricallySolvable hNsolv

section Image

variable (hZ : TauCeti.CommHopfAlgCat.centerDefiningIdeal H.obj ≤ I) (B : HopfIdeal K H.obj)

/-- `p ≫ (H → H/B)`: the coordinate map of `B → G → G/Z`. -/
noncomputable abbrev imageMap :
    (quotientObj H (isNormal_of_le H hZ)).obj ⟶
      _root_.CommHopfAlgCat.quotient H.obj B :=
  (proj H (isNormal_of_le H hZ)) ≫ _root_.CommHopfAlgCat.mkQuotient H.obj B

/-- Report item 1: the ONE definition `J_B := HopfIdeal.ker (p ≫ (H → H/B))` (image of `B` in `G/Z`). -/
noncomputable abbrev imageIdeal : HopfIdeal K (quotientObj H (isNormal_of_le H hZ)).obj :=
  HopfIdeal.ker (imageMap H hZ B).hom

/-- The underlying ideal of `J_B` is the whole contraction of `B` along `p`. -/
theorem mem_imageIdeal (x : (quotientObj H (isNormal_of_le H hZ)).obj) :
    x ∈ imageIdeal H hZ B ↔ (proj H (isNormal_of_le H hZ)).hom x ∈ B := by
  rw [HopfIdeal.mem_ker]
  exact _root_.CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj B _

theorem map_imageIdeal_le : (imageIdeal H hZ B).map (proj H (isNormal_of_le H hZ)).hom ≤ B :=
  HopfIdeal.map_le_iff.mpr fun x hx => (mem_imageIdeal H hZ B x).mp hx

/-- The image of a Borel candidate of `H` is a Borel candidate of `C`. -/
theorem image_isBorelCandidate (hB : HopfIdeal.IsBorelCandidate K H B) :
    HopfIdeal.IsBorelCandidate K (quotientObj H (isNormal_of_le H hZ)) (imageIdeal H hZ B) := by
  have : Algebra.FiniteType K (quotientObj H (isNormal_of_le H hZ)).obj :=
    (isNormal_of_le H hZ).finiteType_coinvariants
  refine HopfIdeal.IsBorelCandidate.mk ?_ ?_ ?_
  · exact smoothCommHopfAlgProperty.image (imageMap H hZ B) hB.smooth
  · exact geometricallyConnectedCommHopfAlgProperty.image (imageMap H hZ B) hB.geometricallyConnected
  · exact geometricallySolvablePointsCommHopfAlgProperty.of_injective_of_smooth
      (TauCeti.CommHopfAlgCat.imageι (imageMap H hZ B))
      (TauCeti.CommHopfAlgCat.imageι_injective (imageMap H hZ B)) hB.smooth hB.geometricallySolvable

/-- **(b) The image of a Borel** of `H` in `G/Z` is a Borel of `C`, and its whole preimage is `B`. -/
theorem image_isBorelOverAlgClosed
    (hZs : smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient H.obj I))
    (hZc : geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient H.obj I))
    (hB : HopfIdeal.IsBorelOverAlgClosed K H B) :
    HopfIdeal.IsBorelOverAlgClosed K (quotientObj H (isNormal_of_le H hZ)) (imageIdeal H hZ B) ∧
      (imageIdeal H hZ B).map (proj H (isNormal_of_le H hZ)).hom = B := by
  let hI := isNormal_of_le H hZ
  have hcand := image_isBorelCandidate H hZ B hB.2.prop
  have hpre := preimage_isBorelCandidate H hZ hZs hZc hcand
  have heq : (imageIdeal H hZ B).map (proj H hI).hom = B :=
    le_antisymm (map_imageIdeal_le H hZ B) (hB.2.2 hpre (map_imageIdeal_le H hZ B))
  refine ⟨⟨hB.1, hcand, fun ⦃J⦄ hJ hJle => ?_⟩, heq⟩
  -- `J ≤ J_B`: the preimage of `J` is a candidate below `B`, hence equal to `B`.
  have hpreJ := preimage_isBorelCandidate H hZ hZs hZc hJ
  have hJB : J.map (proj H hI).hom ≤ B := (HopfIdeal.map_mono _ hJle).trans heq.le
  have hBJ : B ≤ J.map (proj H hI).hom := hB.2.2 hpreJ hJB
  intro x hx
  have hpx : (proj H hI).hom x ∈ J.map (proj H hI).hom := hBJ ((mem_imageIdeal H hZ B x).mp hx)
  -- `liftMap` is injective: `x` vanishes in `C/J`.
  have h0 : (liftMap H hI J).hom (Ideal.Quotient.mkₐ K J.toIdeal x) = 0 := by
    rw [TauCeti.CommHopfAlgCat.liftQuotient_mk]
    exact (_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj _ _).mpr hpx
  have h1 : Ideal.Quotient.mkₐ K J.toIdeal x = 0 :=
    liftMap_injective H hI J (h0.trans (map_zero _).symm)
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h1
  exact HopfIdeal.mem_toIdeal.mp h1

/-- Nilpotent `K`-points of `H/B` give nilpotent `K`-points of the image `C/J_B` (surjectivity of
`mapPointsFunctor` for the injective `imageι`). -/
theorem image_points_nilpotent [IsAlgClosed K]
    (hnil : Group.IsNilpotent (HopfAlgebra.points (H := _root_.CommHopfAlgCat.quotient H.obj B)
      (CommAlgCat.of K K))) :
    Group.IsNilpotent (HopfAlgebra.points
      (H := TauCeti.CommHopfAlgCat.image (imageMap H hZ B)) (CommAlgCat.of K K)) := by
  have : Algebra.FiniteType K (quotientObj H (isNormal_of_le H hZ)).obj :=
    (isNormal_of_le H hZ).finiteType_coinvariants
  have hs := TauCeti.CommHopfAlgCat.mapPointsFunctor_app_surjective_of_injective K
    (TauCeti.CommHopfAlgCat.imageι (imageMap H hZ B))
    (TauCeti.CommHopfAlgCat.imageι_injective (imageMap H hZ B))
  let _ : Group.IsNilpotent (HopfAlgebra.points (H := _root_.CommHopfAlgCat.quotient H.obj B)
      (CommAlgCat.of K K)) := hnil
  exact Group.nilpotent_of_surjective
    (G := HopfAlgebra.points (H := _root_.CommHopfAlgCat.quotient H.obj B) (CommAlgCat.of K K))
    (G' := HopfAlgebra.points (H := TauCeti.CommHopfAlgCat.image (imageMap H hZ B))
      (CommAlgCat.of K K))
    (f := ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
      (TauCeti.CommHopfAlgCat.imageι (imageMap H hZ B))).app (CommAlgCat.of K K)).hom) hs

end Image

/-- **(c) Solvability from the central quotient**: geometric solvability of `C = O(G/Z)` gives that of `H` (the kernel `Z` is
central, hence commutative). -/
theorem solvable_exit (hZ : TauCeti.CommHopfAlgCat.centerDefiningIdeal H.obj ≤ I)
    (hC : geometricallySolvablePointsCommHopfAlgProperty K
      (quotientObj H (isNormal_of_le H hZ)).obj) :
    geometricallySolvablePointsCommHopfAlgProperty K H.obj := by
  refine geometricallySolvablePointsCommHopfAlgProperty_of_kernel K
    (proj H (isNormal_of_le H hZ)) hC ?_
  rw [kernelHopfIdeal_proj]
  exact central_solvable H hZ

/-- **(d) Dimensions**: `dim (H/I) + dim C = dim H` over an algebraically closed field. -/
theorem dim_add [IsAlgClosed K] (hI : I.IsNormal) :
    ringKrullDim (H.obj ⧸ I.toIdeal) + ringKrullDim (quotientObj H hI).obj =
      ringKrullDim H.obj := by
  have : Algebra.FiniteType K (quotientObj H hI).obj := hI.finiteType_coinvariants
  have h := TauCeti.CommHopfAlgCat.ringKrullDim_kernel_add_eq_of_flat (proj H hI)
    (proj_faithfullyFlat H hI).flat
  rwa [kernelHopfIdeal_proj] at h

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CentralQuotientBorel
