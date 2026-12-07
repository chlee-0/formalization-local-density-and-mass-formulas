import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelConjugacySupport
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal

/-! # A Borel subgroup of the centralizer below its torus (background for Milne 17.61(a))

A characteristic-free comparison between the whole centralizer
quotient `C = L ⧸ I`, `I = BialgHom.centralizerHopfIdeal π`, and the ambient `L`. With
`p = FiniteTypeCommHopfAlgCat.mkQuotient L I`:

* `centralizer_toIdeal_le`, `piC`, `piC_surjective`, `piC_comp_mkQuotient`: the lift `piC` of `π`
 through `C` (`I ≤ ker π`), surjective, with the factor triangle `piC ∘ p = π`.
* `mkQuotient_surjective`: surjectivity of `p` in the form `Function.Surjective (toBialgHom p)`.
* `comap_torus`: `(ker piC).comapOfSurjective p = ker π` (whole Hopf ideals).
* `torus_quotient`: `C ⧸ ker piC` is a torus, transported from `L ⧸ ker π` (hT).
* `exists_borel` (`IsAlgClosed`): a Borel `BC ≤ ker piC` of `C` exists.
* `comap_borel`: for every Borel `BC ≤ ker piC` of `C`, `J := BC.comapOfSurjective p` satisfies
 `I ≤ J`, `J ≤ ker π`, `IsBorelCandidate K L J`, and the quotient-map triangle of TauCeti's
 `p.hom.quotientIsoOfSurjective hp BC : L ⧸ J ≅ C ⧸ BC`.

Every statement is on `FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)` itself.
No nilpotence, no Borel torus comparison, no characteristic. -/

open CategoryTheory TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.TorusCentralizerBorel

universe u

variable {K : Type u} [Field K] (L : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
  (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)

include hπ in
/-- The whole centralizer ideal lies in the kernel of `π` (TauCeti
`centralizerHopfIdeal_le_kerOfSurjective`), in the form of the quotient lift. -/
theorem centralizer_toIdeal_le :
    (BialgHom.centralizerHopfIdeal π).toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom := by
  intro x hx
  have h := BialgHom.centralizerHopfIdeal_le_kerOfSurjective π hπ (HopfIdeal.mem_toIdeal.mp hx)
  rw [HopfIdeal.mem_kerOfSurjective] at h
  exact RingHom.mem_ker.mpr h

/-- The lift of `π` through the whole centralizer quotient `C`. -/
noncomputable abbrev piC :
    FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π) →ₐc[K] MonoidAlgebra K X :=
  Bialgebra.Quotient.liftBialgHom (BialgHom.centralizerHopfIdeal π).toIdeal π
    (centralizer_toIdeal_le L π hπ)

/-- The factor triangle `piC ∘ p = π`. -/
theorem piC_comp_mkQuotient :
    (piC L π hπ).comp (FiniteTypeCommHopfAlgCat.toBialgHom
      (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π))) = π := by
  first
  | exact Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ π (centralizer_toIdeal_le L π hπ)
  | (ext x; rfl)

/-- `piC` is surjective. -/
theorem piC_surjective : Function.Surjective (piC L π hπ) := by
  intro y
  obtain ⟨x, rfl⟩ := hπ y
  exact ⟨FiniteTypeCommHopfAlgCat.toBialgHom
    (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)) x,
    DFunLike.congr_fun (piC_comp_mkQuotient L π hπ) x⟩

/-- The quotient map `p` is surjective. -/
theorem mkQuotient_surjective :
    Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom
      (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π))) :=
  CommHopfAlgCat.mkQuotient_surjective L.obj (BialgHom.centralizerHopfIdeal π)

/-- **The torus of `C` pulls back to the torus of `L`** (whole Hopf ideals). -/
theorem comap_torus :
    (HopfIdeal.kerOfSurjective (piC L π hπ) (piC_surjective L π hπ)).comapOfSurjective
        (FiniteTypeCommHopfAlgCat.toBialgHom
          (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)))
        (mkQuotient_surjective L π) =
      HopfIdeal.kerOfSurjective π hπ := by
  apply HopfIdeal.ext
  intro x
  rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_kerOfSurjective,
    HopfIdeal.mem_kerOfSurjective]
  have hx : (piC L π hπ) (FiniteTypeCommHopfAlgCat.toBialgHom
      (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)) x) = π x :=
    DFunLike.congr_fun (piC_comp_mkQuotient L π hπ) x
  rw [hx]

/-- **The torus quotient of `C`.** `C ⧸ ker piC` is a torus: it is isomorphic to `L ⧸ ker π`. -/
theorem torus_quotient
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ)) :
    torusCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π))
        (HopfIdeal.kerOfSurjective (piC L π hπ) (piC_surjective L π hπ))) := by
  let e : FiniteTypeCommHopfAlgCat.quotient L
        ((HopfIdeal.kerOfSurjective (piC L π hπ) (piC_surjective L π hπ)).comapOfSurjective
          (FiniteTypeCommHopfAlgCat.toBialgHom
            (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)))
          (mkQuotient_surjective L π)) ≅
      FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π))
        (HopfIdeal.kerOfSurjective (piC L π hπ) (piC_surjective L π hπ)) :=
    ObjectProperty.isoMk _
      (CommHopfAlgCat.Hom.quotientIsoOfSurjective
        (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)).hom
        (mkQuotient_surjective L π)
        (HopfIdeal.kerOfSurjective (piC L π hπ) (piC_surjective L π hπ)))
  refine (torusCommHopfAlgProperty K).prop_of_iso e ?_
  rw [comap_torus L π hπ]
  exact ((HopfIdeal.isMaximalTorus_iff K L.obj _).mp hT).1

/-- **A Borel subgroup of `C` containing its torus** (TauCeti
`exists_isBorelOverAlgClosed_le_of_torus`). -/
theorem exists_borel [IsAlgClosed K]
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ)) :
    ∃ BC : HopfIdeal K (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)),
      BC ≤ HopfIdeal.kerOfSurjective (piC L π hπ) (piC_surjective L π hπ) ∧
        HopfIdeal.IsBorelOverAlgClosed K
          (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)) BC :=
  HopfIdeal.exists_isBorelOverAlgClosed_le_of_torus _ (torus_quotient L π hπ hT)

/-- **The pulled-back Borel candidate.** For every Borel `BC ≤ ker piC` of `C`, the inverse image
`J = BC.comapOfSurjective p` contains the whole centralizer ideal, lies in `ker π`, is a Borel
candidate of `L`, and TauCeti's `p.hom.quotientIsoOfSurjective hp BC : L ⧸ J ≅ C ⧸ BC` commutes with
the two quotient maps. -/
theorem comap_borel
    (BC : HopfIdeal K (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)))
    (hBCT : BC ≤ HopfIdeal.kerOfSurjective (piC L π hπ) (piC_surjective L π hπ))
    (hBC : HopfIdeal.IsBorelOverAlgClosed K
      (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)) BC) :
    BialgHom.centralizerHopfIdeal π ≤
        BC.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom
          (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)))
          (mkQuotient_surjective L π) ∧
      BC.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom
          (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)))
          (mkQuotient_surjective L π) ≤ HopfIdeal.kerOfSurjective π hπ ∧
      HopfIdeal.IsBorelCandidate K L
        (BC.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom
          (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)))
          (mkQuotient_surjective L π)) ∧
      CommHopfAlgCat.mkQuotient L.obj
          (BC.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom
            (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)))
            (mkQuotient_surjective L π)) ≫
          (CommHopfAlgCat.Hom.quotientIsoOfSurjective
            (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)).hom
            (mkQuotient_surjective L π) BC).hom =
        (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)).hom ≫
          CommHopfAlgCat.mkQuotient
            (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)).obj BC := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [HopfIdeal.mem_comapOfSurjective]
    have h0 : FiniteTypeCommHopfAlgCat.toBialgHom
        (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)) x = 0 :=
      (FiniteTypeCommHopfAlgCat.mkQuotient_eq_zero_iff L (BialgHom.centralizerHopfIdeal π) x).mpr hx
    rw [h0]
    exact HopfIdeal.mem_toIdeal.mp (Ideal.zero_mem _)
  · exact (HopfIdeal.comapOfSurjective_mono _ (mkQuotient_surjective L π) hBCT).trans
      (comap_torus L π hπ).le
  · exact (isBorelCandidate_comapOfSurjective_iff
      (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π))
      (mkQuotient_surjective L π) BC).mpr
      ((HopfIdeal.isBorelOverAlgClosed_iff K _ BC).mp hBC).2.prop
  · exact CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoOfSurjective_hom
      (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)).hom
      (mkQuotient_surjective L π) BC

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.TorusCentralizerBorel
