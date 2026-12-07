import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.SplitLiftingAndConjugacy
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelAffineBridge
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelMuLabels

/-! The split case of Conrad B.3.5 on the polynomial source `μ_l`
and its whole reduction square. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section05

open AffineEtaleReduction PolynomialCyclicSplit Foundations.ConradB35

universe u
attribute [local instance] Over.cartesianMonoidalCategory

private abbrev CyclicCharacters (l : ℕ) := ULift.{u} (Multiplicative (ZMod l))

private theorem cyclicCharacters_fg (l : ℕ) [NeZero l] : Group.FG (CyclicCharacters.{u} l) :=
  Group.fg_iff_monoid_fg.mpr (Monoid.fg_of_finite (M := CyclicCharacters.{u} l))

private def cyclicCharacterEquiv (O : Type u) [CommRing O] (l : ℕ) :
    MonoidAlgebra O (Multiplicative (ZMod l)) ≃ₐc[O] MonoidAlgebra O (CyclicCharacters.{u} l) :=
  MonoidAlgebra.domCongrBialgEquiv O O MulEquiv.ulift.symm

private theorem cyclicCharacterEquiv_natural {A O E : Type u} [CommRing A]
    [CommRing O] [CommRing E] [Algebra A O] [Algebra A E] (l : ℕ) (ρ : O →ₐ[A] E)
    (x : MonoidAlgebra O (Multiplicative (ZMod l))) :
    cyclicCharacterEquiv E l (MonoidAlgebra.mapAlgHom _ ρ x) =
      MonoidAlgebra.mapAlgHom _ ρ (cyclicCharacterEquiv O l x) := by
  ext i
  let e : Multiplicative (ZMod l) ≃* CyclicCharacters.{u} l := MulEquiv.ulift.symm
  change (MonoidAlgebra.domCongr E E e (MonoidAlgebra.mapAlgHom _ ρ x)).coeff i =
    (MonoidAlgebra.mapAlgHom _ ρ (MonoidAlgebra.domCongr O O e x)).coeff i
  simp only [MonoidAlgebra.coeff_domCongr, MonoidAlgebra.coeff_mapAlgHom]

private theorem muPolynomialEquiv_natural {A O E : Type u} [CommRing A]
    [CommRing O] [CommRing E] [Algebra A O] [Algebra A E] (l : ℕ) [NeZero l] (ρ : O →ₐ[A] E)
    (x : coordinate (O := O) l) :
    muPolynomialEquiv l (scalarMap l ρ.toRingHom x) =
      MonoidAlgebra.mapAlgHom _ ρ (muPolynomialEquiv l x) := by
  have h : (muPolynomialEquiv (A := E) l).toAlgHom.toRingHom.comp (scalarMap l ρ.toRingHom) =
      (MonoidAlgebra.mapAlgHom (Multiplicative (ZMod l)) ρ).toRingHom.comp
        (muPolynomialEquiv (A := O) l).toAlgHom.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      change muPolynomialEquiv l (scalarMap l ρ.toRingHom
        (AdjoinRoot.mk (polynomial (O := O) l) (Polynomial.C a))) =
        MonoidAlgebra.mapAlgHom _ ρ (muPolynomialEquiv l (AdjoinRoot.of _ a))
      rw [scalarMap_mk, Polynomial.map_C]
      change muPolynomialEquiv l (algebraMap E _ (ρ a)) =
        MonoidAlgebra.mapAlgHom _ ρ (muPolynomialEquiv l (algebraMap O _ a))
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
      change MonoidAlgebra.single (1 : Multiplicative (ZMod l)) (ρ a) =
        MonoidAlgebra.mapAlgHom _ ρ (MonoidAlgebra.single 1 a)
      exact (MonoidAlgebra.mapAlgHom_single ρ (1 : Multiplicative (ZMod l)) a).symm
    · simp only [RingHom.comp_apply]
      change muPolynomialEquiv l (scalarMap l ρ.toRingHom
        (AdjoinRoot.mk (polynomial (O := O) l) Polynomial.X)) = _
      rw [scalarMap_mk, Polynomial.map_X]
      change muPolynomialEquiv l (AdjoinRoot.root (polynomial (O := E) l)) =
        MonoidAlgebra.mapAlgHom _ ρ (muPolynomialEquiv l (AdjoinRoot.root (polynomial (O := O) l)))
      rw [muPolynomialEquiv_root, muPolynomialEquiv_root, MonoidAlgebra.mapAlgHom_single, map_one]
  exact RingHom.congr_fun h x

private theorem changeSplit_cancel {O T E M R : Type u} [CommRing O]
    [CommRing T] [CommRing E] [Algebra O T] [Algebra O E]
    [CommRing R] [HopfAlgebra O R] [CommGroup M] (e : T ≃ₐ[O] E) (f : SplitHom O R M E) :
    changeSplit e.toAlgHom (changeSplit e.symm.toAlgHom f) = f := by
  apply restrictSplit_injective
  simp only [restrictSplit_changeSplit, ← AlgHom.comp_assoc]
  have h : (MonoidAlgebra.mapAlgHom M e.toAlgHom).comp
      (MonoidAlgebra.mapAlgHom M e.symm.toAlgHom) = AlgHom.id O _ := by
    apply AlgHom.ext
    intro x
    ext m
    simp only [AlgHom.comp_apply, MonoidAlgebra.coeff_mapAlgHom, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply, AlgHom.id_apply]
  rw [h, AlgHom.id_comp]

/-- The comparison is required on the square-zero layers of the scalar-extended
target and the diagonalizable group on the cyclic character group. -/
def ReducedKernelKernelCobarComparisons : Prop :=
  ∀ (A O R : Type u) [CommRing A] [CommRing O] [Algebra A O]
    [CommRing R] [HopfAlgebra A R] [Algebra.Smooth A R] (J : Ideal O) (l : ℕ) [NeZero l],
    LevelKernelCobarComparisons (R := O ⊗[A] R) (B := MonoidAlgebra O (CyclicCharacters.{u} l)) J

variable {A O E : Type u} [CommRing A] [CommRing O] [CommRing E]
  [Algebra A O] [Algebra A E] (R : Type u) [CommRing R] [Algebra A R]
  [GrpObj (affine (A := A) R)] [Nontrivial O] [Nontrivial E]
  (l : ℕ) [NeZero l] (a : O) (ha : a ^ l = 1)
  (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
  (ρ : O →ₐ[A] E) (haE : (ρ a)^l = 1)
  (huE : ∀ i j : Fin l, i ≠ j → IsUnit ((ρ a) ^ (i : ℕ) - (ρ a) ^ (j : ℕ)))

private theorem conradCyclicCharacterLift
    [sourceSmooth : Algebra.Smooth A R] [baseNoetherian : IsNoetherianRing O]
    (comparison_of_upstream : ReducedKernelKernelCobarComparisons.{u}) (hρ : Function.Surjective ρ)
    [baseComplete : IsAdicComplete (RingHom.ker ρ.toRingHom) O]
    (f₀ : TauCeti.CommHopfAlgCat.baseChange (K := E) (centerCoordinateHopf (A := A) R) ⟶ muLHopf E l) :
    ∃ f : TauCeti.CommHopfAlgCat.baseChange (K := O) (centerCoordinateHopf (A := A) R) ⟶ muLHopf O l,
      ∀ r : R, MonoidAlgebra.mapAlgHom (Multiplicative (ZMod l)) ρ (f.hom (1 ⊗ₜ[A] r)) =
        f₀.hom (1 ⊗ₜ[A] r) := by
  haveI upperSmooth : Algebra.Smooth O (O ⊗[A] R) := Algebra.Smooth.baseChange A R O
  letI nativeHopf : HopfAlgebra A R := AffineHopf.hopf (k := A) R
  letI upperHopf : HopfAlgebra O (O ⊗[A] R) :=
    (TauCeti.CommHopfAlgCat.baseChange (K := O) (centerCoordinateHopf (A := A) R)).hopfAlgebra
  letI : Algebra O E := ρ.toRingHom.toAlgebra
  letI : IsScalarTower A O E := IsScalarTower.of_algebraMap_eq fun a => (ρ.commutes a).symm
  letI charactersFinite : Group.FG (CyclicCharacters.{u} l) := cyclicCharacters_fg l
  let J := RingHom.ker ρ.toRingHom
  let hJ : J ^ (0 + 1) = J := pow_one J
  let e₀ : (O ⧸ J) ≃ₐ[O] E :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId O E) hρ
  let e : Level J 0 ≃ₐ[O] E := (Ideal.quotientEquivAlgOfEq O hJ).trans e₀
  let ψ : SplitHom O (O ⊗[A] R) (CyclicCharacters.{u} l) E :=
    (cyclicCharacterEquiv E l).toBialgHom.comp
      (f₀.hom.comp (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A O R E).toBialgHom)
  have comparison := @comparison_of_upstream A O R _ _ _ _ nativeHopf sourceSmooth J l _
  obtain ⟨F, hF⟩ :=
    @split_exists O (O ⊗[A] R) (CyclicCharacters.{u} l)
      _ _ upperHopf upperSmooth _ charactersFinite J baseNoetherian baseComplete
      comparison (changeSplit e.symm.toAlgHom ψ)
  have he : e.toAlgHom.comp (projection J 0) = Algebra.ofId O E := by
    apply AlgHom.ext
    intro x
    change e₀ (Ideal.quotientEquivAlgOfEq O hJ (Ideal.Quotient.mk (J ^ (0 + 1)) x)) = ρ x
    rw [Ideal.quotientEquivAlgOfEq_mk]
    exact Ideal.quotientKerAlgEquivOfSurjective_mk (f := Algebra.ofId O E) hρ x
  have hψ : changeSplit e.toAlgHom (reduceHom J 0 F) = ψ :=
    (congrArg (changeSplit e.toAlgHom) hF).trans (changeSplit_cancel e ψ)
  refine ⟨CommHopfAlgCat.ofHom ((cyclicCharacterEquiv O l).symm.toBialgHom.comp F), ?_⟩
  intro r
  apply (cyclicCharacterEquiv E l).injective
  let v := F ((1 : O) ⊗ₜ[A] r)
  change cyclicCharacterEquiv E l
    (MonoidAlgebra.mapAlgHom (Multiplicative (ZMod l)) ρ ((cyclicCharacterEquiv O l).symm v)) =
      cyclicCharacterEquiv E l (f₀.hom ((1 : E) ⊗ₜ[A] r))
  refine (cyclicCharacterEquiv_natural l ρ ((cyclicCharacterEquiv O l).symm v)).trans ?_
  refine (congrArg (MonoidAlgebra.mapAlgHom (CyclicCharacters.{u} l) ρ)
    ((cyclicCharacterEquiv O l).apply_symm_apply v)).trans ?_
  have hh := congrArg (fun f => restrictSplit f ((1 : O) ⊗ₜ[A] r)) hψ
  simp only [restrictSplit_changeSplit, restrictSplit_reduceHom, AlgHom.comp_apply] at hh
  have hscalar (v : MonoidAlgebra O (CyclicCharacters.{u} l)) :
      MonoidAlgebra.mapAlgHom _ e.toAlgHom (MonoidAlgebra.mapAlgHom _ (projection J 0) v) =
        MonoidAlgebra.mapAlgHom _ (Algebra.ofId O E) v := by
    ext m
    simp only [MonoidAlgebra.coeff_mapAlgHom]
    exact AlgHom.congr_fun he _
  rw [hscalar] at hh
  change MonoidAlgebra.mapAlgHom _ (Algebra.ofId O E) (F ((1 : O) ⊗ₜ[A] r)) =
    cyclicCharacterEquiv E l (f₀.hom
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A O R E
        ((1 : E) ⊗ₜ[O] ((1 : O) ⊗ₜ[A] r)))) at hh
  rw [TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul, one_smul] at hh
  have hmap : MonoidAlgebra.mapAlgHom (CyclicCharacters.{u} l) ρ v =
      MonoidAlgebra.mapAlgHom (CyclicCharacters.{u} l) (Algebra.ofId O E) v := by
    ext m
    simp only [MonoidAlgebra.coeff_mapAlgHom] <;> rfl
  exact hmap.trans hh

theorem of_inputs_reduced_kernelconrad_b35_split
    [Algebra.Smooth A R] [IsNoetherianRing O]
    (comparison_of_upstream : ReducedKernelKernelCobarComparisons.{u}) (hρ : Function.Surjective ρ)
    [IsAdicComplete (RingHom.ker ρ.toRingHom) O]
    (f₀ : scheme (O := E) l ⟶ IntegralCyclicScheme.target (A := A) R E)
    (hf₀ : letI := schemeGroup l (ρ a) haE huE
           letI := IntegralCyclicScheme.targetGroup (A := A) R E
           IsMonHom f₀) :
    ∃ f : scheme (O := O) l ⟶ IntegralCyclicScheme.target (A := A) R O,
      (letI := schemeGroup l a ha hu
       letI := IntegralCyclicScheme.targetGroup (A := A) R O
       IsMonHom f) ∧
      (scalarMap l ρ.toRingHom).comp (splitMuCoordinates R l f) =
        splitMuCoordinates R l f₀ ∧
      ∀ c, pointsMap R ρ (reducedKernelmuEval l a ha hu R f c) =
        reducedKernelmuEval l (ρ a) haE huE R f₀ c := by
  letI specialSource := schemeGroup l (ρ a) haE huE
  letI specialTarget := IntegralCyclicScheme.targetGroup (A := A) R E
  let F₀ := @Grp.homMk _ _ _ (Grp.mk (scheme (O := E) l))
    (conradTargetGroup (A := A) (O := E) R) f₀ hf₀
  let e₀ := conradMuHomEquiv (A := A) R l (ρ a) haE huE
  let e := conradMuHomEquiv (A := A) R l a ha hu
  obtain ⟨F, hF⟩ := conradCyclicCharacterLift R l ρ comparison_of_upstream hρ (e₀.symm F₀)
  let f := (e F).hom.hom
  have hf : letI := schemeGroup l a ha hu
      letI := IntegralCyclicScheme.targetGroup (A := A) R O
      IsMonHom f := (e F).hom.isMonHom_hom
  have hscalar : (scalarMap l ρ.toRingHom).comp (splitMuCoordinates R l f) =
      splitMuCoordinates R l f₀ := by
    apply RingHom.ext
    intro r
    apply (muPolynomialEquiv (A := E) l).injective
    have h₀ := conradMuHomEquiv_coordinates (A := A) R l (ρ a) haE huE (e₀.symm F₀) r
    change muPolynomialEquiv l (splitMuCoordinates R l (e₀ (e₀.symm F₀)).hom.hom r) = _ at h₀
    rw [Equiv.apply_symm_apply] at h₀
    change muPolynomialEquiv l (scalarMap l ρ.toRingHom (splitMuCoordinates R l f r)) =
      muPolynomialEquiv l (splitMuCoordinates R l f₀ r)
    let mapCoefficients := MonoidAlgebra.mapAlgHom (Multiplicative (ZMod l)) ρ
    have h₁ := conradMuHomEquiv_coordinates (A := A) R l a ha hu F r
    exact (muPolynomialEquiv_natural l ρ (splitMuCoordinates R l f r)).trans
      ((congrArg mapCoefficients h₁).trans ((hF r).trans h₀.symm))
  refine ⟨f, hf, hscalar, fun c => ?_⟩
  apply (coordinatesEquiv R).injective
  apply AlgHom.ext
  intro r
  change coordinates (A := A) R (affineMap ρ ≫ reducedKernelmuEval l a ha hu R f c) r =
    coordinates (A := A) R (reducedKernelmuEval l (ρ a) haE huE R f₀ c) r
  rw [coordinates_comp (A := A) R ρ (reducedKernelmuEval l a ha hu R f c), AlgHom.comp_apply]
  have hevalO := reduced_kernelmu_eval_coordinates (A := A) l a ha hu R f c r
  have hevalE := reduced_kernelmu_eval_coordinates (A := A) l (ρ a) haE huE R f₀ c r
  have hlabel := labelledSplitting_scalar l a ha hu ρ.toRingHom (splitMuCoordinates R l f r) ⟨c⟩
  have hcoeff := congrArg (fun w => labelledSplitting l (ρ a) haE huE w ⟨c⟩)
    (RingHom.congr_fun hscalar r)
  exact (congrArg ρ hevalO).trans (hlabel.trans (hcoeff.trans hevalE.symm))

end LocalDensityMass.Manuscript.Section05
