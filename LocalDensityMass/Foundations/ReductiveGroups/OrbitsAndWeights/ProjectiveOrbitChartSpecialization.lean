import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ChartFibers
import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic

/-! Specialization on one linear chart of the projective orbit. -/

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open TauCeti TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitChartSpecialization

universe u

variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M]

local notation "Sym" => SymmetricAlgebra k (Module.Dual k M)
local notation "𝒮" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)
local notation "coordinate" => SymmetricAlgebra.ι k (Module.Dual k M)

private def chartCurve (F : Sym →ₐ[k] Polynomial k) (ψ : Module.Dual k M)
    (hψ : F (coordinate ψ) = 1) :
    Spec (.of (Polynomial k)) ⟶ Proj 𝒮 :=
  Spec.map (CommRingCat.ofHom (Away.lift 𝒮 F.toRingHom
    (show IsUnit (F (coordinate ψ)) from hψ.symm ▸ (isUnit_one : IsUnit (1 : Polynomial k))))) ≫
    Proj.awayι 𝒮 (coordinate ψ)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k M) ψ) one_pos

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Comodule k H M] [Module.Finite k M]

/-- A change of value ring on the normalized chart agrees with the orbit morphism when their degree-one coordinates differ by a common unit. -/
private theorem chartCurve_comp_eq_orbitMap {A : Type u} [CommRing A] [Algebra k A]
    (F : Sym →ₐ[k] Polynomial k) (ψ : Module.Dual k M) (hψ : F (coordinate ψ) = 1)
    (j : Polynomial k →ₐ[k] A) (g : H →ₐ[k] A)
    (m : M) (hm : Module.IsUnimodular k m) (c : Aˣ)
    (h : ∀ φ : Module.Dual k M,
      g (matrixCoefficient (C := H) φ m) = c * j (F (coordinate φ))) :
    Spec.map (CommRingCat.ofHom j.toRingHom) ≫ chartCurve F ψ hψ =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ projectiveOrbitMap (H := H) m hm := by
  have hj : IsUnit ((j.comp F) (coordinate ψ)) := by
    change IsUnit (j (F (coordinate ψ)))
    rw [hψ, map_one]
    exact isUnit_one
  have hg : IsUnit (g (matrixCoefficient (C := H) ψ m)) := by
    rw [h ψ, hψ, map_one, mul_one]
    exact c.isUnit
  have hg' : IsUnit ((g.comp (orbitCoordinates (H := H) m)) (coordinate ψ)) := by
    rwa [AlgHom.comp_apply, orbitCoordinates_ι]
  rw [projectiveOrbitMap_SpecMap_eq_awayLift m hm g ψ hg]
  unfold chartCurve
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    RingHom.comp_homogeneousLocalizationAwayLift]
  apply (Proj.SpecMap_awayLift_awayι_eq_iff (j.comp F).toRingHom
    (g.comp (orbitCoordinates (H := H) m)).toRingHom
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k M) ψ)
    hj hg').mpr
  refine ⟨c, fun n f hf => ?_⟩
  exact AlgHom.apply_eq_pow_mul_of_forall_ι_eq (j.comp F)
    (g.comp (orbitCoordinates (H := H) m)) (c : A)
    (fun φ => by simpa only [AlgHom.comp_apply, orbitCoordinates_ι] using h φ) hf

private theorem chartCurve_zero_mem_closure {K : Type u} [Field K] [Algebra k K]
    (F : Sym →ₐ[k] Polynomial k) (ψ : Module.Dual k M) (hψ : F (coordinate ψ) = 1)
    (j : Polynomial k →ₐ[k] K) (hinj : Function.Injective j)
    (m : M) (hm : Module.IsUnimodular k m) (g : H →ₐ[k] K) (c : Kˣ)
    (h : ∀ φ : Module.Dual k M,
      g (matrixCoefficient (C := H) φ m) = c * j (F (coordinate φ))) :
    chartCurve F ψ hψ (AlgHom.kernelPoint (Polynomial.aeval (0 : k))) ∈
      closure (Set.range (projectiveOrbitMap (H := H) m hm)) := by
  let γ := chartCurve F ψ hψ
  let q := projectiveOrbitMap (H := H) m hm
  let z : PrimeSpectrum (Polynomial k) := ⟨⊥, inferInstance⟩
  have hj : Spec.map (CommRingCat.ofHom j.toRingHom) (IsLocalRing.closedPoint K) = z := by
    apply PrimeSpectrum.ext
    change Ideal.comap j.toRingHom (IsLocalRing.maximalIdeal K) = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact Ideal.comap_bot_of_injective j.toRingHom hinj
  have hz : γ z ∈ Set.range q := by
    have he := congrArg (fun f : Spec (.of K) ⟶ Proj 𝒮 =>
      f (IsLocalRing.closedPoint K)) (chartCurve_comp_eq_orbitMap F ψ hψ j g m hm c h)
    change γ (Spec.map (CommRingCat.ofHom j.toRingHom) (IsLocalRing.closedPoint K)) =
      q (Spec.map (CommRingCat.ofHom g.toRingHom) (IsLocalRing.closedPoint K)) at he
    rw [hj] at he
    exact ⟨_, he.symm⟩
  have hclosed : IsClosed (γ ⁻¹' closure (Set.range q)) := isClosed_closure.preimage γ.continuous
  have hsub : closure ({z} : Set (Spec (.of (Polynomial k)))) ⊆ γ ⁻¹' closure (Set.range q) :=
    closure_minimal (Set.singleton_subset_iff.mpr (subset_closure hz)) hclosed
  have hgen : closure ({z} : Set (Spec (.of (Polynomial k)))) = Set.univ := by
    exact (PrimeSpectrum.closure_singleton z).trans PrimeSpectrum.zeroLocus_bot
  exact hsub (by rw [hgen]; exact Set.mem_univ _)

/-- The counit point of the special vector lies in the closure of
the projective orbit, if the normalized polynomial coordinates agree
with an orbit point over an injective field extension up to a common unit. -/
theorem counitPoint_mem_closure_of_polynomialCoordinates {K : Type u}
    [Field K] [Algebra k K]
    (m : M) (hm : Module.IsUnimodular k m) (v : M) (hv : Module.IsUnimodular k v)
    (F : Sym →ₐ[k] Polynomial k) (ψ : Module.Dual k M) (hψ : F (coordinate ψ) = 1)
    (hz : ∀ φ : Module.Dual k M, Polynomial.aeval (0 : k) (F (coordinate φ)) = φ v)
    (j : Polynomial k →ₐ[k] K) (hinj : Function.Injective j) (g : H →ₐ[k] K) (c : Kˣ)
    (h : ∀ φ : Module.Dual k M,
      g (matrixCoefficient (C := H) φ m) = c * j (F (coordinate φ))) :
    projectiveOrbitMap (H := H) v hv
        (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
      closure (Set.range (projectiveOrbitMap (H := H) m hm)) := by
  have hs : ∀ φ : Module.Dual k M,
      Bialgebra.counitAlgHom k H (matrixCoefficient (C := H) φ v) =
        ((1 : kˣ) : k) * Polynomial.aeval (0 : k) (F (coordinate φ)) := by
    intro φ
    rw [Units.val_one, one_mul, hz φ]
    simpa only [Bialgebra.counitAlgHom_apply] using (counit_matrixCoefficient (C := H) φ v)
  have he := congrArg (fun f : Spec (.of k) ⟶ Proj 𝒮 => f (⊥ : PrimeSpectrum k))
    (chartCurve_comp_eq_orbitMap F ψ hψ (Polynomial.aeval (0 : k))
      (Bialgebra.counitAlgHom k H) v hv 1 hs)
  change chartCurve F ψ hψ (AlgHom.kernelPoint (Polynomial.aeval (0 : k))) =
    projectiveOrbitMap (H := H) v hv (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) at he
  rw [← he]
  exact chartCurve_zero_mem_closure F ψ hψ j hinj m hm g c h

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitChartSpecialization
