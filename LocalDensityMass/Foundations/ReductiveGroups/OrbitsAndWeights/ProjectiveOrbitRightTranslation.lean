import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.LinearAlgebra.Unimodular
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality

/-! # Right translation of a retained projective orbit

Moving the retained vector by a rational group point precomposes its
projective orbit map with right translation of the group scheme.
The comparison of global homogeneous coordinates uses the convolution
of the universal point with the constant point on its right.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitRightTranslation

universe u

/-- The translate of a unimodular vector is unimodular by the action of the inverse. -/
theorem unimodular_of_group_action {R M P : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] [Group P] (ρ : P →* Module.End R M) (g : P) {m : M}
    (hm : Module.IsUnimodular R m) : Module.IsUnimodular R (ρ g m) := by
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hm
  refine Module.isUnimodular_iff.mpr ⟨φ.comp (ρ g⁻¹), ?_⟩
  change φ ((ρ g⁻¹ * ρ g) m) = 1
  rw [← map_mul, inv_mul_cancel, map_one]
  exact hφ

/-- Precomposition with the spectrum of a ring equivalence preserves the full image. -/
theorem range_specMap_ringEquiv_comp {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) {Y : Scheme.{u}} (f : Spec (.of A) ⟶ Y) :
    Set.range (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ f) = Set.range f := by
  change Set.range (f ∘ PrimeSpectrum.comap e.toRingHom) = _
  exact (PrimeSpectrum.comapEquiv e.symm).surjective.range_comp _

open scoped TensorProduct
open TauCeti TauCeti.Comodule WithConv

section Coordinates

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- Right translation of a matrix coefficient acts on its vector. -/
theorem rightTranslationAlgEquiv_matrixCoefficient (g : WithConv (H →ₐ[R] R))
    (φ : Module.Dual R M) (m : M) :
    HopfAlgebra.rightTranslationAlgEquiv g (matrixCoefficient (C := H) φ m) =
      matrixCoefficient (C := H) φ (basePointsRepresentation M g m) := by
  let c := AlgHom.mapValue (H := H) (Algebra.ofId R H) g
  have hconst : endOfPoint M c.ofConv = (basePointsRepresentation M g).baseChange H := by
    apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext'
    intro a n
    simpa only [c, LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul] using
      endOfPoint_mapValue_algebraOfId_tmul (A := H) g a n
  have h := LinearMap.congr_fun
    (endOfPoint_convMul M (toConv (AlgHom.id R H)) c) ((1 : H) ⊗ₜ[R] m)
  rw [LinearMap.comp_apply, hconst, LinearMap.baseChange_tmul] at h
  have heval := congrArg (fun z ↦ TauCeti.Module.Dual.baseChangeEvaluation
    (R := R) (M := M) (A := H) ((1 : H) ⊗ₜ[R] φ) z) h
  rw [← HopfAlgebra.toConv_rightTranslationAlgEquiv g] at heval
  simpa only [ofConv_toConv, baseChangeEvaluation_endOfPoint_tmul, one_mul,
    AlgHom.id_apply, AlgEquiv.coe_toAlgHom] using heval

/-- Right translation pulls back the homogeneous coordinates to those
of the translated vector. -/
theorem rightTranslationAlgEquiv_comp_orbitCoordinates
    (g : WithConv (H →ₐ[R] R)) (m : M) :
    (HopfAlgebra.rightTranslationAlgEquiv g).toAlgHom.comp (orbitCoordinates (H := H) m) =
      orbitCoordinates (H := H) (basePointsRepresentation M g m) := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun φ ↦ ?_)
  change HopfAlgebra.rightTranslationAlgEquiv g
      (orbitCoordinates (H := H) m (SymmetricAlgebra.ι R (Module.Dual R M) φ)) =
    orbitCoordinates (H := H) (basePointsRepresentation M g m)
      (SymmetricAlgebra.ι R (Module.Dual R M) φ)
  simpa only [orbitCoordinates_ι] using rightTranslationAlgEquiv_matrixCoefficient g φ m

end Coordinates

section Scheme

variable {R H M : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M] [Module.Finite R M]
  [Module.Projective R M]

/-- The projective orbit precomposed by right translation is the
projective orbit map of the translated vector. -/
theorem projectiveOrbitMap_rightTranslation (g : WithConv (H →ₐ[R] R))
    (m : M) (hm : Module.IsUnimodular R m) :
    Spec.map (CommRingCat.ofHom (HopfAlgebra.rightTranslationAlgEquiv g).toAlgHom.toRingHom) ≫
        projectiveOrbitMap (H := H) m hm =
      projectiveOrbitMap (H := H) (basePointsRepresentation M g m)
        (unimodular_of_group_action (basePointsRepresentation M) g hm) := by
  simp only [projectiveOrbitMap_def, Proj.fromOfGlobalSections_naturality]
  congr 1
  apply RingHom.ext
  intro s
  have hnat := congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (HopfAlgebra.rightTranslationAlgEquiv g).toAlgHom.toRingHom))
  have hnat' := DFunLike.congr_fun hnat (orbitCoordinates (H := H) m s)
  have hcoord := AlgHom.congr_fun (rightTranslationAlgEquiv_comp_orbitCoordinates g m) s
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply] at hnat' hcoord ⊢
  rw [← hnat', hcoord]

/-- The full image of the projective orbit is independent of the rational
translate chosen as its starting vector. -/
theorem range_projectiveOrbitMap_basePointsRepresentation (g : WithConv (H →ₐ[R] R))
    (m : M) (hm : Module.IsUnimodular R m) :
    Set.range (projectiveOrbitMap (H := H) (basePointsRepresentation M g m)
        (unimodular_of_group_action (basePointsRepresentation M) g hm)) =
      Set.range (projectiveOrbitMap (H := H) m hm) := by
  rw [← projectiveOrbitMap_rightTranslation g m hm]
  exact range_specMap_ringEquiv_comp (HopfAlgebra.rightTranslationAlgEquiv g).toRingEquiv
    (projectiveOrbitMap (H := H) m hm)

end Scheme

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitRightTranslation
