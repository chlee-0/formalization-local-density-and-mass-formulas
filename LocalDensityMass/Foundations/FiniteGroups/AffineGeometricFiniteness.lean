import LocalDensityMass.Foundations.AffineGeometry.Points.AffineClosurePointLifts
import LocalDensityMass.Geometry.Kernel.Quotients.ResidualKernelQuotient
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineClosedFieldPointsBasic

/-! Closed-field point lifting and whole-coordinate finiteness.
Nilpotence detection retains the entire finite-type algebra. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass.AffineGeometricFinite
attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [Field k]

/-- Closure-valued evaluations detect nilpotence, without reducedness. -/
theorem nilpotent_of_closure_points_zero {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (r : R)
    (h : ∀ φ : R →ₐ[k] AlgebraicClosure k, φ r = 0) : IsNilpotent r := by
  letI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have hr : r ∈ (⊥ : Ideal R).radical := by
    rw [Ideal.radical_eq_jacobson,Ideal.jacobson,Ideal.mem_sInf]
    intro M hM
    letI : M.IsMaximal := hM.2
    let T := R ⧸ M
    letI : Field T := Ideal.Quotient.field M
    letI : Module.Finite k T := finite_of_finite_type_of_isJacobsonRing k T
    let τ : T →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
    have hz := h (τ.comp (Ideal.Quotient.mkₐ k M))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (τ.injective (hz.trans (map_zero τ).symm))
  obtain ⟨n,hn⟩ := hr
  exact ⟨n,Ideal.mem_bot.mp hn⟩

/-- Finitely many geometric points imply finiteness of the whole algebra.
Products of minimal polynomials and nilpotent powers include nilpotents. -/
theorem finite_of_finite_closure_points {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [Finite (R →ₐ[k] AlgebraicClosure k)] : Module.Finite k R := by
  classical
  letI := Fintype.ofFinite (R →ₐ[k] AlgebraicClosure k)
  have hi (r : R) : IsIntegral k r := by
    let p : Polynomial k := ∏ φ : R →ₐ[k] AlgebraicClosure k, minpoly k (φ r)
    have hp : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun φ _ =>
      minpoly.monic (Algebra.IsIntegral.isIntegral (φ r)))
    have hn : IsNilpotent (Polynomial.aeval r p) := nilpotent_of_closure_points_zero _ (by
      intro φ
      rw [← Polynomial.aeval_algHom_apply φ r p]
      dsimp only [p]
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ φ) (minpoly.aeval k (φ r)))
    obtain ⟨n,hn⟩ := hn
    exact ⟨p^n,hp.pow n,by
      change Polynomial.aeval r (p^n) = 0
      rw [map_pow,hn]⟩
  letI : Algebra.IsIntegral k R := ⟨hi⟩
  exact Algebra.IsIntegral.finite

variable [IsAlgClosed k]

end LocalDensityMass.AffineGeometricFinite

namespace LocalDensityMass.AffineGeometricFinite
open CategoryTheory.Limits
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]


/-- Finite geometric points give the whole affine scheme a
finite coordinate algebra, without a reducedness or dimension certificate. -/
theorem global_finite_of_finite_closure_points
    (G : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine G.left] [LocallyOfFiniteType G.hom]
    [Finite (AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶ G)] :
    Module.Finite k (NaiveOrthogonal.globalRing G) := by
  let R := NaiveOrthogonal.globalRing G
  letI := ComponentAffine.globalFiniteType G
  letI : Finite (R →ₐ[k] AlgebraicClosure k) := Finite.of_injective
    (fun φ => AffineEtaleReduction.affineMap φ ≫ (ComponentAffine.globalIso G).inv) (by
      intro φ ψ h
      have he := (cancel_mono (ComponentAffine.globalIso G).inv).mp h
      exact (AffineEtaleReduction.coordinatesEquiv R).symm.injective he)
  exact finite_of_finite_closure_points

/-- A surjection whose values are determined by finite labels has a
finite target. This does not assert a homomorphic section or scheme factor. -/
theorem finite_of_finite_labels {P K C : Type u} [Finite C]
    (f : P → K) (hf : Function.Surjective f) (c : P → C)
    (hc : ∀ p q, c p = c q → f p = f q) : Finite K := by
  classical
  choose s hs using hf
  exact Finite.of_injective (fun x => c (s x)) (fun x y h =>
    (hs x).symm.trans ((hc _ _ h).trans (hs y)))

/-- Whole finite global coordinates yield the finite structure map. -/
theorem scheme_finite_of_global_finite
    (G : Over (NaiveOrthogonal.Base (A := k))) [IsAffine G.left]
    [Module.Finite k (NaiveOrthogonal.globalRing G)] : IsFinite G.hom := by
  let R := NaiveOrthogonal.globalRing G
  have hf : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    (IsFinite.SpecMap_iff _).mpr
      (RingHom.finite_algebraMap.mpr inferInstance)
  letI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k R))) := hf
  have he : (ComponentAffine.globalIso G).hom.left ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)) = G.hom := (ComponentAffine.globalIso G).hom.w
  have hcomp : IsFinite ((ComponentAffine.globalIso G).hom.left ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R))) := inferInstance
  exact he ▸ hcomp


end LocalDensityMass.AffineGeometricFinite
