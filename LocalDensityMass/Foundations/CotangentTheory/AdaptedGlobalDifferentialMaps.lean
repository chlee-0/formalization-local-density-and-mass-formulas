import LocalDensityMass.Geometry.Smoothening.AdaptedGlobalSuccessorCotangent

/-! The adapted identity comparison retains the global recursive-step
 differential, with points and all coefficient maps. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
universe u
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
/-- Equality of counits transports augmented modules without replacing
any coordinate differentials. -/
def pointEquiv (ε η : R →ₐ[A] A) (h : ε = η) : Module R ε ≃ₗ[A] Module R η := by
  cases h
  exact LinearEquiv.refl A _

theorem pointEquiv_d (ε η : R →ₐ[A] A) (h : ε = η) (r : R) :
    pointEquiv ε η h (d R ε r) = d R η r := by
  cases h
  rfl
end LocalDensityMass.AffineEtaleReduction.IdentityDifferential

namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
universe u
variable {A E S : Type u} [CommRing A] [CommRing E] [CommRing S] [Algebra A E] [Algebra A S]
variable {ι ρ : Type*} {σ : Type} [Fintype ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
  (c : (σ ⊕ ρ) ↪ (σ ⊕ ι))
variable (ε : AffineDilatation.Presentation A E π g →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (presentation P.toPresentation π g).val
    (bareMinor (presentation P.toPresentation π g) c))))
  (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)

/-- The old coefficient differential at an equal integral point. -/
def oldDifferentialAt (η : E →ₐ[A] A) (hη : oldCounit π g ε = η) :
    IdentityDifferential.Module E η →ₗ[A]
      IdentityDifferential.Module S (CompleteJacobianChart.transportedCounit _ c ε hε e) :=
  IdentityDifferential.map E η _ (oldComparison P π g c e)
    ((oldComparison_counit P π g c ε hε e).trans hη)

omit [Fintype ι] in
/-- The map is the prior structured-block differential under the same
proved counit equality, with every differential retained. -/
theorem oldDifferentialAt_eq (η : E →ₐ[A] A) (hη : oldCounit π g ε = η) :
    oldDifferentialAt P π g c ε hε e η hη =
      (oldDifferential P π g c ε hε e).comp
        (IdentityDifferential.pointEquiv η (oldCounit π g ε) hη.symm).toLinearMap := by
  apply IdentityDifferential.linearMap_ext E η
  intro x
  simp only [oldDifferentialAt, oldDifferential, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, IdentityDifferential.pointEquiv_d, IdentityDifferential.map_d]

variable {T : Type u} [CommRing T] [Algebra A T]

omit [Fintype σ] [DecidableEq σ] in
/-- The raw point square restricts to its entire coefficient algebra. -/
theorem oldScalarPoint_square (f : AffineDilatation.Presentation A E π g →ₐ[A] T)
    (ηT : T →ₐ[A] A) (hf : ηT.comp f = ε) (η : E →ₐ[A] A)
    (hη : oldCounit π g ε = η) :
    ηT.comp (f.comp (AffineDilatation.baseMap A E π g)) = η := by
  rw [← AlgHom.comp_assoc, hf]
  exact hη

omit [Fintype ι] in
/-- The full-minor comparison composed with the old differential is the
raw coefficient differential. The minor disappears by its cotangent equivalence, with all old coordinates retained. -/
theorem successorDifferential_oldSquare
    (f : AffineDilatation.Presentation A E π g →ₐ[A] T)
    (ηT : T →ₐ[A] A) (hf : ηT.comp f = ε) (η : E →ₐ[A] A)
    (hη : oldCounit π g ε = η) :
    (CompleteJacobianChart.successorDifferential (presentation P.toPresentation π g)
      c ε hε f ηT hf e).comp (oldDifferentialAt P π g c ε hε e η hη) =
    IdentityDifferential.map E η ηT (f.comp (AffineDilatation.baseMap A E π g))
      (oldScalarPoint_square π g ε f ηT hf η hη) := by
  apply IdentityDifferential.linearMap_ext E η
  intro x
  simp only [LinearMap.comp_apply, oldDifferentialAt, IdentityDifferential.map_d, AlgHom.comp_apply]
  exact CompleteJacobianChart.successorDifferential_coefficient
    (presentation P.toPresentation π g) c ε hε f ηT hf e (AffineDilatation.baseMap A E π g x)


variable {V : Type*} [AddCommGroup V] [_root_.Module A V]
omit [Fintype ι] in
/-- A proved global square for the raw coefficient map composes with the
complete-minor old square on entire augmented modules. -/
theorem successorDifferential_globalOldSquare
    (f : AffineDilatation.Presentation A E π g →ₐ[A] T)
    (ηT : T →ₐ[A] A) (hf : ηT.comp f = ε) (η : E →ₐ[A] A)
    (hη : oldCounit π g ε = η)
    (z : IdentityDifferential.Module T ηT →ₗ[A] V)
    (q : IdentityDifferential.Module E η →ₗ[A] V)
    (hs : z.comp (IdentityDifferential.map E η ηT
      (f.comp (AffineDilatation.baseMap A E π g))
      (oldScalarPoint_square π g ε f ηT hf η hη)) = q) :
    (z.comp (CompleteJacobianChart.successorDifferential (presentation P.toPresentation π g)
      c ε hε f ηT hf e)).comp (oldDifferentialAt P π g c ε hε e η hη) = q := by
  rw [LinearMap.comp_assoc, successorDifferential_oldSquare]
  exact hs

end LocalDensityMass.LiteralDividedPresentation
