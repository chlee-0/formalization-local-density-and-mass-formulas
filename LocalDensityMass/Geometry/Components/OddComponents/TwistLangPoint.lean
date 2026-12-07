import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelLangSurjectivity
import LocalDensityMass.Geometry.Components.OddComponents.TwistIdentityPoint

/-! Lang's theorem applied to the identity kernel in `lem:auxiliary-plane-twist`.

Let M = multiHyperbolicSum D L t, let R be the same involution point and let q be the κ-point
`twistIdentityPoint` of the identity-kernel group (it exists under hm and the explicit premise
[R] = 1, and q * q = 1).
* `identityKernelClosurePoint` is the base change of a κ-point to a κ̄-point of the same
  identity-kernel group scheme (a monoid hom); its coordinates are the κ-coordinates mapped to κ̄.
* The q-power Frobenius of the same kernel scheme fixes every such base-changed point.
* Generic Lang step: at a terminal stage hm, for every κ-point q with q * q = 1, the proved
  kernel-scheme Lang surjectivity (`identityKernelSchemeLang_surjective`)
  gives a κ̄-point p with p⁻¹ * F p = q_κ̄. Then F p = p * q_κ̄ and F (F p) = p, so every
  coordinate x of p satisfies x ^ (card κ ^ 2) = x (p is F_{q²}-rational).
* `twistLangPoint_exists` applies this to the same twist identity point.
The paper's torsor statement, the transport of p to a κ-point of P through the residue
embedding, the smooth lifting of that point to an A-point of P, aP and [R] = ∏ c_i(M) stay
separate obligations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory

section Generic
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

local instance twistLangKappaAlgebra : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance twistLangKernelBaseRing : CommRing (L.identityKernelRing D m) := inferInstance
local instance twistLangKernelBaseAlgebra : Algebra κ (L.identityKernelRing D m) := inferInstance
local instance twistLangKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
local instance twistLangKernelObjectGroup : GrpObj (L.identityKernelObject D m) :=
  L.identityKernelGroup D m

/-- Base change of κ-points to κ̄-points of the same identity-kernel group scheme. -/
def identityKernelClosurePoint :
    (AffineEtaleReduction.affine (A := κ) κ ⟶ L.identityKernelObject D m) →*
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.identityKernelObject D m) :=
  AffineEtaleReduction.pointsMap (A := κ) (L.identityKernelRing D m) (Algebra.ofId κ (AlgebraicClosure κ))

/-- The coordinates of the base-changed point are the κ-coordinates mapped to κ̄. -/
theorem identityKernelClosurePoint_coordinates
    (q : AffineEtaleReduction.affine (A := κ) κ ⟶ L.identityKernelObject D m)
    (b : L.identityKernelRing D m) :
    AffineEtaleReduction.coordinates (L.identityKernelRing D m)
      (L.identityKernelClosurePoint D m q) b =
        algebraMap κ (AlgebraicClosure κ)
          (AffineEtaleReduction.coordinates (L.identityKernelRing D m) q b) := by
  exact congrArg (fun φ => φ b) (AffineEtaleReduction.coordinates_comp (A := κ)
    (L.identityKernelRing D m) (Algebra.ofId κ (AlgebraicClosure κ)) q)

/-- The q-power Frobenius of the same kernel scheme fixes every base-changed κ-point. -/
theorem identityKernelSchemeFrobenius_closurePoint
    (q : AffineEtaleReduction.affine (A := κ) κ ⟶ L.identityKernelObject D m) :
    L.identityKernelSchemeFrobenius D m (L.identityKernelClosurePoint D m q) =
      L.identityKernelClosurePoint D m q := by
  apply (AffineEtaleReduction.coordinatesEquiv (A := κ) (L.identityKernelRing D m)).injective
  apply AlgHom.ext
  intro b
  change AffineEtaleReduction.coordinates (L.identityKernelRing D m)
      (L.identityKernelSchemeFrobenius D m (L.identityKernelClosurePoint D m q)) b =
    AffineEtaleReduction.coordinates (L.identityKernelRing D m)
      (L.identityKernelClosurePoint D m q) b
  rw [identityKernelSchemeFrobenius_coordinates, identityKernelClosurePoint_coordinates,
    ← map_pow, FiniteField.pow_card]

variable [IsAdicComplete (maximalIdeal A) A]

/-- Generic Lang step: a square-one κ-point is a Lang value p⁻¹ * F p of a κ̄-point p, and then
F (F p) = p, so every coordinate of p is fixed by the q²-power map. -/
theorem identityKernelLang_closurePoint_square_one
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (q : AffineEtaleReduction.affine (A := κ) κ ⟶ L.identityKernelObject D m)
    (hq : q * q = 1) :
    ∃ p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.identityKernelObject D m,
      L.identityKernelSchemeLang D m p = L.identityKernelClosurePoint D m q ∧
      L.identityKernelSchemeFrobenius D m p = p * L.identityKernelClosurePoint D m q ∧
      L.identityKernelSchemeFrobenius D m (L.identityKernelSchemeFrobenius D m p) = p ∧
      ∀ b : L.identityKernelRing D m,
        (AffineEtaleReduction.coordinates (L.identityKernelRing D m) p b) ^ (Fintype.card κ ^ 2) =
          AffineEtaleReduction.coordinates (L.identityKernelRing D m) p b := by
  obtain ⟨p, hp⟩ := L.identityKernelSchemeLang_surjective D m hm
    (L.identityKernelClosurePoint D m q)
  have hp' : p⁻¹ * L.identityKernelSchemeFrobenius D m p =
      L.identityKernelClosurePoint D m q := hp
  have hF : L.identityKernelSchemeFrobenius D m p = p * L.identityKernelClosurePoint D m q := by
    rw [← hp', mul_inv_cancel_left]
  have hcc : L.identityKernelClosurePoint D m q * L.identityKernelClosurePoint D m q = 1 := by
    rw [← map_mul, hq, map_one]
  have hFF : L.identityKernelSchemeFrobenius D m (L.identityKernelSchemeFrobenius D m p) = p := by
    rw [hF, map_mul, hF, identityKernelSchemeFrobenius_closurePoint, mul_assoc, hcc, mul_one]
  refine ⟨p, hp, hF, hFF, fun b => ?_⟩
  have h : AffineEtaleReduction.coordinates (L.identityKernelRing D m)
      (L.identityKernelSchemeFrobenius D m (L.identityKernelSchemeFrobenius D m p)) b =
        AffineEtaleReduction.coordinates (L.identityKernelRing D m) p b := by
    rw [hFF]
  rw [identityKernelSchemeFrobenius_coordinates, identityKernelSchemeFrobenius_coordinates,
    ← pow_mul] at h
  rw [sq]
  exact h

end Generic

section Twist
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ)

local instance twistLangPointKappaAlgebra : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance twistLangPointKernelGroup :
    GrpObj ((multiHyperbolicSum D L t).identityKernelObject D m) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m

/-- Lang step for the same twist identity point q of R: a κ̄-point p of the identity-kernel group
with p⁻¹ * F p = q_κ̄, F p = p * q_κ̄, F (F p) = p and every coordinate fixed by the q²-power map. -/
theorem twistLangPoint_exists
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1) :
    ∃ p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
        (multiHyperbolicSum D L t).identityKernelObject D m,
      (multiHyperbolicSum D L t).identityKernelSchemeLang D m p =
        (multiHyperbolicSum D L t).identityKernelClosurePoint D m (twistIdentityPoint D L t m hm hR) ∧
      (multiHyperbolicSum D L t).identityKernelSchemeFrobenius D m p =
        p * (multiHyperbolicSum D L t).identityKernelClosurePoint D m
          (twistIdentityPoint D L t m hm hR) ∧
      (multiHyperbolicSum D L t).identityKernelSchemeFrobenius D m
        ((multiHyperbolicSum D L t).identityKernelSchemeFrobenius D m p) = p ∧
      ∀ b : (multiHyperbolicSum D L t).identityKernelRing D m,
        (AffineEtaleReduction.coordinates ((multiHyperbolicSum D L t).identityKernelRing D m) p b) ^
            (Fintype.card κ ^ 2) =
          AffineEtaleReduction.coordinates ((multiHyperbolicSum D L t).identityKernelRing D m) p b :=
  (multiHyperbolicSum D L t).identityKernelLang_closurePoint_square_one D m hm
    (twistIdentityPoint D L t m hm hR) (twistIdentityPoint_mul_self D L t m hm hR)

end Twist
end LocalDensityMass.BasedLattice
