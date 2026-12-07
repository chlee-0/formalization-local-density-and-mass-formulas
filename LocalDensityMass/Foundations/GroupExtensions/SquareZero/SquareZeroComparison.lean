import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroAffineEvaluation
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroCobar
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernel

/-! The exact affine comparison used with Example B.2.1 and Corollary B.2.6.
Here the cochains use the indicated tensor powers of the special-fibre algebra
and the adjoint coefficient comodule. See Conrad, Appendix B, pp. 286–287
(Proposition B.2.5 and Corollary B.2.6), and the use of Corollary B.3.5 in
the proof of unipotence of the reduced kernel. The comparisons refer to the
kernel on the affine tests. In particular the faces refer to point
evaluations and to conjugation by a scheme lift of the prescribed reduction. -/

open scoped TensorProduct
open WithConv

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R B C : Type*} [CommRing A]
  [CommRing R] [HopfAlgebra A R] [CommRing B] [HopfAlgebra A B]
  [CommRing C] [Algebra A C]

/-- The group kernel on an affine test with base change along `A → A/J`. -/
abbrev FibreKernel (J : Ideal A) (R C : Type*) [CommRing R] [HopfAlgebra A R]
    [CommRing C] [Algebra A C] :=
  (AlgHom.mapValue (H := R) (reduceAlg (C := C) J)).ker

theorem mem_fibreKernel_iff (J : Ideal A) (p : Points A R C) :
    p ∈ FibreKernel J R C ↔ p ∈ ReductionKernel (extendedIdeal J) := by
  have h (q : Points A R (Fibre J C)) :
      AlgHom.mapValue (fibreQuotient J).toAlgHom q = 1 ↔ q = 1 := by
    rw [← (AlgHom.mapValue (H := R) (fibreQuotient J).toAlgHom).map_one,
      (AlgHom.mapValue_injective (fibreQuotient J).injective).eq_iff]
  have hcomp : (fibreQuotient J).toAlgHom.comp (reduceAlg J) =
      Ideal.Quotient.mkₐ A (extendedIdeal (C := C) J) :=
    AlgHom.ext (fibreQuotient_reduceAlg J)
  change AlgHom.mapValue (reduceAlg J) p = 1 ↔
    AlgHom.mapValue (Ideal.Quotient.mkₐ A (extendedIdeal J)) p = 1
  rw [← hcomp, AlgHom.mapValue_comp]
  exact (h _).symm

/-- Kernel points commute over any affine test, including tests that are not flat. -/
theorem fibreKernel_commute (J : Ideal A) (hJ : J ^ 2 = ⊥)
    {p q : Points A R C} (hp : p ∈ FibreKernel J R C) (hq : q ∈ FibreKernel J R C) :
    Commute p q := by
  let p' : ReductionKernel (A := A) (R := R) (extendedIdeal (C := C) J) :=
    ⟨p, (mem_fibreKernel_iff J p).mp hp⟩
  let q' : ReductionKernel (A := A) (R := R) (extendedIdeal (C := C) J) :=
    ⟨q, (mem_fibreKernel_iff J q).mp hq⟩
  change p * q = q * p
  apply ofConv_injective
  ext r
  rw [show p * q = p'.val * q'.val from rfl, show q * p = q'.val * p'.val from rfl,
    kernel_mul_apply _ (extendedIdeal_sq J hJ), kernel_mul_apply _ (extendedIdeal_sq J hJ),
    add_comm (p.ofConv r) (q.ofConv r)]

/-- Use `J/J²` with its canonical `A/J`-module structure for the coefficient ideal. -/
abbrev SquareZeroCoefficient (J : Ideal A) (R : Type*) [CommRing R] [HopfAlgebra A R] :=
  LieCoefficient (A ⧸ J) (Fibre J R) J.Cotangent

section
variable [Algebra.Smooth A R]

/-- The differential from constants for the adjoint square-zero coefficient. -/
abbrev squareZeroD0 (J : Ideal A) (f₀ : Fibre J R →ₐc[A ⧸ J] Fibre J B) :=
  cobarD0 (K := A ⧸ J) (B := Fibre J B) (V := SquareZeroCoefficient J R)
    (coefficientComodule (J := J.Cotangent) f₀)

/-- The differential from degree one for the adjoint square-zero coefficient. -/
abbrev squareZeroD1 (J : Ideal A) (f₀ : Fibre J R →ₐc[A ⧸ J] Fibre J B) :=
  cobarD1 (K := A ⧸ J) (B := Fibre J B) (V := SquareZeroCoefficient J R)
    (coefficientComodule (J := J.Cotangent) f₀)

/-- The differential from degree two for the adjoint square-zero coefficient. -/
abbrev squareZeroD2 (J : Ideal A) (f₀ : Fibre J R →ₐc[A ⧸ J] Fibre J B) :=
  cobarD2 (K := A ⧸ J) (B := Fibre J B) (V := SquareZeroCoefficient J R)
    (coefficientComodule (J := J.Cotangent) f₀)

end

/-- For square-zero `J`, the chosen coefficient `J/J²` has underlying
`A)-module exactly `J`. -/
def squareZeroIdealCotangentEquiv (J : Ideal A) (hJ : J ^ 2 = ⊥) :
    J ≃ₗ[A] J.Cotangent :=
  LinearEquiv.ofBijective J.toCotangent ⟨fun x y h => by
    apply Subtype.ext
    exact sub_eq_zero.mp (by simpa only [hJ, Ideal.mem_bot] using J.toCotangent_eq.mp h),
    J.toCotangent_surjective⟩

/-- Scalar evaluation of an infinitesimal constant point. -/
def constantPoint (m : Points A R A) : Points A R C :=
  AlgHom.mapValue (Algebra.ofId A C) m

/-- Degree 0 through degree 3 of the affine tensor–kernel comparison. The last
three fields are the alternating coface identities under this comparison, with
`d⁰m(x) = x.m - m`,
`d¹m(x,y) = x.m(y) - m(xy) + m(x)`, and
`d²c(x,y,z) = x.c(y,z) - c(xy,z) + c(x,yz) - c(x,y)`.
The positive factors follow these orders in the commutative kernel. -/
structure KernelCobarComparison (J : Ideal A) [Algebra.Smooth A R]
    (f₀ : Fibre J R →ₐc[A ⧸ J] Fibre J B) where
  e0 : Multiplicative (SquareZeroCoefficient J R) ≃* FibreKernel J R A
  e1 : Multiplicative (SquareZeroCoefficient J R ⊗[A ⧸ J] Fibre J B) ≃* FibreKernel J R B
  e2 : Multiplicative (SquareZeroCoefficient J R ⊗[A ⧸ J]
      (Fibre J B ⊗[A ⧸ J] Fibre J B)) ≃* FibreKernel J R (B ⊗[A] B)
  e3 : Multiplicative (SquareZeroCoefficient J R ⊗[A ⧸ J]
      (Fibre J B ⊗[A ⧸ J] (Fibre J B ⊗[A ⧸ J] Fibre J B))) ≃*
      FibreKernel J R (B ⊗[A] (B ⊗[A] B))
  d0 : ∀ (f : Points A R B),
    AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀) →
    ∀ m : SquareZeroCoefficient J R,
    (e1 (Multiplicative.ofAdd (squareZeroD0 J f₀ m))).val =
      (f * constantPoint (e0 (Multiplicative.ofAdd m)).val * f⁻¹) *
        (constantPoint (e0 (Multiplicative.ofAdd m)).val)⁻¹
  d1 : ∀ (f : Points A R B),
    AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀) →
    ∀ m : SquareZeroCoefficient J R ⊗[A ⧸ J] Fibre J B,
      let x := first (A := A) (B := B)
      let y := second (A := A) (B := B)
      let F := eval f x
      let q := (e1 (Multiplicative.ofAdd m)).val
      (e2 (Multiplicative.ofAdd (squareZeroD1 J f₀ m))).val =
        (F * eval q y * F⁻¹) * (eval q (x * y))⁻¹ * eval q x
  d2 : ∀ (f : Points A R B),
    AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀) →
    ∀ c : SquareZeroCoefficient J R ⊗[A ⧸ J] (Fibre J B ⊗[A ⧸ J] Fibre J B),
      let x := tripleFirst (A := A) (B := B)
      let y := tripleSecond (A := A) (B := B)
      let z := tripleThird (A := A) (B := B)
      let F := eval f x
      let q := (e2 (Multiplicative.ofAdd c)).val
      (e3 (Multiplicative.ofAdd (squareZeroD2 J f₀ c))).val =
        (F * evalPair q y z * F⁻¹) * (evalPair q (x * y) z)⁻¹ *
          evalPair q x (y * z) * (evalPair q x y)⁻¹

end
end LocalDensityMass.Foundations.ConradB35
