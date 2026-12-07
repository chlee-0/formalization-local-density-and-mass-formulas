module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-! Coordinate rings of literal polynomial equations over arbitrary algebras. -/
noncomputable section
namespace LocalDensityMass.PolynomialEquations
variable {A : Type*} [CommRing A] {σ ρ : Type*}

abbrev Ring (p : ρ → MvPolynomial σ A) :=
  MvPolynomial σ A ⧸ Ideal.span (Set.range p)

/-- Solutions, including over the zero algebra. -/
def Solution (p : ρ → MvPolynomial σ A) (T : Type*) [CommRing T] [Algebra A T] :=
  { x : σ → T // ∀ r, MvPolynomial.aeval x (p r) = 0 }

variable (p : ρ → MvPolynomial σ A) {T : Type*} [CommRing T] [Algebra A T]

def lift (x : Solution p T) : Ring p →ₐ[A] T :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x.val) <| by
    have h : Ideal.span (Set.range p) ≤ RingHom.ker (MvPolynomial.aeval x.val) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨r, rfl⟩
      exact x.property r
    exact fun a ha => h ha

@[simp] theorem lift_mk (x : Solution p T) (f : MvPolynomial σ A) :
    lift p x (Ideal.Quotient.mk _ f) = MvPolynomial.aeval x.val f := by
  rfl

def points (f : Ring p →ₐ[A] T) : Solution p T :=
  ⟨fun s => f (Ideal.Quotient.mk _ (MvPolynomial.X s)), by
    intro r
    have he : MvPolynomial.aeval (fun s => f (Ideal.Quotient.mk _ (MvPolynomial.X s))) =
        f.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range p))) := by
      apply MvPolynomial.algHom_ext
      intro s
      simp
    rw [he, AlgHom.comp_apply]
    have hz : Ideal.Quotient.mk (Ideal.span (Set.range p)) (p r) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨r, rfl⟩)
    simp only [Ideal.Quotient.mkₐ_eq_mk, hz, map_zero]⟩

/-- The quotient represents precisely its equations, without field or flatness assumptions. -/
def represented : (Ring p →ₐ[A] T) ≃ Solution p T where
  toFun := points p
  invFun := lift p
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro s
    change lift p (points p f) (Ideal.Quotient.mk _ (MvPolynomial.X s)) =
      f (Ideal.Quotient.mk _ (MvPolynomial.X s))
    rw [lift_mk]
    simp only [MvPolynomial.aeval_X, points]
  right_inv x := by
    apply Subtype.ext
    funext s
    simp [points]

/-- Changing the coefficient algebra changes solutions by literal evaluation. -/
theorem represented_natural {U : Type*} [CommRing U] [Algebra A U]
    (φ : T →ₐ[A] U) (f : Ring p →ₐ[A] T) (s : σ) :
    (represented p (φ.comp f)).val s = φ ((represented p f).val s) := rfl
end LocalDensityMass.PolynomialEquations
