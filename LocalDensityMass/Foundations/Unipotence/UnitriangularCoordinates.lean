import LocalDensityMass.Foundations.Unipotence.UnitriangularPoints
import LocalDensityMass.Foundations.Unipotence.UnitriangularGLObject
import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction

/-! Finite equations define the upper-unitriangular closed GL subscheme.
Its quotient represents both inverse arrays on every receiving algebra. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.Unitriangular
variable (A : Type u) [CommRing A] (n : ℕ)
abbrev GLRing := NaiveOrthogonal.Ring (0 : Matrix (Fin n) (Fin n) A)
abbrev Equation := {e : NaiveOrthogonal.Variable n // e.2.2 ≤ e.2.1}

def coefficient (e : NaiveOrthogonal.Variable n) : GLRing A n :=
  Ideal.Quotient.mk _ (MvPolynomial.X e)
def equation (e : Equation n) : GLRing A n :=
  coefficient A n e.val - (if e.val.2.1 = e.val.2.2 then 1 else 0)
def ideal : Ideal (GLRing A n) := Ideal.span (Set.range (equation A n))
abbrev Ring := GLRing A n ⧸ ideal A n

def quotient : GLRing A n →ₐ[A] Ring A n := Ideal.Quotient.mkₐ A _

theorem equation_zero (e : Equation n) : quotient A n (equation A n e) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨e,rfl⟩)

variable {A n} {T S : Type u} [CommRing T] [Algebra A T] [CommRing S] [Algebra A S]
/-- Point values kill the full closed-subscheme ideal. -/
theorem lift_equation (x : Point A n T) (e : Equation n) :
    NaiveOrthogonal.lift 0 x.val (equation A n e) = 0 := by
  classical
  rcases e with ⟨⟨flag,i,j⟩,hji⟩
  cases flag
  · simp only [equation,coefficient,map_sub,NaiveOrthogonal.lift_forward]
    have h := x.property.1 i j hji
    by_cases hij : i = j <;> simpa [Matrix.one_apply,hij] using (sub_eq_zero.mpr h)
  · simp only [equation,coefficient,map_sub,NaiveOrthogonal.lift_inverse]
    have h := x.property.2 i j hji
    by_cases hij : i = j <;> simpa [Matrix.one_apply,hij] using (sub_eq_zero.mpr h)

/-- Both inverse arrays supply a map from the quotient algebra. -/
def lift (x : Point A n T) : Ring A n →ₐ[A] T :=
  Ideal.Quotient.liftₐ _ (NaiveOrthogonal.lift 0 x.val) (by
    have h : ideal A n ≤ RingHom.ker (NaiveOrthogonal.lift 0 x.val) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨e,rfl⟩
      exact lift_equation x e
    exact fun a ha => h ha)

theorem lift_comp (x : Point A n T) :
    (lift x).comp (quotient A n) = NaiveOrthogonal.lift 0 x.val := rfl

/-- Every quotient point recovers literal GL matrices and all constrained entries. -/
def ofHom (f : Ring A n →ₐ[A] T) : Point A n T := by
  let g := NaiveOrthogonal.represented (0 : Matrix (Fin n) (Fin n) A) (f.comp (quotient A n))
  refine ⟨g,?_,?_⟩
  · intro i j hji
    have h := congrArg f (equation_zero A n ⟨(false,i,j),hji⟩)
    change f (quotient A n (coefficient A n (false,i,j))) = _
    simpa [equation,Matrix.one_apply] using sub_eq_zero.mp (by simpa [equation] using h)
  · intro i j hji
    have h := congrArg f (equation_zero A n ⟨(true,i,j),hji⟩)
    change f (quotient A n (coefficient A n (true,i,j))) = _
    simpa [equation,Matrix.one_apply] using sub_eq_zero.mp (by simpa [equation] using h)

/-- Exact representation on ALL commutative algebras, zero/nonreduced included. -/
def represented : (Ring A n →ₐ[A] T) ≃ Point A n T where
  toFun := ofHom
  invFun := lift
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    change NaiveOrthogonal.lift 0 (NaiveOrthogonal.represented 0 (f.comp (quotient A n))) = _
    exact (NaiveOrthogonal.represented 0).symm_apply_apply _
  right_inv x := by
    apply Subtype.ext
    exact NaiveOrthogonal.represented_lift 0 x.val

theorem represented_natural (φ : T →ₐ[A] S) (f : Ring A n →ₐ[A] T) :
    represented (φ.comp f) = pointMap φ (represented f) := by
  apply Subtype.ext
  exact NaiveOrthogonal.represented_natural 0 φ (f.comp (quotient A n))

/-- Literal finite-type coordinate algebra, with no nonzero-ring requirement. -/
theorem finiteType : Algebra.FiniteType A (Ring A n) := inferInstance

variable (A n)

abbrev object : Over (NaiveOrthogonal.Base (A := A)) := AffineEtaleReduction.affine (A := A) (Ring A n)

/-- Whole closed subscheme inclusion in represented GL. -/
def inclusion : object A n ⟶ glObject A n := AffineEtaleReduction.affineMap (quotient A n)

theorem inclusion_closed : IsClosedImmersion (inclusion A n).left :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
/-- Whole affine factor square for the literal unitriangular quotient,
proved before inserting any large universal coordinate point. -/
theorem affineMap_lift_factor {T : Type u} [CommRing T] [Algebra A T]
    (x : Point A n T) :
    AffineEtaleReduction.affineMap (lift x) ≫ inclusion A n =
      AffineEtaleReduction.affineMap (NaiveOrthogonal.lift 0 x.val) := by
  dsimp only [inclusion]
  have e := AffineEtaleReduction.affineMap_comp
    (A := A) (T := GLRing A n) (U := Ring A n) (V := T)
    (quotient A n) (lift x)
  have h := congrArg (fun f : GLRing A n →ₐ[A] T => AffineEtaleReduction.affineMap f)
    (lift_comp x)
  exact e.symm.trans h

end LocalDensityMass.Unitriangular
