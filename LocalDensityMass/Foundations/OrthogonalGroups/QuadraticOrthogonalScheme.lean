import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalCoordinates

/-! An affine finite-type scheme representing the entire quadratic
polynomial over every algebra. No characteristic-two bilinear shortcut. -/
noncomputable section
open Matrix Module TensorProduct CategoryTheory AlgebraicGeometry Opposite
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
    {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M)

abbrev Variable (r : ℕ) := NaiveOrthogonal.Variable r
abbrev Equation (r : ℕ) (M : Type u) := Sum (NaiveOrthogonal.Equation r) M

/-- Two inverse matrices and the full quadratic polynomial on every vector. -/
def equations : Equation r M → MvPolynomial (Variable r) A := fun e => match e with
  | .inl a => NaiveOrthogonal.equations (0 : Matrix (Fin r) (Fin r) A) a
  | .inr x => ScalarExtension.quadratic (T := MvPolynomial (Variable r) A) Q
      (Matrix.toLin (b.baseChange _) (b.baseChange _) NaiveOrthogonal.forward (1 ⊗ₜ[A] x)) -
        MvPolynomial.C (Q x)

def Ring : Type u := PolynomialEquations.Ring (equations b Q)
instance ringCommRing : CommRing (Ring b Q) :=
  inferInstanceAs (CommRing (PolynomialEquations.Ring (equations b Q)))
instance ringAlgebra : Algebra A (Ring b Q) :=
  inferInstanceAs (Algebra A (PolynomialEquations.Ring (equations b Q)))
variable {T U : Type u} [CommRing T] [Algebra A T] [CommRing U] [Algebra A U]

/-- Literal evaluation recovers the entire scalar-extended quadratic equation. -/
theorem evaluation_quadratic (z : Variable r → T) (x : M) :
    MvPolynomial.aeval z (equations b Q (.inr x)) =
      ScalarExtension.quadratic (T := T) Q
        (Matrix.toLin (b.baseChange T) (b.baseChange T)
          (fun j k => z (false,j,k)) (1 ⊗ₜ[A] x)) - algebraMap A T (Q x) := by
  change MvPolynomial.aeval z (_ - MvPolynomial.C (Q x)) = _
  rw [map_sub, MvPolynomial.aeval_C]
  rw [← ScalarExtension.quadratic_natural]
  rw [action_natural_tmul]
  have hm : (NaiveOrthogonal.forward (A := A) (n := r)).map
      (MvPolynomial.aeval z) = (fun j k => z (false,j,k)) := by
    ext j k
    simp [NaiveOrthogonal.forward]
  rw [hm]

/-- Every genuine full quadratic point satisfies the literal coordinate equations. -/
def solution (g : pointGroup b Q T) : PolynomialEquations.Solution (equations b Q) T :=
  ⟨NaiveOrthogonal.pointCoordinates 0 g.val, by
    intro e
    cases e with
    | inl a => exact (NaiveOrthogonal.solution 0 g.val).property a
    | inr x =>
      rw [evaluation_quadratic]
      change ScalarExtension.quadratic Q
        (NaiveOrthogonal.linearEquiv 0 (b.baseChange T) g.val (1 ⊗ₜ[A] x)) -
          algebraMap A T (Q x) = 0
      rw [g.property, ScalarExtension.quadratic_tmul]
      simp only [mul_one, sub_self]⟩

/-- All solutions construct both inverse matrices and preservation of the full form. -/
def ofSolution (z : PolynomialEquations.Solution (equations b Q) T) : pointGroup b Q T := by
  let g := NaiveOrthogonal.ofSolution (0 : Matrix (Fin r) (Fin r) A)
    ⟨z.val, fun a => z.property (.inl a)⟩
  refine ⟨g, ?_⟩
  have h : (ScalarExtension.quadratic (T := T) Q).comp
      (Matrix.toLin (b.baseChange T) (b.baseChange T) g.matrix) =
        ScalarExtension.quadratic (T := T) Q := by
    apply baseChange_ext
    intro x
    have hx := z.property (.inr x)
    rw [evaluation_quadratic] at hx
    change ScalarExtension.quadratic Q
      (Matrix.toLin (b.baseChange T) (b.baseChange T) g.matrix (1 ⊗ₜ[A] x)) = _
    rw [ScalarExtension.quadratic_tmul]
    have hx' := sub_eq_zero.mp hx
    change ScalarExtension.quadratic Q
      (Matrix.toLin (b.baseChange T) (b.baseChange T) g.matrix (1 ⊗ₜ[A] x)) =
        algebraMap A T (Q x) at hx'
    simpa only [mul_one] using hx'
  intro w
  exact congrArg (fun q => q w) h

def solutionEquiv : PolynomialEquations.Solution (equations b Q) T ≃ pointGroup b Q T where
  toFun := ofSolution b Q
  invFun := solution b Q
  left_inv z := by
    apply Subtype.ext
    funext v
    rcases v with ⟨s,j,k⟩
    cases s <;> rfl
  right_inv g := by
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext <;> rfl

/-- Exact representation over ALL coefficient algebras, including nonreduced and zero tests. -/
def represented : (Ring b Q →ₐ[A] T) ≃ pointGroup b Q T :=
  (PolynomialEquations.represented (equations b Q)).trans (solutionEquiv b Q)

/-- Every coefficient hom preserves the entire representation square. -/
theorem represented_natural (φ : T →ₐ[A] U) (f : Ring b Q →ₐ[A] T) :
    represented b Q (φ.comp f) = pointMap b Q φ (represented b Q f) := by
  apply Subtype.ext
  apply NaiveOrthogonal.Point.ext <;> rfl

/-- The affine quadratic-isometry target. -/
def scheme : Scheme := Spec (CommRingCat.of (Ring b Q))
def projection : scheme b Q ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Ring b Q)))

/-- Finite variables give genuine finite type; no finite-presentation certificate. -/
theorem finiteType : Algebra.FiniteType A (Ring b Q) :=
  inferInstanceAs (Algebra.FiniteType A (PolynomialEquations.Ring (equations b Q)))

theorem projection_locallyOfFiniteType : LocallyOfFiniteType (projection b Q) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr (finiteType b Q)

/-- The target group presheaf on all schemes retains literal full quadratic points. -/
def pointPresheaf : (Over (NaiveOrthogonal.Base (A := A)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (pointGroup b Q (NaiveOrthogonal.globalRing X.unop))
  map f := GrpCat.ofHom (pointMap b Q (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext <;> ext j k <;>
      simp [pointMap, NaiveOrthogonal.Point.map, NaiveOrthogonal.globalPullback]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext <;> ext j k <;>
      simp [pointMap, NaiveOrthogonal.Point.map, NaiveOrthogonal.globalPullback] <;> rfl

set_option maxRecDepth 1024 in
def schemeRepresented :
    (pointPresheaf b Q ⋙ forget GrpCat).RepresentableBy (Over.mk (projection b Q)) where
  homEquiv {X} := by
    change (X ⟶ Over.mk (projection b Q)) ≃ pointGroup b Q (NaiveOrthogonal.globalRing X)
    let e : (X ⟶ Over.mk (projection b Q)) ≃ (Ring b Q →ₐ[A] NaiveOrthogonal.globalRing X) :=
      NaiveOrthogonal.affineOverHomEquiv (Ring b Q) X
    exact e.trans (represented b Q)
  homEquiv_comp f g := by
    let g' : _ ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A (Ring b Q)))) := g
    exact (congrArg (represented b Q)
      (NaiveOrthogonal.affineOverHomEquiv_comp (Ring b Q) f g')).trans
        (represented_natural b Q (NaiveOrthogonal.globalPullback f)
          (NaiveOrthogonal.affineOverHomEquiv (Ring b Q) _ g'))

attribute [local instance] Over.cartesianMonoidalCategory

/-- The target scheme has a group object, derived from all test points. -/
def groupObject : GrpObj (Over.mk (projection b Q)) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf b Q) (schemeRepresented b Q)

open scoped CategoryTheory.MonObj

set_option maxRecDepth 1024 in
def schemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := A))) :
    letI := groupObject b Q
    (X ⟶ Over.mk (projection b Q)) ≃* pointGroup b Q (NaiveOrthogonal.globalRing X) := by
  letI := groupObject b Q
  let e : (X ⟶ Over.mk (projection b Q)) ≃ pointGroup b Q (NaiveOrthogonal.globalRing X) :=
    (schemeRepresented b Q).homEquiv
  exact
    { toEquiv := e
      map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf b Q)
        (schemeRepresented b Q)).hom.app (op X)).hom.map_mul }
end LocalDensityMass.QuadraticOrthogonal
