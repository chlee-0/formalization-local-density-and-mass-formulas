import LocalDensityMass.Foundations.Representations.PrimitiveLineCharacter
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineQuotient

/-! Whole coordinate orbit maps of finite scheme representations.
Their right-invariant coefficients belong to the invariant algebra. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators
universe u
namespace LocalDensityMass.RepresentationOrbit
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ} (b : Basis (Fin n) k V)
  (r : SchemeLinear.Representation E b) (v : Fin n → k)
local instance orbitTargetGroup : GrpObj (Unitriangular.glObject k n) := NaiveOrthogonal.groupObject 0

/-- Both genuine represented matrices on every scheme test. -/
def arrays (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :=
  NaiveOrthogonal.schemePointsMulEquiv 0 X (p ≫ r.morphism)

/-- All global orbit coefficients of the one chosen vector. -/
def coefficients : Fin n → NaiveOrthogonal.globalRing E :=
  (arrays E b r E (𝟙 E)).matrix.mulVec (PrimitiveLine.extend _ v)

/-- The affine coordinate-space orbit map, without geometry hypotheses on E. -/
def morphism : E ⟶ AffineEtaleReduction.affine (A := k) (MvPolynomial (Fin n) k) :=
  (NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (Fin n) k) E).symm
    (MvPolynomial.aeval (coefficients E b r v))

theorem arrays_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (p : Y ⟶ E) :
    arrays E b r X (f ≫ p) = (arrays E b r Y p).map 0 (NaiveOrthogonal.globalPullback f) := by
  exact (NaiveOrthogonal.schemeRepresented (0 : Matrix (Fin n) (Fin n) k)).homEquiv_comp
    f (p ≫ r.morphism)

/-- Complete coordinate equation on every scheme, including nonreduced tests. -/
theorem coordinates (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) (i : Fin n) :
    NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (Fin n) k) X (p ≫ morphism E b r v)
      (MvPolynomial.X i) =
    (arrays E b r X p).matrix.mulVec (PrimitiveLine.extend _ v) i := by
  rw [NaiveOrthogonal.affineOverHomEquiv_comp, morphism, Equiv.apply_symm_apply]
  change NaiveOrthogonal.globalPullback p (MvPolynomial.aeval (coefficients E b r v) (MvPolynomial.X i)) = _
  rw [MvPolynomial.aeval_X]
  have ha := arrays_precompose E b r p (𝟙 E)
  rw [Category.comp_id] at ha
  rw [ha]
  simp [coefficients, Matrix.mulVec, dotProduct, PrimitiveLine.extend, NaiveOrthogonal.Point.map,
    map_sum, map_mul, AlgHom.commutes]

/-- The unit orbit value is the scalar vector. -/
theorem coordinates_one (X : Over (NaiveOrthogonal.Base (A := k))) (i : Fin n) :
    NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (Fin n) k) X
      ((1 : X ⟶ E) ≫ morphism E b r v) (MvPolynomial.X i) = algebraMap k _ (v i) := by
  rw [coordinates]
  rw [show arrays E b r X (1 : X ⟶ E) = 1 from by
    dsimp [arrays]; rw [MonObj.one_comp, map_one]]
  simp [NaiveOrthogonal.Point.one_matrix, PrimitiveLine.extend]

variable {N : Over (NaiveOrthogonal.Base (A := k))} (j : N ⟶ E)
  (hv : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ N),
    (arrays E b r X (p ≫ j)).matrix.mulVec (PrimitiveLine.extend _ v) = PrimitiveLine.extend _ v)

include hv

/-- Multiplication and whole chosen-vector fixedness imply right invariance. -/
theorem right_invariant :
    RightInvariantAffine.action j ≫ morphism E b r v = fst E N ≫ morphism E b r v := by
  apply (NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (Fin n) k) (E ⊗ N)).injective
  apply MvPolynomial.algHom_ext
  intro i
  rw [coordinates, coordinates]
  have he : arrays E b r (E ⊗ N) (RightInvariantAffine.action j) =
      arrays E b r (E ⊗ N) (fst E N) * arrays E b r (E ⊗ N) (snd E N ≫ j) := by
    dsimp [arrays, RightInvariantAffine.action]
    rw [MonObj.mul_comp, map_mul]
  rw [he]
  change ((_ * _ : Matrix (Fin n) (Fin n) _).mulVec _) i = _
  rw [← Matrix.mulVec_mulVec, hv]

/-- Preimages of all orbit functions in the same invariant subalgebra. -/
def invariantCoordinates : MvPolynomial (Fin n) k →ₐ[k] RightInvariantAffine.invariants j :=
  RightInvariantAffine.factorAlgebra j (morphism E b r v) (right_invariant E b r v j hv)

def factor : RightInvariantAffine.object j ⟶
    AffineEtaleReduction.affine (A := k) (MvPolynomial (Fin n) k) :=
  RightInvariantAffine.factor j (morphism E b r v) (right_invariant E b r v j hv)

theorem factor_triangle : RightInvariantAffine.projection j ≫ factor E b r v j hv = morphism E b r v :=
  RightInvariantAffine.factor_triangle j _ _

/-- The entire unit fibre fixes the same vector, without any test geometry premise. -/
theorem kernel_fixed (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E)
    (hp : p ≫ RightInvariantAffine.projection j =
      (1 : X ⟶ E) ≫ RightInvariantAffine.projection j) :
    (arrays E b r X p).matrix.mulVec (PrimitiveLine.extend _ v) = PrimitiveLine.extend _ v := by
  have he : p ≫ morphism E b r v = (1 : X ⟶ E) ≫ morphism E b r v := by
    rw [← factor_triangle E b r v j hv, ← Category.assoc, hp, Category.assoc]
  funext i
  exact (coordinates E b r v X p i).symm.trans
    ((congrArg (fun q => NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (Fin n) k) X q
      (MvPolynomial.X i)) he).trans (coordinates_one E b r v X i))

end LocalDensityMass.RepresentationOrbit
