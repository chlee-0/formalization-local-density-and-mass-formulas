import LocalDensityMass.Foundations.Representations.ProjectiveSymmetricActionGrading

/-! The regular action on the affine cone Spec(Sym(Vdual)).
The affine-target adjunction constructs the universal scheme morphism directly;
all test schemes, including nonaffine and nonreduced ones, are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators TensorProduct
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)

/-- The same symmetric algebra, with its structural map to Spec k. -/
abbrev symmetricCone :=
  AffineEtaleReduction.affine (A := k) (SymmetricAlgebra k (Module.Dual k V))

def coneCoordinates {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) : Fin n → NaiveOrthogonal.globalRing X :=
  fun i => NaiveOrthogonal.affineOverHomEquiv _ X q (dualSymmetricCoordinate b i)

/-- Morphisms into the cone are determined by the dual coordinates. -/
theorem coneHom_ext {X : Over (NaiveOrthogonal.Base (A := k))}
    {q z : X ⟶ symmetricCone (k := k) (V := V)}
    (h : coneCoordinates b q = coneCoordinates b z) : q = z := by
  apply (NaiveOrthogonal.affineOverHomEquiv _ X).injective
  apply SymmetricAlgebra.algHom_ext
  apply b.dualBasis.ext
  exact congrFun h

def conePoint (X : Over (NaiveOrthogonal.Base (A := k)))
    (v : Fin n → NaiveOrthogonal.globalRing X) : X ⟶ symmetricCone (k := k) (V := V) :=
  (NaiveOrthogonal.affineOverHomEquiv _ X).symm (symmetricCoordinateEvaluation b v)

@[simp] theorem conePoint_coordinates (X : Over (NaiveOrthogonal.Base (A := k)))
    (v : Fin n → NaiveOrthogonal.globalRing X) : coneCoordinates b (conePoint b X v) = v := by
  funext i
  simp [coneCoordinates,conePoint,symmetricCoordinateEvaluation_coordinate]

theorem coneCoordinates_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (q : Y ⟶ symmetricCone (k := k) (V := V)) :
    coneCoordinates b (f ≫ q) = NaiveOrthogonal.globalPullback f ∘ coneCoordinates b q := by
  funext i
  simp [coneCoordinates,NaiveOrthogonal.affineOverHomEquiv_comp]

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b)

def conePointAction {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ E)
    (q : X ⟶ symmetricCone (k := k) (V := V)) : X ⟶ symmetricCone (k := k) (V := V) :=
  conePoint b X ((RepresentationOrbit.arrays E b r X p).matrix.mulVec (coneCoordinates b q))

@[simp] theorem conePointAction_coordinates {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    coneCoordinates b (conePointAction b E r p q) =
      (RepresentationOrbit.arrays E b r X p).matrix.mulVec (coneCoordinates b q) :=
  conePoint_coordinates b X _

theorem conePointAction_one {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ symmetricCone (k := k) (V := V)) : conePointAction b E r 1 q = q := by
  apply coneHom_ext b
  rw [conePointAction_coordinates]
  have h := congrArg Units.val (map_one (RepresentationProjectiveOrbit.matrixUnits E b r X))
  change (RepresentationOrbit.arrays E b r X 1).matrix = 1 at h
  rw [h,Matrix.one_mulVec]

theorem conePointAction_mul {X : Over (NaiveOrthogonal.Base (A := k))}
    (p s : X ⟶ E) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    conePointAction b E r (p*s) q = conePointAction b E r p (conePointAction b E r s q) := by
  apply coneHom_ext b
  rw [conePointAction_coordinates,conePointAction_coordinates,conePointAction_coordinates]
  have h := congrArg Units.val (map_mul (RepresentationProjectiveOrbit.matrixUnits E b r X) p s)
  change (RepresentationOrbit.arrays E b r X (p*s)).matrix =
    (RepresentationOrbit.arrays E b r X p).matrix *
      (RepresentationOrbit.arrays E b r X s).matrix at h
  rw [h,Matrix.mulVec_mulVec]

/-- Naturality on every scheme map supplies the universal regular action. -/
theorem conePointAction_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (p : Y ⟶ E) (q : Y ⟶ symmetricCone (k := k) (V := V)) :
    f ≫ conePointAction b E r p q = conePointAction b E r (f ≫ p) (f ≫ q) := by
  apply coneHom_ext b
  rw [coneCoordinates_precompose,conePointAction_coordinates,conePointAction_coordinates,
    coneCoordinates_precompose,RepresentationOrbit.arrays_precompose]
  funext i
  simp [Matrix.mulVec,dotProduct,NaiveOrthogonal.Point.map,map_sum,map_mul]

/-- Scheme morphism on the product of the group with the same cone. -/
def coneAction : E ⊗ symmetricCone (k := k) (V := V) ⟶ symmetricCone (k := k) (V := V) :=
  conePointAction b E r (fst _ _) (snd _ _)

/-- The regular morphism realizes the represented matrix on every test scheme. -/
theorem coneAction_on_tests {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    lift p q ≫ coneAction b E r = conePointAction b E r p q := by
  rw [coneAction,conePointAction_precompose,lift_fst,lift_snd]

/-- The unit diagram for the regular scheme action. -/
theorem coneAction_unit :
    lift (1 : symmetricCone (k := k) (V := V) ⟶ E) (𝟙 _) ≫ coneAction b E r = 𝟙 _ := by
  rw [coneAction_on_tests,conePointAction_one]

/-- The associativity diagrams agree on every scheme test. -/
theorem coneAction_associative {X : Over (NaiveOrthogonal.Base (A := k))}
    (p s : X ⟶ E) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    lift (p*s) q ≫ coneAction b E r =
      lift p (lift s q ≫ coneAction b E r) ≫ coneAction b E r := by
  simp only [coneAction_on_tests,conePointAction_mul]

/-- Both inverse actions are literal inverse morphisms on every scheme test. -/
theorem coneAction_inverse {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    (lift p (lift p⁻¹ q ≫ coneAction b E r) ≫ coneAction b E r = q) ∧
      (lift p⁻¹ (lift p q ≫ coneAction b E r) ≫ coneAction b E r = q) := by
  simp only [coneAction_on_tests,← conePointAction_mul,mul_inv_cancel,inv_mul_cancel,
    conePointAction_one,and_self]

/-- The entire coordinate-algebra pullback of the regular action, on every scheme. -/
theorem coneAction_evaluation {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (q : X ⟶ symmetricCone (k := k) (V := V)) :
    NaiveOrthogonal.affineOverHomEquiv _ X (lift p q ≫ coneAction b E r) =
      symmetricCoordinateEvaluation b
        ((RepresentationOrbit.arrays E b r X p).matrix.mulVec (coneCoordinates b q)) := by
  rw [coneAction_on_tests]
  exact (NaiveOrthogonal.affineOverHomEquiv _ X).apply_symm_apply _

/-- Every numerator of the same symmetric algebra agrees with the old scalar pullback. -/
theorem coneAction_scalar_pullback {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ E) (q : X ⟶ symmetricCone (k := k) (V := V))
    (x : SymmetricAlgebra k (Module.Dual k V)) :
    NaiveOrthogonal.affineOverHomEquiv _ X (lift p q ≫ coneAction b E r) x =
      scalarSymmetricEvaluation b (coneCoordinates b q)
        (symmetricSchemeEquiv b E r X p (1 ⊗ₜ[k] x)) := by
  rw [coneAction_evaluation]
  have h := congrArg (fun f => f (1 ⊗ₜ[k] x))
    (symmetricSchemeEquiv_evaluate b E r X p (coneCoordinates b q))
  simpa [scalarSymmetricEvaluation] using h.symm

/-- The vector supplies an orbit morphism into the cone. -/
def coneOrbit (v : Fin n → k) : E ⟶ symmetricCone (k := k) (V := V) :=
  lift (𝟙 E) (conePoint b E (PrimitiveLine.extend _ v)) ≫ coneAction b E r

/-- Entire orbit morphism equals the old polynomial orbit followed by the same dual-basis map. -/
theorem coneOrbit_triangle (v : Fin n → k) :
    coneOrbit b E r v = RepresentationOrbit.morphism E b r v ≫
      AffineEtaleReduction.affineMap (dualSymmetricEquiv b).toAlgHom := by
  apply coneHom_ext b
  funext i
  change NaiveOrthogonal.affineOverHomEquiv _ E (coneOrbit b E r v)
    (dualSymmetricCoordinate b i) = _
  rw [coneOrbit,coneAction_evaluation,conePoint_coordinates,
    symmetricCoordinateEvaluation_coordinate]
  change _ = NaiveOrthogonal.affineOverHomEquiv _ E
    (RepresentationOrbit.morphism E b r v ≫
      AffineEtaleReduction.affineMap (dualSymmetricEquiv b).toAlgHom)
        (dualSymmetricCoordinate b i)
  rw [ComponentAffine.coordinates_spec_comp]
  change _ = NaiveOrthogonal.affineOverHomEquiv _ E (RepresentationOrbit.morphism E b r v)
    (dualSymmetricEquiv b (dualSymmetricCoordinate b i))
  rw [dualSymmetricEquiv_coordinate]
  simpa only [Category.id_comp] using (RepresentationOrbit.coordinates E b r v E (𝟙 E) i).symm

/-- Every orbit coefficient is recovered on every scheme, not only geometric points. -/
theorem coneOrbit_coordinates (v : Fin n → k)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    coneCoordinates b (p ≫ coneOrbit b E r v) =
      (RepresentationOrbit.arrays E b r X p).matrix.mulVec (PrimitiveLine.extend _ v) := by
  funext i
  rw [coneOrbit_triangle]
  change NaiveOrthogonal.affineOverHomEquiv _ X
    ((p ≫ RepresentationOrbit.morphism E b r v) ≫
      AffineEtaleReduction.affineMap (dualSymmetricEquiv b).toAlgHom)
        (dualSymmetricCoordinate b i) = _
  rw [ComponentAffine.coordinates_spec_comp]
  change NaiveOrthogonal.affineOverHomEquiv _ X (p ≫ RepresentationOrbit.morphism E b r v)
    (dualSymmetricEquiv b (dualSymmetricCoordinate b i)) = _
  rw [dualSymmetricEquiv_coordinate,RepresentationOrbit.coordinates]

end LocalDensityMass.RepresentationProjectiveCharts
