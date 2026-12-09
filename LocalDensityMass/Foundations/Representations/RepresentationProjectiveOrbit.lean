import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveProjectiveClass
import LocalDensityMass.Foundations.Representations.RepresentationOrbit

/-! Scheme-test orbits in primitive line classes, with exact
scalar naturality. No representability/properness/projective closure is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj Matrix TensorProduct BigOperators
universe u
namespace LocalDensityMass.RepresentationProjectiveOrbit
open AffineEtaleReduction PrimitiveProjective
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}

/-- Both represented arrays form one honest matrix unit. -/
def arrayUnit {R : Type u} [CommRing R] [Algebra k R]
    (p : NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) k) R) :
    (Matrix (Fin n) (Fin n) R)ˣ := ⟨p.matrix,p.inverse,p.mul_inverse,p.inverse_mul⟩

def arrayUnits (R : Type u) [CommRing R] [Algebra k R] :
    NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) k) R →* (Matrix (Fin n) (Fin n) R)ˣ where
  toFun := arrayUnit
  map_one' := Units.ext rfl
  map_mul' p q := Units.ext rfl

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  (r : SchemeLinear.Representation E b)

local instance projectiveTargetGroup : GrpObj (Unitriangular.glObject k n) := NaiveOrthogonal.groupObject 0

/-- The represented matrix group hom on every scheme test. -/
def matrixUnits (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ E) →* (Matrix (Fin n) (Fin n) (NaiveOrthogonal.globalRing X))ˣ :=
  (arrayUnits _).comp ((NaiveOrthogonal.schemePointsMulEquiv 0 X).toMonoidHom.comp
    (SchemeLinear.testPoints E b r X))

/-- Every scheme map retains both matrix-unit coordinates. -/
theorem matrixUnits_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (p : Y ⟶ E) :
    matrixUnits E b r X (f ≫ p) = Units.map
      ((NaiveOrthogonal.globalPullback f).toRingHom.mapMatrix).toMonoidHom (matrixUnits E b r Y p) := by
  apply Units.ext
  exact congrArg NaiveOrthogonal.Point.matrix (RepresentationOrbit.arrays_precompose E b r f p)

variable (v : Fin n → k) (hv : Primitive v)

/-- The same base-field vector on the global receiver ring. -/
def baseClass (X : Over (NaiveOrthogonal.Base (A := k))) : Class (NaiveOrthogonal.globalRing X) n :=
  point (PrimitiveLine.extend _ v) (primitive_map (algebraMap k _) hv)

/-- Primitive projective orbit class at an arbitrary scheme point. -/
def orbitClass (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    Class (NaiveOrthogonal.globalRing X) n := act (matrixUnits E b r X p) (baseClass v hv X)

theorem baseClass_natural {X Y : Over (NaiveOrthogonal.Base (A := k))} (f : X ⟶ Y) :
    PrimitiveProjective.map (NaiveOrthogonal.globalPullback f).toRingHom (baseClass v hv Y) =
      baseClass v hv X := by
  change Quotient.mk _ _ = Quotient.mk _ _
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext i
  exact (NaiveOrthogonal.globalPullback f).commutes (v i)

/-- Every scheme map retains the same orbit,including nonaffine/nonreduced tests. -/
theorem orbitClass_natural {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (p : Y ⟶ E) :
    PrimitiveProjective.map (NaiveOrthogonal.globalPullback f).toRingHom (orbitClass E b r v hv Y p) =
      orbitClass E b r v hv X (f ≫ p) := by
  rw [orbitClass,map_act,baseClass_natural,← matrixUnits_precompose]
  rfl

theorem orbitClass_one (X : Over (NaiveOrthogonal.Base (A := k))) :
    orbitClass E b r v hv X 1 = baseClass v hv X := by rw [orbitClass,map_one,act_one]

theorem orbitClass_mul (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ E) :
    orbitClass E b r v hv X (p*q) = act (matrixUnits E b r X p) (orbitClass E b r v hv X q) := by
  rw [orbitClass,map_mul,act_mul]
  rfl

/-- Primitive class coordinates of the same represented vector. -/
theorem orbitClass_point (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    orbitClass E b r v hv X p = point
      ((RepresentationOrbit.arrays E b r X p).matrix.mulVec (PrimitiveLine.extend _ v))
      (primitive_mulVec _ _ (RepresentationOrbit.arrays E b r X p).inverse_mul
        (primitive_map (algebraMap k _) hv)) := rfl

/-- Equal to the line iff the whole array has one scalar coefficient.
The scalar is a unit by proved primitivity, not a supplied certificate. -/
theorem orbitClass_eq_base_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    orbitClass E b r v hv X p = baseClass v hv X ↔
      ∃ c : NaiveOrthogonal.globalRing X,
        (RepresentationOrbit.arrays E b r X p).matrix.mulVec (PrimitiveLine.extend _ v) =
          c • PrimitiveLine.extend _ v := by
  rw [orbitClass_point,baseClass]
  exact @point_eq_iff_scalar (NaiveOrthogonal.globalRing X) _ n _ _ _ _

/-- Equality of two orbit values is the inverse-difference fibre condition. -/
theorem orbitClass_eq_iff_difference (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ E) :
    orbitClass E b r v hv X p = orbitClass E b r v hv X q ↔
      orbitClass E b r v hv X (q⁻¹*p) = baseClass v hv X := by
  constructor
  · intro h
    calc
      _ = act (matrixUnits E b r X q⁻¹) (orbitClass E b r v hv X p) := orbitClass_mul _ _ _ _ _ _ _ _
      _ = act (matrixUnits E b r X q⁻¹) (orbitClass E b r v hv X q) := congrArg _ h
      _ = orbitClass E b r v hv X (q⁻¹*q) := (orbitClass_mul _ _ _ _ _ _ _ _).symm
      _ = _ := by rw [inv_mul_cancel,orbitClass_one]
  · intro h
    have he : q*(q⁻¹*p)=p := mul_inv_cancel_left q p
    calc
      _ = orbitClass E b r v hv X (q*(q⁻¹*p)) := congrArg _ he.symm
      _ = act (matrixUnits E b r X q) (orbitClass E b r v hv X (q⁻¹*p)) := orbitClass_mul _ _ _ _ _ _ _ _
      _ = _ := by rw [h];rfl

include hv in
/-- The whole affine orbit coefficient vector is primitive. -/
theorem coefficients_primitive : Primitive (RepresentationOrbit.coefficients E b r v) :=
  primitive_mulVec _ _ (RepresentationOrbit.arrays E b r E (𝟙 E)).inverse_mul
    (primitive_map (algebraMap k _) hv)

include hv in
/-- Orbit coefficients generate the whole unit ideal. -/
theorem coefficients_span_eq_top :
    Ideal.span (Set.range (RepresentationOrbit.coefficients E b r v)) = ⊤ :=
  coordinates_span_eq_top (coefficients_primitive E b r v hv)

include hv in
/-- These coefficient principal opens cover every prime. -/
theorem exists_coefficient_not_mem (p : PrimeSpectrum (NaiveOrthogonal.globalRing E)) :
    ∃ i,RepresentationOrbit.coefficients E b r v i ∉ p.asIdeal :=
  exists_coordinate_not_mem (coefficients_primitive E b r v hv) p


/-- Scalar coordinate equation of the same operator. -/
theorem operator_pure_coordinates (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) (w : V) (c : T)
    (h : SchemeLinear.operators E b r T p (1 ⊗ₜ[k] w) = c ⊗ₜ[k] w) :
    (SchemeLinear.matrixPoints E b r T p).matrix.mulVec
      (PrimitiveLine.extend T (b.repr w)) = c • PrimitiveLine.extend T (b.repr w) := by
  have he : (fun i => (b.baseChange T).repr
      (SchemeLinear.operators E b r T p (1 ⊗ₜ[k] w)) i) =
      (fun i => (b.baseChange T).repr (c ⊗ₜ[k] w) i) :=
    funext (fun i => congrArg (fun z => (b.baseChange T).repr z i) h)
  rw [SchemeLinear.operators_toLin,Matrix.repr_toLin] at he
  funext i
  change (∑ j,(SchemeLinear.matrixPoints E b r T p).matrix i j *
    algebraMap k T (b.repr w j)) = c * algebraMap k T (b.repr w i)
  simpa [Basis.baseChange_repr_tmul,Matrix.mulVec,dotProduct,Algebra.smul_def,mul_comm]
    using congrFun he i

/-- Every scalar character-line equation fixes its primitive class.
The proportionality scalar is proved invertible from the inverse array. -/
theorem fixed_class_of_pure_operator (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) (w : V)
    (hw : Primitive (b.repr w)) (c : T)
    (h : SchemeLinear.operators E b r T p (1 ⊗ₜ[k] w) = c ⊗ₜ[k] w) :
    act (arrayUnit (SchemeLinear.matrixPoints E b r T p))
      (point (PrimitiveLine.extend T (b.repr w)) (primitive_map (algebraMap k T) hw)) =
      point (PrimitiveLine.extend T (b.repr w)) (primitive_map (algebraMap k T) hw) := by
  change point ((SchemeLinear.matrixPoints E b r T p).matrix.mulVec _) _ = point _ _
  apply (@point_eq_iff_scalar T _ n _ _ _ _).mpr
  exact ⟨c,operator_pure_coordinates E b r T p w c h⟩

end LocalDensityMass.RepresentationProjectiveOrbit
