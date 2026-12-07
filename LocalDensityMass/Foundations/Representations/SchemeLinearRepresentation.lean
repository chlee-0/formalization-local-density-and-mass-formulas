import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.Unipotence.UnitriangularGLObject
import LocalDensityMass.Foundations.HopfAlgebras.CoactionInvariantDescent
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalCoordinates

/-! Finite-dimensional scheme representations, on arbitrary vector
spaces with a finite basis. No coaction, scalar-action, faithfulness
or invariant certificate is part of the representation data. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ} (b : Basis (Fin n) k V)
local instance targetGroup : GrpObj (Unitriangular.glObject k n) := NaiveOrthogonal.groupObject 0

/-- A rational representation is a scheme group morphism
into the represented GL of its finite vector space. Its basis is linear coordinates, not a triangularization or faithfulness certificate. -/
structure Representation (b : Basis (Fin n) k V) where
  morphism : E ⟶ Unitriangular.glObject k n
  isMonHom : IsMonHom morphism
attribute [instance] Representation.isMonHom

variable (r : Representation E b)

/-- Group hom on every scheme test, directly from the group morphism. -/
def testPoints (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ E) →* (X ⟶ Unitriangular.glObject k n) where
  toFun p := p ≫ r.morphism
  map_one' := MonObj.one_comp _
  map_mul' p q := MonObj.mul_comp p q _

/-- Both represented inverse matrices of the same point action over T. -/
def matrixPoints (T : Type u) [CommRing T] [Algebra k T] :
    (AffineEtaleReduction.affine (A := k) T ⟶ E) →*
      NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) k) T :=
  (NaiveOrthogonal.affinePointsMulEquiv 0 T).toMonoidHom.comp
    (testPoints E b r (AffineEtaleReduction.affine (A := k) T))

/-- Forward array is a matrix monoid hom, with its true inverse array
retained by matrixPoints. No receiving-ring reducedness/flatness is needed. -/
def forward (T : Type u) [CommRing T] [Algebra k T] :
    (AffineEtaleReduction.affine (A := k) T ⟶ E) →* Matrix (Fin n) (Fin n) T where
  toFun p := (matrixPoints E b r T p).matrix
  map_one' := congrArg NaiveOrthogonal.Point.matrix (map_one (matrixPoints E b r T))
  map_mul' p q := congrArg NaiveOrthogonal.Point.matrix ((matrixPoints E b r T).map_mul p q)

/-- The scalar-extended vector-space representation, for every algebra. -/
def operators (T : Type u) [CommRing T] [Algebra k T] :
    (AffineEtaleReduction.affine (A := k) T ⟶ E) →* Module.End T (T ⊗[k] V) :=
  ((LinearMap.toMatrixAlgEquiv (b.baseChange T)).symm.toMonoidHom).comp (forward E b r T)

/-- The exact old inverse-matrix action on all receiving vectors. -/
theorem operators_toLin (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    operators E b r T p = Matrix.toLin (b.baseChange T) (b.baseChange T)
      (matrixPoints E b r T p).matrix := rfl

variable [IsAffine E.left]

/-- Coordinate algebra, not the naive h-matrix ring. -/
abbrev coordinateRing := NaiveOrthogonal.globalRing E

/-- Whole universal point of E, with all coordinate values. -/
def universalPoint : AffineEtaleReduction.affine (A := k) (coordinateRing E) ⟶ E :=
  (ComponentAffine.globalIso E).inv

omit [GrpObj E] in
/-- Entire scalar coordinate square for every point. -/
theorem point_universal (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    AffineEtaleReduction.affineMap
      (AffineEtaleReduction.coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom)) ≫
        universalPoint E = p := by
  rw [AffineEtaleReduction.affineMap_coordinates,Category.assoc]
  simp [universalPoint]

omit [IsAffine E.left] in
/-- Both inverse arrays retain every scalar-algebra coefficient. -/
theorem matrixPoints_natural {T S : Type u} [CommRing T] [CommRing S]
    [Algebra k T] [Algebra k S] (f : T →ₐ[k] S)
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    matrixPoints E b r S (AffineEtaleReduction.affineMap f ≫ p) =
      (matrixPoints E b r T p).map 0 f := by
  let φ := AffineEtaleReduction.coordinates
    (NaiveOrthogonal.Ring (0 : Matrix (Fin n) (Fin n) k)) (p ≫ r.morphism)
  have hp : p ≫ r.morphism = AffineEtaleReduction.affineMap φ :=
    (AffineEtaleReduction.affineMap_coordinates _ _).symm
  change NaiveOrthogonal.affinePointsMulEquiv 0 S ((AffineEtaleReduction.affineMap f ≫ p) ≫ r.morphism) =
    (NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ r.morphism)).map 0 f
  have hs : (AffineEtaleReduction.affineMap f ≫ p) ≫ r.morphism =
      AffineEtaleReduction.affineMap (f.comp φ) :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun q => AffineEtaleReduction.affineMap f ≫ q) hp).trans
        (AffineEtaleReduction.affineMap_comp φ f).symm)
  have hS := congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 S) hs
  have hT := congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 T) hp
  have eS := NaiveOrthogonal.affinePointsMulEquiv_affinePoint 0 (f.comp φ)
  have eT := NaiveOrthogonal.affinePointsMulEquiv_affinePoint 0 φ
  exact hS.trans (eS.trans ((NaiveOrthogonal.represented_natural 0 f φ).trans
    (congrArg (NaiveOrthogonal.Point.map 0 f) (hT.trans eT).symm)))

omit [IsAffine E.left] in
/-- Whole receiving-algebra action square on every pure vector. -/
theorem operators_natural_tmul {T S : Type u} [CommRing T] [CommRing S]
    [Algebra k T] [Algebra k S] (f : T →ₐ[k] S)
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) (v : V) :
    ScalarExtension.map f (operators E b r T p (1 ⊗ₜ[k] v)) =
      operators E b r S (AffineEtaleReduction.affineMap f ≫ p) (1 ⊗ₜ[k] v) := by
  rw [operators_toLin,operators_toLin,matrixPoints_natural]
  exact QuadraticOrthogonal.action_natural_tmul b f _ v

omit [IsAffine E.left] in
/-- Entire scalar-change square for every vector and every algebra map,
including nonreduced and zero receiving algebras. -/
theorem operators_natural {T S : Type u} [CommRing T] [CommRing S]
    [Algebra k T] [Algebra k S] (f : T →ₐ[k] S)
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) (z : T ⊗[k] V) :
    ScalarExtension.map f (operators E b r T p z) =
      operators E b r S (AffineEtaleReduction.affineMap f ≫ p) (ScalarExtension.map f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    rw [show a ⊗ₜ[k] v = a • ((1 : T) ⊗ₜ[k] v) by simp [TensorProduct.smul_tmul'],map_smul,
      ScalarExtension.map_smul,operators_natural_tmul,ScalarExtension.map_smul,map_smul]
    simp only [ScalarExtension.map_tmul,map_one]

/-- The whole rational coaction is constructed at the universal point.
No coaction/naturality/group-action certificate is an input. -/
def coaction : V →ₗ[k] V ⊗[k] coordinateRing E :=
  (TensorProduct.comm k (coordinateRing E) V).toLinearMap.comp
    (((operators E b r (coordinateRing E) (universalPoint E)).restrictScalars k).comp
      (TensorProduct.mk k (coordinateRing E) V 1))

variable {T : Type u} [CommRing T] [Algebra k T]

/-- Full coaction evaluation is literally the given scalar point action. -/
theorem coaction_evaluate (p : AffineEtaleReduction.affine (A := k) T ⟶ E) (v : V) :
    (TensorProduct.comm k V T)
      (TensorProduct.map LinearMap.id
        (AffineEtaleReduction.coordinates (coordinateRing E)
          (p ≫ (ComponentAffine.globalIso E).hom)).toLinearMap (coaction E b r v)) =
        operators E b r T p (1 ⊗ₜ[k] v) := by
  let f := AffineEtaleReduction.coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom)
  have h := operators_natural_tmul E b r f (universalPoint E) v
  rw [point_universal] at h
  have he (z : coordinateRing E ⊗[k] V) :
      (TensorProduct.comm k V T)
        (TensorProduct.map LinearMap.id f.toLinearMap ((TensorProduct.comm k (coordinateRing E) V) z)) =
          ScalarExtension.map f z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a x => simp [ScalarExtension.map]
  exact (he _).trans h

/-- The entire scalar-operator comparison used by invariant-kernel descent. -/
theorem operators_coaction (K : Type u) [Field K] [Algebra k K]
    (p : AffineEtaleReduction.affine (A := k) K ⟶ E) :
    operators E b r K p = CoactionInvariants.operator (coaction E b r)
      (AffineEtaleReduction.coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom)) := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    change operators E b r K p (a ⊗ₜ[k] v) = a •
      ((TensorProduct.comm k V K)
        (TensorProduct.map LinearMap.id
          (AffineEtaleReduction.coordinates (coordinateRing E)
            (p ≫ (ComponentAffine.globalIso E).hom)).toLinearMap (coaction E b r v)))
    rw [coaction_evaluate]
    simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using
      (map_smul (operators E b r K p) a ((1 : K) ⊗ₜ[k] v))

end LocalDensityMass.SchemeLinear
