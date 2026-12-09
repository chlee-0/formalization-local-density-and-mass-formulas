import LocalDensityMass.Foundations.FlatDescent.FiniteTensorMatrices
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateIdentity
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineGroupPointProductTest
import LocalDensityMass.Foundations.Representations.SchemeLinearRepresentation

/-! The coordinate tensor-power construction is a GL group
scheme morphism. Both inverse arrays and every scheme/algebra test retain
all products of entries. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
open scoped Matrix
universe u
namespace LocalDensityMass.TensorPowerScheme
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (n d : ℕ)
abbrev rank := Fintype.card (FiniteTensorMatrix.Index n d)
abbrev baseRing := NaiveOrthogonal.Ring (0 : Matrix (Fin n) (Fin n) k)
abbrev targetRing := NaiveOrthogonal.Ring (0 : Matrix (Fin (rank n d)) (Fin (rank n d)) k)
local instance generalLinearGroup : GrpObj (Unitriangular.glObject k n) := NaiveOrthogonal.groupObject 0
local instance affineGroup : GrpObj (affine (A := k) (baseRing (k := k) n)) := NaiveOrthogonal.groupObject 0
local instance targetGroup : GrpObj (Unitriangular.glObject k (rank n d)) := NaiveOrthogonal.groupObject 0

variable (T : Type u) [CommRing T] [Algebra k T]
/-- Both tensor-power arrays, with inverse laws from the arrays. -/
def point (x : NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) k) T) :
    NaiveOrthogonal.Point (0 : Matrix (Fin (rank n d)) (Fin (rank n d)) k) T where
  matrix := FiniteTensorMatrix.numbered d x.matrix
  inverse := FiniteTensorMatrix.numbered d x.inverse
  mul_inverse := by rw [← FiniteTensorMatrix.numbered_mul,x.mul_inverse,FiniteTensorMatrix.numbered_one]
  inverse_mul := by rw [← FiniteTensorMatrix.numbered_mul,x.inverse_mul,FiniteTensorMatrix.numbered_one]
  gram_eq := by simp

def pointHom : NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) k) T →*
    NaiveOrthogonal.Point (0 : Matrix (Fin (rank n d)) (Fin (rank n d)) k) T where
  toFun := point n d T
  map_one' := by
    apply NaiveOrthogonal.Point.ext <;> exact FiniteTensorMatrix.numbered_one d
  map_mul' x y := by
    apply NaiveOrthogonal.Point.ext
    · exact FiniteTensorMatrix.numbered_mul d x.matrix y.matrix
    · exact FiniteTensorMatrix.numbered_mul d y.inverse x.inverse

theorem point_natural {U : Type u} [CommRing U] [Algebra k U] (f : T →ₐ[k] U)
    (x : NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) k) T) :
    point n d U (x.map 0 f) = (point n d T x).map 0 f := by
  apply NaiveOrthogonal.Point.ext <;> exact FiniteTensorMatrix.numbered_map f.toRingHom _

/-- GL point coordinates on an affine algebra test. -/
theorem affine_points_coordinates (p : affine (A := k) T ⟶ Unitriangular.glObject k n) :
    NaiveOrthogonal.affinePointsMulEquiv 0 T p =
      NaiveOrthogonal.represented 0 (AffineEtaleReduction.coordinates (baseRing (k := k) n) p) := by
  conv_lhs => rw [← affineMap_coordinates (baseRing (k := k) n) p]
  change NaiveOrthogonal.affinePointsMulEquiv 0 T (NaiveOrthogonal.affinePoint 0 _) = _
  rw [NaiveOrthogonal.affinePointsMulEquiv_affinePoint]

/-- Universal GL point constructs the tensor coordinate morphism. -/
def coordinates : targetRing (k := k) n d →ₐ[k] baseRing (k := k) n :=
  NaiveOrthogonal.lift 0 (point n d (baseRing (k := k) n)
    (NaiveOrthogonal.affinePointsMulEquiv 0 (baseRing (k := k) n) (𝟙 _)))

theorem coordinates_natural (p : affine (A := k) T ⟶ Unitriangular.glObject k n) :
    (AffineEtaleReduction.coordinates (baseRing (k := k) n) p).comp (coordinates n d) =
      NaiveOrthogonal.lift 0 (point n d T (NaiveOrthogonal.affinePointsMulEquiv 0 T p)) := by
  rw [coordinates,NaiveOrthogonal.lift_natural,← point_natural]
  congr 2
  have hi : AffineEtaleReduction.coordinates (baseRing (k := k) n)
      (𝟙 (NaiveOrthogonal.affineTest (A := k) (baseRing (k := k) n))) = AlgHom.id k _ :=
    AffineGroupCoalgebra.coordinates_id (k := k) (baseRing (k := k) n)
  have he := affine_points_coordinates n (baseRing (k := k) n)
    (𝟙 (NaiveOrthogonal.affineTest (A := k) (baseRing (k := k) n)))
  rw [hi] at he
  exact (congrArg (NaiveOrthogonal.Point.map 0 (AffineEtaleReduction.coordinates (baseRing (k := k) n) p)) he).trans
    (by simpa only [AlgHom.comp_id] using
      (NaiveOrthogonal.represented_natural 0
        (AffineEtaleReduction.coordinates (baseRing (k := k) n) p) (AlgHom.id k _)).symm.trans (affine_points_coordinates n T p).symm)

def morphism : Unitriangular.glObject k n ⟶ Unitriangular.glObject k (rank n d) :=
  affineMap (coordinates n d)

theorem morphism_points (p : affine (A := k) T ⟶ Unitriangular.glObject k n) :
    NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ morphism n d) =
      point n d T (NaiveOrthogonal.affinePointsMulEquiv 0 T p) := by
  have h : p ≫ morphism n d = NaiveOrthogonal.affinePoint 0
      (NaiveOrthogonal.lift 0 (point n d T (NaiveOrthogonal.affinePointsMulEquiv 0 T p))) := by
    rw [← coordinates_natural]
    change p ≫ affineMap (coordinates n d) = affineMap
      ((AffineEtaleReduction.coordinates (baseRing (k := k) n) p).comp (coordinates n d))
    rw [affineMap_comp]
    exact (congrArg (fun z => z ≫ affineMap (coordinates n d))
      (affineMap_coordinates (baseRing (k := k) n) p)).symm
  exact (congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 T) h).trans
    ((NaiveOrthogonal.affinePointsMulEquiv_affinePoint 0 _).trans
      (NaiveOrthogonal.represented_lift 0 _))

/-- Universal tensor-pair detection derives the categorical group law. -/
theorem morphism_isMonHom : IsMonHom (morphism (k := k) n d) := by
  apply AffineGroupTest.isMonHom_of_point_products (baseRing (k := k) n)
  intro T _ _ p q
  apply (NaiveOrthogonal.affinePointsMulEquiv 0 T).injective
  have hp := morphism_points n d T p
  have hq := morphism_points n d T q
  have hm := (NaiveOrthogonal.affinePointsMulEquiv 0 T).map_mul
    (p ≫ morphism n d) (q ≫ morphism n d)
  exact (morphism_points n d T (p*q)).trans
    ((congrArg (point n d T) ((NaiveOrthogonal.affinePointsMulEquiv 0 T).map_mul p q)).trans
      (((pointHom n d T).map_mul _ _).trans
      ((congrArg₂ (fun x y => x*y) hp hq).symm.trans hm.symm)))

/-- Both-array comparison on every scheme test, not only affine ones. -/
theorem morphism_scheme_points (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ Unitriangular.glObject k n) :
    NaiveOrthogonal.schemePointsMulEquiv 0 X (p ≫ morphism n d) =
      point n d (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.schemePointsMulEquiv 0 X p) := by
  change NaiveOrthogonal.represented 0
    (NaiveOrthogonal.affineOverHomEquiv (targetRing (k := k) n d) X (p ≫ affineMap (coordinates n d))) = _
  have hc := SmoothSchemeCenterFactorization.coordinates_postcompose (targetRing (k := k) n d) X
    (coordinates (k := k) n d) p
  change NaiveOrthogonal.represented 0
    (NaiveOrthogonal.affineOverHomEquiv (targetRing (k := k) n d) X (p ≫ affineMap (coordinates n d))) = _
  exact (congrArg (NaiveOrthogonal.represented 0) hc).trans (by
    have h := coordinates_natural n d (NaiveOrthogonal.globalRing X)
      (affineMap (NaiveOrthogonal.affineOverHomEquiv (baseRing (k := k) n) X p))
    rw [AffineEtaleReduction.coordinates_affineMap] at h
    rw [h,NaiveOrthogonal.represented_lift]
    congr 1
    exact (affine_points_coordinates n (NaiveOrthogonal.globalRing X)
      (affineMap (NaiveOrthogonal.affineOverHomEquiv (baseRing (k := k) n) X p))).trans
        (congrArg (NaiveOrthogonal.represented 0) (AffineEtaleReduction.coordinates_affineMap (baseRing (k := k) n)
          (NaiveOrthogonal.affineOverHomEquiv (baseRing (k := k) n) X p))))

/-- Finite coordinate tensor space, numbered only to match the existing
finite-basis representation formulation. Its pure coordinates are proved above. -/
def basis : Basis (Fin (rank n d)) k (FiniteTensorMatrix.Index n d → k) :=
  (Pi.basisFun k _).reindex (FiniteTensorMatrix.number n d)

variable {E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
/-- Apply the tensor-power group morphism to a representation. -/
def representation (r : SchemeLinear.Representation E b) : SchemeLinear.Representation E (basis (k := k) n d) := by
  letI := morphism_isMonHom (k := k) n d
  exact ⟨r.morphism ≫ morphism n d,CategoryTheory.instIsMonHomComp _ _⟩

/-- Whole ALL-scheme point matrices of the constructed representation. -/
theorem representation_scheme_points (r : SchemeLinear.Representation E b)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    NaiveOrthogonal.schemePointsMulEquiv 0 X (p ≫ (representation n d b r).morphism) =
      point n d (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.schemePointsMulEquiv 0 X (p ≫ r.morphism)) := by
  change NaiveOrthogonal.schemePointsMulEquiv 0 X
    (p ≫ (r.morphism ≫ morphism n d)) = _
  rw [← Category.assoc,morphism_scheme_points]
end LocalDensityMass.TensorPowerScheme
