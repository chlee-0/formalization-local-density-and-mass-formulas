import LocalDensityMass.Geometry.Components.OddComponents.TwistedOrbitPointPartitionCore
import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricImagePointsCore
import LocalDensityMass.Foundations.Smoothness.OrbitEtaleCore

/-! Whole open orbit images form the geometric point partition on
every prime. Jacobson finite type, not point-density or reducedness certificates,
promotes the proved entire point equations. Connectedness gives transitivity. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineTwistedOrbit
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [GrpObj (affine (A := k) R)]
variable (F : R →ₐ[k] R) [IsMonHom (affineMap F)]

/-- Whole scheme image of the orbit map. -/
def image (x : Points (k := k) R) : Set (PrimeSpectrum R) :=
  Set.range (LangCotangent.orbit R F x).left

theorem image_self (x : Points (k := k) R) : GeometricImagePoint.prime (coordinates R x) ∈ image R F x := by
  apply (image_iff_class R F x (coordinates R x)).mpr
  rw [affineMap_coordinates]

variable (hOpen : ∀ x : Points (k := k) R, IsOpen (image R F x))

include hOpen in
/-- Equal point orbit classes give equal entire open scheme images. -/
theorem image_eq_of_class {x y : Points (k := k) R} (hxy : pointClass R F x = pointClass R F y) :
    image R F x = image R F y := by
  apply GeometricImagePoint.open_ext (K := k) (hOpen x) (hOpen y)
  intro ε
  change GeometricImagePoint.prime ε ∈ Set.range (LangCotangent.orbit R F x).left ↔
    GeometricImagePoint.prime ε ∈ Set.range (LangCotangent.orbit R F y).left
  rw [image_iff_class, image_iff_class, hxy]

include hOpen in
/-- The full scheme image partition remembers exactly the point orbit classes. -/
theorem image_eq_iff (x y : Points (k := k) R) : image R F x = image R F y ↔
    pointClass R F x = pointClass R F y := by
  constructor
  · intro h
    have hx := image_self R F x
    rw [h] at hx
    have he := (image_iff_class R F y (coordinates R x)).mp hx
    rw [affineMap_coordinates] at he
    exact he.symm
  · exact image_eq_of_class R F hOpen

include hOpen in
/-- Different orbit classes have disjoint whole scheme images, including non-closed primes. -/
theorem image_disjoint {x y : Points (k := k) R} (hxy : pointClass R F x ≠ pointClass R F y) :
    Disjoint (image R F x) (image R F y) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro h
  obtain ⟨ε, hx, hy⟩ := GeometricImagePoint.point_in_locallyClosed (K := k) h
    ((hOpen x).inter (hOpen y)).isLocallyClosed
  have hex := (image_iff_class R F x ε).mp hx
  have hey := (image_iff_class R F y ε).mp hy
  exact hxy (hex.trans hey.symm)

include hOpen in
/-- Orbit images cover every prime; geometric points are not assumed to cover primes. -/
theorem image_cover : (⋃ x : Points (k := k) R, image R F x) = Set.univ := by
  apply GeometricImagePoint.open_ext (K := k) (isOpen_iUnion hOpen) isOpen_univ
  intro ε
  constructor
  · intro _; trivial
  · intro _
    apply Set.mem_iUnion.mpr
    exact ⟨affineMap ε, (image_iff_class R F (affineMap ε) ε).mpr rfl⟩

include hOpen in
/-- Whole orbit complement is the union of the distinct orbit images. -/
theorem image_compl (x : Points (k := k) R) :
    (image R F x)ᶜ = ⋃ (y : Points (k := k) R) (_ : pointClass R F y ≠ pointClass R F x), image R F y := by
  ext q
  constructor
  · intro hq
    have hc : q ∈ ⋃ y : Points (k := k) R, image R F y := by rw [image_cover R F hOpen]; trivial
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hc
    have hne : pointClass R F y ≠ pointClass R F x := by
      intro he
      rw [image_eq_of_class R F hOpen he] at hy
      exact hq hy
    exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hne, hy⟩⟩
  · intro hq
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hne, hy⟩ := Set.mem_iUnion.mp hy
    exact fun hx => Set.disjoint_left.mp (image_disjoint R F hOpen hne) hy hx

include hOpen in
theorem image_isClopen (x : Points (k := k) R) : IsClopen (image R F x) := by
  refine ⟨?_, hOpen x⟩
  have hc : IsOpen (image R F x)ᶜ := by
    rw [image_compl R F hOpen x]
    exact isOpen_iUnion (fun y => isOpen_iUnion (fun _ => hOpen y))
  simpa only [compl_compl] using hc.isClosed_compl

include hOpen in
/-- Same geometric connectedness forces every orbit image to be the whole scheme. -/
theorem image_eq_univ [ConnectedSpace (PrimeSpectrum R)] (x : Points (k := k) R) :
    image R F x = Set.univ :=
  (image_isClopen R F hOpen x).eq_univ ⟨GeometricImagePoint.prime (coordinates R x), image_self R F x⟩

include hOpen in
/-- Entire geometric-point orbit map is surjective, constructed from its whole scheme image. -/
theorem act_surjective [ConnectedSpace (PrimeSpectrum R)] (x : Points (k := k) R) :
    Function.Surjective (act R F x) := by
  intro y
  have h : GeometricImagePoint.prime (coordinates R y) ∈ image R F x := by
    rw [image_eq_univ R F hOpen x]; trivial
  have he := (image_iff_class R F x (coordinates R y)).mp h
  rw [affineMap_coordinates] at he
  exact (class_eq_iff R F x y).mp he
end LocalDensityMass.AffineTwistedOrbit

namespace LocalDensityMass.ScalarLang
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (κ : Type u) [Field κ] [Fintype κ]
variable (R : Type u) [CommRing R] [Algebra κ R] [GrpObj (affine (A := κ) R)]
variable (E : Type u) [Field E] [Algebra κ E] [IsAlgClosed E]
local instance surjectiveRight : Algebra E (R ⊗[κ] E) := Algebra.TensorProduct.rightAlgebra
local instance surjectiveGroup : GrpObj (affine (A := E) (R ⊗[κ] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := κ) R E
variable [Algebra.Smooth κ R] [ConnectedSpace (PrimeSpectrum (R ⊗[κ] E))]

/-- Finite-field Lang on the same smooth geometrically connected scalar group. -/
theorem lang_affinePoints_surjective :
    Function.Surjective (fun p : affine (A := E) E ⟶ affine (A := E) (R ⊗[κ] E) => p ≫ lang κ R E) := by
  letI := scalarSmooth κ R E
  letI : IsMonHom (affineMap (FiniteFieldScheme.scalarCoordinateFrobenius κ R E)) :=
    frobenius_isMonHom κ R E
  have ho : ∀ x : AffineTwistedOrbit.Points (k := E) (R ⊗[κ] E),
      IsOpen (AffineTwistedOrbit.image (R ⊗[κ] E) (FiniteFieldScheme.scalarCoordinateFrobenius κ R E) x) :=
    fun x => orbit_range_isOpen κ R E x
  have hs := AffineTwistedOrbit.act_surjective (R ⊗[κ] E)
    (FiniteFieldScheme.scalarCoordinateFrobenius κ R E) ho 1
  change Function.Surjective (fun p => p ≫ LangCotangent.orbit (R ⊗[κ] E)
    (FiniteFieldScheme.scalarCoordinateFrobenius κ R E) 1) at hs
  rw [lang_eq_orbit_one]
  exact hs
end LocalDensityMass.ScalarLang
