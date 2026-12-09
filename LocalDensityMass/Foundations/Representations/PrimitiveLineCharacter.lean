import LocalDensityMass.Foundations.Unipotence.SchemeLinearUnipotence
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineGroupPointProductTest

/-! A preserved primitive line gives a one-dimensional group scheme
representation. Scalars are universal coordinate contractions. No
character, group law or triviality certificate is received. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj BigOperators
open scoped Matrix
universe u
namespace LocalDensityMass.PrimitiveLine
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] {V : Type u} [AddCommGroup V] [Module k V]
  {n : ℕ} (b : Basis (Fin n) k V) (r : SchemeLinear.Representation (affine (A := k) R) b)
  (v w : Fin n → k)

def extend (T : Type u) [CommRing T] [Algebra k T] (v : Fin n → k) : Fin n → T :=
  fun i => algebraMap k T (v i)
def functional (T : Type u) [CommRing T] [Algebra k T] (z : Fin n → T) : T :=
  dotProduct (extend T w) z

variable (hp : dotProduct w v = 1)
include hp in
theorem functional_vector (T : Type u) [CommRing T] [Algebra k T] :
    functional w T (extend T v) = 1 := by
  simpa only [functional,extend,dotProduct,map_sum,map_mul,map_one] using congrArg (algebraMap k T) hp

theorem functional_smul (T : Type u) [CommRing T] [Algebra k T] (c : T) (z : Fin n → T) :
    functional w T (c • z) = c * functional w T z := by
  simp [functional,dotProduct,Finset.mul_sum,mul_left_comm]

def scalar (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) : T :=
  functional w T ((SchemeLinear.matrixPoints _ b r T p).matrix.mulVec (extend T v))

variable (hl : ∀ (T : Type u) [CommRing T] [Algebra k T],
  ∀ p : affine (A := k) T ⟶ affine (A := k) R,
    ∃ c : T, (SchemeLinear.matrixPoints _ b r T p).matrix.mulVec (extend T v) = c • extend T v)
include hp hl in
/-- The whole action has the scalar obtained by its primitive contraction. -/
theorem eigen (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    (SchemeLinear.matrixPoints _ b r T p).matrix.mulVec (extend T v) =
      scalar R b r v w T p • extend T v := by
  obtain ⟨c,hc⟩ := hl T p
  have hs : scalar R b r v w T p = c := by
    rw [scalar,hc,functional_smul,functional_vector v w hp,mul_one]
  rw [hs]
  exact hc

include hp in
theorem scalar_one (T : Type u) [CommRing T] [Algebra k T] :
    scalar R b r v w T 1 = 1 := by
  rw [scalar,map_one]
  change functional w T ((1 : Matrix (Fin n) (Fin n) T).mulVec (extend T v)) = 1
  rw [Matrix.one_mulVec,functional_vector v w hp]

include hp hl in
theorem scalar_mul (T : Type u) [CommRing T] [Algebra k T]
    (p q : affine (A := k) T ⟶ affine (A := k) R) :
    scalar R b r v w T (p*q) = scalar R b r v w T p * scalar R b r v w T q := by
  rw [scalar,map_mul]
  change functional w T (((SchemeLinear.matrixPoints _ b r T p).matrix *
    (SchemeLinear.matrixPoints _ b r T q).matrix).mulVec (extend T v)) = _
  rw [← Matrix.mulVec_mulVec,eigen R b r v w hp hl T q,Matrix.mulVec_smul,functional_smul]
  change scalar R b r v w T q * scalar R b r v w T p = _
  exact mul_comm _ _

/-- Every algebra map preserves the scalar coefficient. -/
theorem scalar_natural {T U : Type u} [CommRing T] [Algebra k T]
    [CommRing U] [Algebra k U] (f : T →ₐ[k] U)
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    scalar R b r v w U (affineMap f ≫ p) = f (scalar R b r v w T p) := by
  rw [scalar,SchemeLinear.matrixPoints_natural]
  simp [scalar,functional,extend,Matrix.mulVec,dotProduct,map_sum,map_mul,f.commutes,NaiveOrthogonal.Point.map]

/-- The inverse coefficient uses the retained inverse array. -/
theorem scalar_inverse_array (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    scalar R b r v w T p⁻¹ =
      functional w T ((SchemeLinear.matrixPoints _ b r T p).inverse.mulVec (extend T v)) := by
  rw [scalar,map_inv]
  rfl

theorem scalar_inverse_natural {T U : Type u} [CommRing T] [Algebra k T]
    [CommRing U] [Algebra k U] (f : T →ₐ[k] U)
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    scalar R b r v w U (affineMap f ≫ p)⁻¹ = f (scalar R b r v w T p⁻¹) := by
  rw [scalar_inverse_array,scalar_inverse_array,SchemeLinear.matrixPoints_natural]
  simp [functional,extend,Matrix.mulVec,dotProduct,map_sum,map_mul,f.commutes,NaiveOrthogonal.Point.map]

local instance lineModelIsAffine : IsAffine (affine (A := k) R).left := inferInstanceAs (IsAffine (Spec _))
local instance lineGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
/-- Both one-dimensional arrays, with true inverse identities. -/
def point (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    NaiveOrthogonal.Point (0 : Matrix (Fin 1) (Fin 1) k) T where
  matrix := fun _ _ => scalar R b r v w T p
  inverse := fun _ _ => scalar R b r v w T p⁻¹
  mul_inverse := by
    ext i j
    change (∑ x : Fin 1, scalar R b r v w T p * scalar R b r v w T p⁻¹) =
      (1 : Matrix (Fin 1) (Fin 1) T) i j
    rw [Fin.sum_univ_one]
    rw [← scalar_mul R b r v w hp hl T p p⁻¹,mul_inv_cancel,scalar_one R b r v w hp]
    simp [Matrix.one_apply,Subsingleton.elim i j]
  inverse_mul := by
    ext i j
    change (∑ x : Fin 1, scalar R b r v w T p⁻¹ * scalar R b r v w T p) =
      (1 : Matrix (Fin 1) (Fin 1) T) i j
    rw [Fin.sum_univ_one]
    rw [← scalar_mul R b r v w hp hl T p⁻¹ p,inv_mul_cancel,scalar_one R b r v w hp]
    simp [Matrix.one_apply,Subsingleton.elim i j]
  gram_eq := by
    let M : Matrix (Fin 1) (Fin 1) T := fun _ _ => scalar R b r v w T p
    have h0 : Matrix.map (0 : Matrix (Fin 1) (Fin 1) k) (algebraMap k T) =
        (0 : Matrix (Fin 1) (Fin 1) T) := by
      ext i j
      change algebraMap k T (0 : k) = 0
      exact map_zero (algebraMap k T)
    change Mᵀ * Matrix.map (0 : Matrix (Fin 1) (Fin 1) k) (algebraMap k T) * M =
      Matrix.map (0 : Matrix (Fin 1) (Fin 1) k) (algebraMap k T)
    rw [h0]
    simp

def pointHom (T : Type u) [CommRing T] [Algebra k T] :
    (affine (A := k) T ⟶ affine (A := k) R) →*
      NaiveOrthogonal.Point (0 : Matrix (Fin 1) (Fin 1) k) T where
  toFun := point R b r v w hp hl T
  map_one' := by
    apply NaiveOrthogonal.Point.ext
    · ext i j
      change scalar R b r v w T 1 = (1 : Matrix (Fin 1) (Fin 1) T) i j
      rw [scalar_one R b r v w hp]
      simp [Matrix.one_apply,Subsingleton.elim i j]
    · ext i j
      change scalar R b r v w T (1⁻¹) = (1 : Matrix (Fin 1) (Fin 1) T) i j
      rw [inv_one,scalar_one R b r v w hp]
      simp [Matrix.one_apply,Subsingleton.elim i j]
  map_mul' p q := by
    apply NaiveOrthogonal.Point.ext
    · ext i j
      change scalar R b r v w T (p*q) = ∑ x : Fin 1, scalar R b r v w T p * scalar R b r v w T q
      rw [Fin.sum_univ_one,scalar_mul R b r v w hp hl]
    · ext i j
      change scalar R b r v w T ((p*q)⁻¹) = ∑ x : Fin 1, scalar R b r v w T q⁻¹ * scalar R b r v w T p⁻¹
      rw [Fin.sum_univ_one,mul_inv_rev,scalar_mul R b r v w hp hl]

theorem point_natural {T U : Type u} [CommRing T] [Algebra k T]
    [CommRing U] [Algebra k U] (f : T →ₐ[k] U)
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    point R b r v w hp hl U (affineMap f ≫ p) = (point R b r v w hp hl T p).map 0 f := by
  apply NaiveOrthogonal.Point.ext
  · ext i j; exact scalar_natural R b r v w f p
  · ext i j; exact scalar_inverse_natural R b r v w f p

/-- Universal coordinates construct the GL1 map. -/
def coordinates : NaiveOrthogonal.Ring (0 : Matrix (Fin 1) (Fin 1) k) →ₐ[k] R :=
  NaiveOrthogonal.lift 0 (point R b r v w hp hl R (𝟙 _))

theorem coordinates_natural (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    (AffineEtaleReduction.coordinates R p).comp (coordinates R b r v w hp hl) =
      NaiveOrthogonal.lift 0 (point R b r v w hp hl T p) := by
  rw [coordinates,NaiveOrthogonal.lift_natural,← point_natural,affineMap_coordinates,Category.comp_id]

def morphism : affine (A := k) R ⟶ Unitriangular.glObject k 1 :=
  affineMap (coordinates R b r v w hp hl)

theorem morphism_points (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ morphism R b r v w hp hl) =
      point R b r v w hp hl T p := by
  have he : p ≫ morphism R b r v w hp hl = NaiveOrthogonal.affinePoint 0
      (NaiveOrthogonal.lift 0 (point R b r v w hp hl T p)) := by
    rw [← coordinates_natural]
    change p ≫ affineMap _ = affineMap _
    rw [affineMap_comp,affineMap_coordinates]
  exact (congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 T) he).trans
    ((NaiveOrthogonal.affinePointsMulEquiv_affinePoint 0 _).trans
      (NaiveOrthogonal.represented_lift 0 _))

theorem morphism_isMonHom : IsMonHom (morphism R b r v w hp hl) := by
  apply AffineGroupTest.isMonHom_of_point_products R
  intro T _ _ p q
  apply (NaiveOrthogonal.affinePointsMulEquiv 0 T).injective
  have h₁ := morphism_points R b r v w hp hl T p
  have h₂ := morphism_points R b r v w hp hl T q
  have hm := (NaiveOrthogonal.affinePointsMulEquiv 0 T).map_mul
    (p ≫ morphism R b r v w hp hl) (q ≫ morphism R b r v w hp hl)
  exact (morphism_points R b r v w hp hl T (p*q)).trans
    (((pointHom R b r v w hp hl T).map_mul _ _).trans
      ((congrArg₂ (fun x y => x*y) h₁ h₂).symm.trans hm.symm))

/-- Genuine one-dimensional scheme representation of the primitive line. -/
def representation : SchemeLinear.Representation (affine (A := k) R) (Pi.basisFun k (Fin 1)) :=
  ⟨morphism R b r v w hp hl,morphism_isMonHom R b r v w hp hl⟩

/-- Both arrays of the line representation recover its scalars. -/
theorem representation_points (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    SchemeLinear.matrixPoints _ (Pi.basisFun k (Fin 1)) (representation R b r v w hp hl) T p =
      point R b r v w hp hl T p := morphism_points R b r v w hp hl T p

include hp hl in
/-- Universal rational scheme unipotence trivializes the character on
every receiving algebra. The cancelled scalar is a nonzero base field
coefficient, hence a unit after every scalar map. -/
theorem scalar_trivial (hE : SchemeLinear.IsUnipotent (affine (A := k) R))
    (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) : scalar R b r v w T p = 1 := by
  obtain ⟨z,hz,hfix⟩ := SchemeLinear.all_algebra_fixed_of_unipotent
    (affine (A := k) R) (Pi.basisFun k (Fin 1)) (representation R b r v w hp hl) hE
  have hz₀ : z 0 ≠ 0 := by
    intro h
    apply hz
    funext i
    change z i = 0
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi]
    exact h
  have hhfun := congrArg ((Pi.basisFun k (Fin 1)).baseChange T).equivFun (hfix T p 1)
  simp only [SchemeLinear.operators_toLin,Basis.equivFun_apply,Matrix.repr_toLin,representation_points] at hhfun
  have hh := congrFun hhfun 0
  have he : scalar R b r v w T p * algebraMap k T (z 0) = algebraMap k T (z 0) := by
    simpa [point,Matrix.mulVec,dotProduct,Basis.baseChange_repr_tmul,Algebra.smul_def] using hh
  apply ((isUnit_iff_ne_zero.mpr hz₀).map (algebraMap k T)).mul_right_cancel
  simpa only [one_mul] using he

include w hp hl in
/-- The same chosen primitive vector is fixed, rather than merely some vector
of its line. This is an entire algebra-test equation, including nilpotents. -/
theorem vector_fixed (hE : SchemeLinear.IsUnipotent (affine (A := k) R))
    (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    (SchemeLinear.matrixPoints _ b r T p).matrix.mulVec (extend T v) = extend T v := by
  rw [eigen R b r v w hp hl,scalar_trivial R b r v w hp hl hE,one_smul]


/-- Whole scalar extension retains a line equation. -/
theorem line_map {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
    (f : T →ₐ[k] U) (M : Matrix (Fin n) (Fin n) T) (c : T)
    (hc : M.mulVec (extend T v) = c • extend T v) :
    (M.map f).mulVec (extend U v) = f c • extend U v := by
  funext i
  have h := congrArg f (congrFun hc i)
  simpa [extend,Matrix.mulVec,dotProduct,map_sum,map_mul,f.commutes,Algebra.smul_def] using h

/-- An arbitrary scheme point is recovered by its whole affine
coordinates, retaining both matrix arrays without identifying Gamma(Spec T) with T. -/
theorem matrixPoints_from_scheme (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ affine (A := k) R) :
    SchemeLinear.matrixPoints _ b r (NaiveOrthogonal.globalRing X)
      (affineMap (NaiveOrthogonal.affineOverHomEquiv R X p)) =
    NaiveOrthogonal.schemePointsMulEquiv 0 X (p ≫ r.morphism) := by
  let Q := NaiveOrthogonal.Ring (0 : Matrix (Fin n) (Fin n) k)
  let φ : Q →ₐ[k] R := AffineEtaleReduction.coordinates Q r.morphism
  let f := NaiveOrthogonal.affineOverHomEquiv R X p
  have hρ : r.morphism = affineMap φ := (affineMap_coordinates _ _).symm
  have hc : affineMap f ≫ r.morphism = affineMap (f.comp φ) :=
    (congrArg (fun z => affineMap f ≫ z) hρ).trans (affineMap_comp φ f).symm
  have ht : NaiveOrthogonal.affineOverHomEquiv Q X (p ≫ r.morphism) = f.comp φ :=
    (congrArg (NaiveOrthogonal.affineOverHomEquiv Q X)
      (congrArg (fun z => p ≫ z) hρ)).trans
      (SmoothSchemeCenterFactorization.coordinates_postcompose Q X φ p)
  change NaiveOrthogonal.affinePointsMulEquiv 0 (NaiveOrthogonal.globalRing X)
    (affineMap f ≫ r.morphism) = _
  exact (congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 (NaiveOrthogonal.globalRing X)) hc).trans
    ((NaiveOrthogonal.affinePointsMulEquiv_affinePoint 0 (f.comp φ)).trans
      (congrArg (NaiveOrthogonal.represented 0) ht.symm))


/-- One-dimensional both arrays are the unit arrays over every algebra. -/
theorem point_trivial (hE : SchemeLinear.IsUnipotent (affine (A := k) R))
    (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) : point R b r v w hp hl T p = 1 := by
  apply NaiveOrthogonal.Point.ext
  · ext i j
    change scalar R b r v w T p = (1 : Matrix (Fin 1) (Fin 1) T) i j
    rw [scalar_trivial R b r v w hp hl hE]
    simp [Matrix.one_apply,Subsingleton.elim i j]
  · ext i j
    change scalar R b r v w T p⁻¹ = (1 : Matrix (Fin 1) (Fin 1) T) i j
    rw [scalar_trivial R b r v w hp hl hE]
    simp [Matrix.one_apply,Subsingleton.elim i j]

include hp hl in
/-- The group morphism itself is trivial, rather than only
its values at geometric or reduced tests. -/
theorem morphism_trivial (hE : SchemeLinear.IsUnipotent (affine (A := k) R)) :
    morphism R b r v w hp hl = (1 : affine (A := k) R ⟶ Unitriangular.glObject k 1) := by
  apply (NaiveOrthogonal.affinePointsMulEquiv 0 R).injective
  have h := morphism_points R b r v w hp hl R (𝟙 _)
  exact (congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 R)
    (Category.id_comp (morphism R b r v w hp hl)).symm).trans
      (h.trans ((point_trivial R b r v w hp hl hE R (𝟙 _)).trans
        (map_one (NaiveOrthogonal.affinePointsMulEquiv 0 R)).symm))

end LocalDensityMass.PrimitiveLine
