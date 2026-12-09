import LocalDensityMass.Geometry.WallForm.LinearAlgebraWallForm
import LocalDensityMass.Geometry.WallForm.WallBlock

/-! Wall forms on every scalar h-isometry, integral image
lattices and the same fraction field. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open Matrix
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
variable {T : Type*} [CommRing T] [Algebra A T]

/-- Scalar Gram h, retaining all coefficients. -/
def wallPairing (T : Type*) [CommRing T] [Algebra A T] :
    LinearMap.BilinForm T (Fin n → T) := (L.gram.map (algebraMap A T)).toBilin'

/-- The point automorphism, using both matrices. -/
def wallAutomorphism (g : NaiveOrthogonal.Point L.gram T) : (Fin n → T) ≃ₗ[T] (Fin n → T) :=
  NaiveOrthogonal.linearEquiv L.gram (Pi.basisFun T (Fin n)) g

/-- Every h-point supplies the full isometry equation internally. -/
theorem wallAutomorphism_preserves (g : NaiveOrthogonal.Point L.gram T) (x y : Fin n → T) :
    L.wallPairing T (L.wallAutomorphism g x) (L.wallAutomorphism g y)=L.wallPairing T x y :=
  NaiveOrthogonal.linearEquiv_preserves L.gram (Pi.basisFun T (Fin n))
    (L.wallPairing T) (by rw [wallPairing, LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']) g x y

/-- The whole moved map is the matrix I-g, not a supplied image model. -/
theorem wallMoved_eq (g : NaiveOrthogonal.Point L.gram T) :
    WallForm.moved (L.wallAutomorphism g)=(1-g.matrix).mulVecLin := by
  apply LinearMap.ext
  intro x
  change x-Matrix.toLin (Pi.basisFun T (Fin n)) (Pi.basisFun T (Fin n)) g.matrix x=(1-g.matrix)*ᵥ x
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Same S_g over a field; same M_g over integral scalars. -/
abbrev wallSpace (g : NaiveOrthogonal.Point L.gram T) := WallForm.Space (L.wallAutomorphism g)

/-- Image coordinate, preserving its preimage. -/
def wallImage (g : NaiveOrthogonal.Point L.gram T) (x : Fin n → T) : L.wallSpace g :=
  WallForm.image (L.wallAutomorphism g) x

/-- Full Wall form, with every isometry premise proved from the point. -/
def wallForm (g : NaiveOrthogonal.Point L.gram T) : LinearMap.BilinForm T (L.wallSpace g) :=
  WallForm.form (L.wallPairing T) (L.wallAutomorphism g) (L.wallAutomorphism_preserves g)

/-- The full moved range agrees with the matrix range. -/
theorem wallSpace_eq (g : NaiveOrthogonal.Point L.gram T) :
    WallForm.Space (L.wallAutomorphism g)=LinearMap.range (1-g.matrix).mulVecLin := by
  rw [WallForm.Space, wallMoved_eq]

/-- Every image coordinate is exactly (I-g)x. -/
theorem wallImage_val (g : NaiveOrthogonal.Point L.gram T) (x : Fin n → T) :
    (L.wallImage g x).val=(1-g.matrix)*ᵥ x := by
  change WallForm.moved (L.wallAutomorphism g) x=(1-g.matrix)*ᵥ x
  rw [wallMoved_eq]
  rfl

/-- Full source eq3a with every scalar and coordinate retained. -/
theorem wallForm_eq3a (g : NaiveOrthogonal.Point L.gram T) (v : L.wallSpace g) (y : Fin n → T) :
    L.wallForm g v (L.wallImage g y)=L.wallPairing T v.val y :=
  WallForm.apply_image _ _ _ v y

/-- Scalar h remains symmetric. -/
theorem wallPairing_symmetric : (L.wallPairing T).IsSymm := by
  apply matrix_bilin_symmetric
  ext i j
  exact congrArg (algebraMap A T) (L.gram_symmetric.apply i j)

/-- Both entire source eq3b equations, without inverse two. -/
theorem wallForm_eq3b (g : NaiveOrthogonal.Point L.gram T) (v w : L.wallSpace g) :
    L.wallForm g v w+L.wallForm g w v=L.wallPairing T v.val w.val ∧
    2*L.wallForm g v v=L.wallPairing T v.val v.val :=
  ⟨WallForm.symmetric_sum _ _ _ L.wallPairing_symmetric v w,
    WallForm.diagonal _ _ _ L.wallPairing_symmetric v⟩

/-- The F Wall form is two-sided nondegenerate. -/
theorem wallForm_fraction_nondegenerate (g : NaiveOrthogonal.Point L.gram F) :
    (L.wallForm g).Nondegenerate :=
  WallForm.nondegenerate _ _ _ L.generic_nondegenerate

/-- The full base-field pairing uniquely determines (I-g)x in S_g. -/
theorem wallForm_fraction_characterization (g : NaiveOrthogonal.Point L.gram F)
    (w : L.wallSpace g) (x : Fin n → F) :
    (∀ v, L.wallForm g v w=L.wallPairing F v.val x) ↔ w=L.wallImage g x :=
  WallForm.characterizes_image _ _ _ L.generic_nondegenerate w x

/-- Full scalar Wall-form uniqueness. -/
theorem wallForm_unique (g : NaiveOrthogonal.Point L.gram T)
    (b : LinearMap.BilinForm T (L.wallSpace g))
    (hb : ∀ v y, b v (L.wallImage g y)=L.wallPairing T v.val y) : b=L.wallForm g :=
  WallForm.unique _ _ _ b hb

/-- Integral χ(v,M_g), using every image-lattice value. -/
def integralWallImageIdeal (g : NaiveOrthogonal.Point L.gram A) (v : L.wallSpace g) : Ideal A :=
  WallForm.imageIdeal (L.wallPairing A) (L.wallAutomorphism g) (L.wallAutomorphism_preserves g) v

/-- Exact integral pairing ideal h(v,L). -/
def integralWallPairingIdeal (g : NaiveOrthogonal.Point L.gram A) (v : L.wallSpace g) : Ideal A :=
  Ideal.span (Set.range (fun y : Fin n → A => L.h v.val y))

/-- Source eq3c for the unsaturated image lattice M_g=(I-g)L. -/
theorem integralWallForm_eq3c (g : NaiveOrthogonal.Point L.gram A) (v : L.wallSpace g) :
    L.integralWallImageIdeal g v=L.integralWallPairingIdeal g v := by
  rw [integralWallImageIdeal, WallForm.ideal_eq]
  simp only [WallForm.pairingIdeal, wallPairing, Algebra.algebraMap_self]
  rfl

/-- The scalar image inclusion retains every coordinate and preimage. -/
def wallScalarImage (g : NaiveOrthogonal.Point L.gram A) (T : Type*) [CommRing T] [Algebra A T]
    (v : L.wallSpace g) : ↥(L.wallSpace (NaiveOrthogonal.Point.map L.gram (Algebra.ofId A T) g)) := by
  refine ⟨fun i => algebraMap A T (v.val i), ?_⟩
  rcases v.property with ⟨x,hx⟩
  refine ⟨fun i => algebraMap A T (x i), ?_⟩
  rw [L.wallMoved_eq] at hx ⊢
  ext i
  change ((1-g.matrix.map (algebraMap A T))*ᵥ (fun i => algebraMap A T (x i))) i=algebraMap A T (v.val i)
  rw [show (1-g.matrix.map (algebraMap A T))=(1-g.matrix).map (algebraMap A T) by simp only [Matrix.map_sub (algebraMap A T) (map_sub _), Matrix.map_one (algebraMap A T) (map_zero _) (map_one _)]]
  calc
    _ = algebraMap A T (((1-g.matrix)*ᵥ x) i) :=
      (RingHom.map_mulVec (algebraMap A T) (1-g.matrix) x i).symm
    _ = algebraMap A T (v.val i) := congrArg (algebraMap A T) (congrArg (fun z => z i) hx)

/-- Scalar inclusion applied to the whole image coordinate. -/
theorem wallScalarImage_image (g : NaiveOrthogonal.Point L.gram A) (x : Fin n → A) :
    L.wallScalarImage g T (L.wallImage g x)=
      L.wallImage (NaiveOrthogonal.Point.map L.gram (Algebra.ofId A T) g) (fun i => algebraMap A T (x i)) := by
  apply Subtype.ext
  rw [wallImage_val]
  change (fun i => algebraMap A T ((L.wallImage g x).val i))=_
  rw [wallImage_val]
  ext i
  change _=((1-g.matrix.map (algebraMap A T))*ᵥ (fun j => algebraMap A T (x j))) i
  rw [show (1-g.matrix.map (algebraMap A T))=(1-g.matrix).map (algebraMap A T) by simp only [Matrix.map_sub (algebraMap A T) (map_sub _), Matrix.map_one (algebraMap A T) (map_zero _) (map_one _)]]
  exact RingHom.map_mulVec (algebraMap A T) (1-g.matrix) x i

/-- All Wall coefficients commute with scalar extension, even nonflat receiving rings. -/
theorem wallForm_scalar (g : NaiveOrthogonal.Point L.gram A) (v w : L.wallSpace g) :
    L.wallForm (NaiveOrthogonal.Point.map L.gram (Algebra.ofId A T) g)
      (L.wallScalarImage g T v) (L.wallScalarImage g T w)=algebraMap A T (L.wallForm g v w) := by
  rcases w.property with ⟨y,hy⟩
  have hw : w=L.wallImage g y := Subtype.ext hy.symm
  rw [hw,wallScalarImage_image,wallForm_eq3a,wallForm_eq3a]
  simp only [wallPairing, Matrix.toBilin'_apply, Matrix.map_apply, map_sum, map_mul,
    wallScalarImage, Algebra.algebraMap_self, RingHom.id_apply]

/-- The A-linear inclusion of the image lattice into its scalar image. -/
def wallScalarImageLinear (g : NaiveOrthogonal.Point L.gram A) :
    L.wallSpace g →ₗ[A] L.wallSpace (NaiveOrthogonal.Point.map L.gram (Algebra.ofId A T) g) where
  toFun := L.wallScalarImage g T
  map_add' v w := by
    apply Subtype.ext
    funext i
    exact map_add (algebraMap A T) _ _
  map_smul' a v := by
    apply Subtype.ext
    funext i
    simp [wallScalarImage, Algebra.smul_def]

/-- The generic image embedding is injective. No saturation of M_g is used. -/
theorem wallScalarImage_fraction_injective (g : NaiveOrthogonal.Point L.gram A) :
    Function.Injective (L.wallScalarImage g F) := by
  intro v w hvw
  apply Subtype.ext
  funext i
  exact IsFractionRing.injective A F (congrArg (fun z => z.val i) hvw)

/-- χ_F on the embedded M_g is integral, with its full χ_A value. -/
theorem wallForm_fraction_integral (g : NaiveOrthogonal.Point L.gram A) (v w : L.wallSpace g) :
    ∃ a : A, L.wallForm (NaiveOrthogonal.Point.map L.gram (Algebra.ofId A F) g)
      (L.wallScalarImage g F v) (L.wallScalarImage g F w)=algebraMap A F a :=
  ⟨L.wallForm g v w,L.wallForm_scalar g v w⟩

/-- Every generic value on the embedded M_g is exactly an embedded pairing value. -/
theorem wallForm_fraction_value_range (g : NaiveOrthogonal.Point L.gram A) (v : L.wallSpace g) :
    Set.range (fun w : L.wallSpace g => L.wallForm (NaiveOrthogonal.Point.map L.gram (Algebra.ofId A F) g)
      (L.wallScalarImage g F v) (L.wallScalarImage g F w))=
      Set.range (fun y : Fin n → A => algebraMap A F (L.h v.val y)) := by
  have hv := WallForm.value_range (L.wallPairing A) (L.wallAutomorphism g)
    (L.wallAutomorphism_preserves g) v
  simp only [wallPairing, Algebra.algebraMap_self] at hv
  change Set.range (fun w : L.wallSpace g => L.wallForm _ _ _)=_
  simp_rw [wallForm_scalar]
  change Set.range ((algebraMap A F) ∘ (fun w : L.wallSpace g => L.wallForm g v w))=_
  rw [Set.range_comp]
  rw [show Set.range (fun w : L.wallSpace g => L.wallForm g v w)=Set.range (fun y : Fin n → A => L.h v.val y) from hv]
  rw [← Set.range_comp]
  rfl

/-- Full source C block consists of the integral Wall values on the image columns. -/
theorem integralWallBlockC_wallForm (g : NaiveOrthogonal.Point L.gram A)
    {j : ℕ} (W : Matrix (Fin n) (Fin j) A) (r c : Fin j) :
    L.integralWallBlockC g W r c=L.wallForm g
      (L.wallImage g (fun i => W i r)) (L.wallImage g (fun i => W i c)) := by
  rw [wallForm_eq3a,wallImage_val]
  simp only [integralWallBlockC, integralWallBlockZ, WallBlock.coefficients,
    wallPairing, Algebra.algebraMap_self, Matrix.toBilin'_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, RingHom.id_apply, Matrix.mulVec, dotProduct]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
end LocalDensityMass.BasedLattice
