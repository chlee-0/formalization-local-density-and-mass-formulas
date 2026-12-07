import LocalDensityMass.Foundations.GroupSchemes.ConnectedFamilies
import LocalDensityMass.Foundations.OrthogonalGroups.IsometryAlgebraMapBasic

/-! Reflection elements and their geometric component classes.
The universal reflection lifts from the smooth reflection open. Evaluating this
family at points over smooth algebras gives all the reflected geometric points
of a fixed supported index, with a common component class. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The universal reflection on the smooth principal open induces a map on the coordinate
algebra of the family. -/
def reflectionFamilyAlgebraMap (m j : ℕ) :
    (L.geometricDilatationStage D m).carrier →ₐ[A]
      L.ReflectionOpenRing D.uniformizer j D.uniformizer_irreducible.ne_zero := by
  letI := L.reflectionOpen_smooth D.uniformizer j D.uniformizer_irreducible.ne_zero
  exact L.isometryAlgebraMap D m _
    (L.reflectionMatrixPoint D.uniformizer j D.uniformizer_irreducible.ne_zero
      (L.reflectionUniversalPoint D.uniformizer j D.uniformizer_irreducible.ne_zero))

/-- All full-family naive coordinate values retain the reflection map. -/
theorem reflectionFamilyAlgebraMap_comparison (m j : ℕ) :
    (L.reflectionFamilyAlgebraMap D m j).comp
      (L.geometricDilatationSourceCoordinateMap D m) =
      L.reflectionCoordinateHom D.uniformizer j D.uniformizer_irreducible.ne_zero := by
  letI := L.reflectionOpen_smooth D.uniformizer j D.uniformizer_irreducible.ne_zero
  exact L.isometryAlgebraMap_comparison D m _ _

/-- Evaluating the universal reflection at any smooth-algebra point of the principal open
gives its full reflected matrix. -/
theorem reflectionFamilyAlgebraMap_evaluation (m j : ℕ) (S : Type u)
    [CommRing S] [Algebra A S] [Algebra.Smooth A S]
    (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S) :
    ((L.reflectionOpenRepresented D.uniformizer j D.uniformizer_irreducible.ne_zero S).symm p).comp
      (L.reflectionFamilyAlgebraMap D m j) =
    L.isometryAlgebraMap D m S
      (L.reflectionMatrixPoint D.uniformizer j D.uniformizer_irreducible.ne_zero p) := by
  letI := L.reflectionOpen_smooth D.uniformizer j D.uniformizer_irreducible.ne_zero
  rw [reflectionFamilyAlgebraMap, isometryAlgebraMap_natural]
  congr 1
  change NaiveOrthogonal.Point.map L.gram _
    (L.reflectionMatrixPoint D.uniformizer j D.uniformizer_irreducible.ne_zero
      (L.reflectionUniversalPoint D.uniformizer j D.uniformizer_irreducible.ne_zero)) = _
  rw [← L.reflectionMatrixPoint_natural]
  congr 1
  have h := L.reflectionOpenRepresented_natural D.uniformizer j
    D.uniformizer_irreducible.ne_zero
    (L.ReflectionOpenRing D.uniformizer j D.uniformizer_irreducible.ne_zero)
    ((L.reflectionOpenRepresented D.uniformizer j D.uniformizer_irreducible.ne_zero S).symm p)
    (AlgHom.id A _)
  simpa only [AlgHom.comp_id, reflectionUniversalPoint, Equiv.apply_symm_apply] using h.symm

/-- The same algebra map is the same chosen smooth-family lift, not an
independently supplied family or coordinate comparison certificate. -/
theorem reflectionFamilyAlgebraMap_scheme (m j : ℕ) :
    let X := Over.mk (L.reflectionOpenProjection D.uniformizer j D.uniformizer_irreducible.ne_zero)
    letI : Smooth X.hom := L.reflectionOpenProjection_smooth _ _ _
    let f : X ⟶ Over.mk (projection L.gram) :=
      Over.homMk (L.reflectionNaiveMorphism D.uniformizer j D.uniformizer_irreducible.ne_zero)
        (L.reflectionNaiveMorphism_over _ _ _)
    affineMap (L.reflectionFamilyAlgebraMap D m j) = L.smoothFamilyLift D m X f := by
  let X := Over.mk (L.reflectionOpenProjection D.uniformizer j D.uniformizer_irreducible.ne_zero)
  letI : Smooth X.hom := L.reflectionOpenProjection_smooth _ _ _
  apply (L.geometricDilatationSource_smoothSchemeHomEquiv D m X).injective
  change affineMap (L.reflectionFamilyAlgebraMap D m j) ≫
    affineMap (L.geometricDilatationSourceCoordinateMap D m) = _
  rw [← affineMap_comp, reflectionFamilyAlgebraMap_comparison]
  exact (L.smoothFamilyLift_comparison D m X _).symm

/-- The entire lifted reflection family squares to the identity for the
retained group law, before passing to any component quotient. -/
theorem reflectionFamily_mul_self (m j : ℕ) :
    affineMap (L.reflectionFamilyAlgebraMap D m j) *
      affineMap (L.reflectionFamilyAlgebraMap D m j) = 1 := by
  let S := L.ReflectionOpenRing D.uniformizer j D.uniformizer_irreducible.ne_zero
  letI := L.reflectionOpen_smooth D.uniformizer j D.uniformizer_irreducible.ne_zero
  letI : Smooth (affine (A := A) S).hom := L.reflectionOpenProjection_smooth _ _ _
  letI := NaiveOrthogonal.groupObject L.gram
  letI : GrpObj (affine (A := A) (NaiveOrthogonal.Ring L.gram)) :=
    NaiveOrthogonal.groupObject L.gram
  apply (L.geometricDilatationSource_smoothPointsMulEquiv D m (affine (A := A) S)).injective
  rw [map_mul, map_one]
  change (affineMap (L.reflectionFamilyAlgebraMap D m j) ≫
      affineMap (L.geometricDilatationSourceCoordinateMap D m)) *
    (affineMap (L.reflectionFamilyAlgebraMap D m j) ≫
      affineMap (L.geometricDilatationSourceCoordinateMap D m)) = 1
  rw [← affineMap_comp, reflectionFamilyAlgebraMap_comparison]
  apply (NaiveOrthogonal.affinePointsMulEquiv L.gram S).injective
  have hp : NaiveOrthogonal.affinePointsMulEquiv L.gram S
      (affineMap (L.reflectionCoordinateHom D.uniformizer j D.uniformizer_irreducible.ne_zero)) =
    L.reflectionMatrixPoint D.uniformizer j D.uniformizer_irreducible.ne_zero
      (L.reflectionUniversalPoint D.uniformizer j D.uniformizer_irreducible.ne_zero) := by
    exact (NaiveOrthogonal.affinePointsMulEquiv_affinePoint L.gram
      (L.reflectionCoordinateHom D.uniformizer j D.uniformizer_irreducible.ne_zero)).trans
      (NaiveOrthogonal.represented_lift _ _)
  let e := NaiveOrthogonal.affinePointsMulEquiv L.gram S
  exact (e.map_mul _ _).trans ((congrArg₂ (fun a b => a * b) hp hp).trans
    ((L.reflectionMatrixPoint_mul_self _ _ _ _).trans e.map_one.symm))

section GeometricPoints
variable (R S : Type u) [CommRing R] [Algebra A R] [CommRing S] [Algebra A S]

/-- An algebra point and residue-field scalar map give its geometric point. No residue model or point/extension certificate. -/
def geometricAlgebraPoint :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (S →ₐ[A] AlgebraicClosure κ) → (R →ₐ[A] S) →
    (Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶
      pullback (affine (A := A) R).hom (geometricResidueMap (A := A) D)) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ f
  exact pullback.lift (Spec.map (CommRingCat.ofHom (ρ.comp f).toRingHom)) (𝟙 _) (by
    change Spec.map (CommRingCat.ofHom (ρ.comp f).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A R)) = _
    rw [← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((ρ.comp f).toRingHom.comp (algebraMap A R))) = _
    simp only [Category.id_comp]
    congr 1
    ext a
    exact (ρ.comp f).commutes a)

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Both projections preserve all integral algebra and field values. -/
theorem geometricAlgebraPoint_fst :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ) (f : R →ₐ[A] S),
    geometricAlgebraPoint D R S ρ f ≫
      pullback.fst (affine (A := A) R).hom (geometricResidueMap (A := A) D) =
        Spec.map (CommRingCat.ofHom (ρ.comp f).toRingHom) := by
  intro ρ f
  exact pullback.lift_fst _ _ _

omit [IsAdicComplete (maximalIdeal A) A] in
theorem geometricAlgebraPoint_snd :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ) (f : R →ₐ[A] S),
    geometricAlgebraPoint D R S ρ f ≫
      pullback.snd (affine (A := A) R).hom (geometricResidueMap (A := A) D) = 𝟙 _ := by
  intro ρ f
  exact pullback.lift_snd _ _ _
omit [IsAdicComplete (maximalIdeal A) A] in
/-- Geometric evaluation commutes with the algebra comparison, retaining
all source coefficients and both field/integral pullback projections. -/
theorem geometricAlgebraPoint_map (B : Type u) [CommRing B] [Algebra A B] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ) (f : B →ₐ[A] S) (g : R →ₐ[A] B),
    geometricAlgebraPoint D B S ρ f ≫
      ((Over.pullback (geometricResidueMap (A := A) D)).map (affineMap g)).left =
    geometricAlgebraPoint D R S ρ (f.comp g) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ f g
  let b := geometricResidueMap (A := A) D
  let v := ((Over.pullback b).map (affineMap g)).left
  let x := geometricAlgebraPoint D B S ρ f
  let y := geometricAlgebraPoint D R S ρ (f.comp g)
  have hvfst : v ≫ pullback.fst (affine (A := A) R).hom b =
      pullback.fst (affine (A := A) B).hom b ≫ (affineMap g).left := by
    simp only [v, Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  have hvsnd : v ≫ pullback.snd (affine (A := A) R).hom b =
      pullback.snd (affine (A := A) B).hom b := by
    simp only [v, Over.pullback_map_left]
    exact pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · calc
      (x ≫ v) ≫ pullback.fst (affine (A := A) R).hom b =
          x ≫ (v ≫ pullback.fst (affine (A := A) R).hom b) := Category.assoc _ _ _
      _ = x ≫ (pullback.fst (affine (A := A) B).hom b ≫ (affineMap g).left) :=
        congrArg (fun q => x ≫ q) hvfst
      _ = (x ≫ pullback.fst (affine (A := A) B).hom b) ≫ (affineMap g).left :=
        (Category.assoc _ _ _).symm
      _ = Spec.map (CommRingCat.ofHom (ρ.comp f).toRingHom) ≫ (affineMap g).left :=
        congrArg (fun q => q ≫ (affineMap g).left)
          (geometricAlgebraPoint_fst D B S ρ f)
      _ = Spec.map (CommRingCat.ofHom (ρ.comp (f.comp g)).toRingHom) := by
        exact (Spec.map_comp (CommRingCat.ofHom g.toRingHom)
          (CommRingCat.ofHom (ρ.comp f).toRingHom)).symm
      _ = y ≫ pullback.fst (affine (A := A) R).hom b :=
        (geometricAlgebraPoint_fst D R S ρ (f.comp g)).symm
  · calc
      (x ≫ v) ≫ pullback.snd (affine (A := A) R).hom b =
          x ≫ (v ≫ pullback.snd (affine (A := A) R).hom b) := Category.assoc _ _ _
      _ = x ≫ pullback.snd (affine (A := A) B).hom b := congrArg (fun q => x ≫ q) hvsnd
      _ = 𝟙 _ := geometricAlgebraPoint_snd D B S ρ f
      _ = y ≫ pullback.snd (affine (A := A) R).hom b :=
        (geometricAlgebraPoint_snd D R S ρ (f.comp g)).symm
end GeometricPoints

/-- Geometric reduction of every smooth-target reflection matrix,
with its residue map and both inverse matrices. -/
def geometricReflectionPoint (m j : ℕ) (S : Type u) [CommRing S] [Algebra A S]
    [Algebra.Smooth A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (S →ₐ[A] AlgebraicClosure κ) →
    L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S →
    (Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶ L.geometricFiber D m) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ p
  exact geometricAlgebraPoint D _ S ρ (L.isometryAlgebraMap D m S
    (L.reflectionMatrixPoint D.uniformizer j D.uniformizer_irreducible.ne_zero p))

/-- Every geometric reflection reduction is literally evaluation of the
same lifted integral family at the represented reflection-open point. -/
theorem geometricReflectionPoint_family (m j : ℕ) (S : Type u)
    [CommRing S] [Algebra A S] [Algebra.Smooth A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ)
      (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S),
    let X := Over.mk (L.reflectionOpenProjection D.uniformizer j D.uniformizer_irreducible.ne_zero)
    letI : Smooth X.hom := L.reflectionOpenProjection_smooth _ _ _
    let f : X ⟶ Over.mk (projection L.gram) :=
      Over.homMk (L.reflectionNaiveMorphism D.uniformizer j D.uniformizer_irreducible.ne_zero)
        (L.reflectionNaiveMorphism_over _ _ _)
    geometricAlgebraPoint D _ S ρ
      ((L.reflectionOpenRepresented D.uniformizer j D.uniformizer_irreducible.ne_zero S).symm p) ≫
        L.geometricFamilyMap D m X f = L.geometricReflectionPoint D m j S ρ p := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ p
  dsimp only
  unfold geometricFamilyMap
  have h := L.reflectionFamilyAlgebraMap_scheme D m j
  dsimp only at h
  rw [← h]
  have hm := geometricAlgebraPoint_map D _ S _ ρ
    ((L.reflectionOpenRepresented D.uniformizer j D.uniformizer_irreducible.ne_zero S).symm p)
    (L.reflectionFamilyAlgebraMap D m j)
  have he := L.reflectionFamilyAlgebraMap_evaluation D m j S p
  exact hm.trans (congrArg (fun q => geometricAlgebraPoint D _ S ρ q) he)

/-- Every pair of reflected smooth-algebra points, with their residue
maps, has the same component class at a supported level. -/
theorem reflection_component_independent (m j : ℕ) (hj : j ∈ L.residualIndices D)
    (S T : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S]
    [CommRing T] [Algebra A T] [Algebra.Smooth A T] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ) (σ : T →ₐ[A] AlgebraicClosure κ)
      (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S)
      (q : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero T)
      (z w : Spec (CommRingCat.of (AlgebraicClosure κ))),
    L.geometricComponentClass D m (L.geometricReflectionPoint D m j S ρ p z) =
      L.geometricComponentClass D m (L.geometricReflectionPoint D m j T σ q w) := by
  intro ρ σ p q z w
  have h := L.reflectionFamily_component_constant D m j hj
    (geometricAlgebraPoint D _ S ρ
      ((L.reflectionOpenRepresented D.uniformizer j D.uniformizer_irreducible.ne_zero S).symm p) z)
    (geometricAlgebraPoint D _ T σ
      ((L.reflectionOpenRepresented D.uniformizer j D.uniformizer_irreducible.ne_zero T).symm q) w)
  dsimp only at h
  have hp := congrArg (fun g : Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶
      L.geometricFiber D m => g z) (L.geometricReflectionPoint_family D m j S ρ p)
  have hq := congrArg (fun g : Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶
      L.geometricFiber D m => g w) (L.geometricReflectionPoint_family D m j T σ q)
  dsimp only at hp hq
  erw [hp, hq] at h
  exact h

/-- A supported A-reflection point, constructed from the proved norm
unit-locus nonemptiness. No representative certificate is required. -/
def reflectionRepresentative (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero A :=
  Classical.choice (L.tensorReflectionPoint_nonempty (T := A) D j hj)

/-- A representative-free reflection class: an internally
constructed A-point supplies a representative; independence is proved below.
This is a class in the topological quotient, not a supplied Pi group. -/
def canonicalSourceReflectionClass (m j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.geometricComponents D m := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact L.geometricComponentClass D m
    (L.geometricReflectionPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj)
      (closedPoint (AlgebraicClosure κ)))

/-- Every smooth-target reflection reduction equals the canonical class,
without a representative/extension/component-identification certificate. -/
theorem reflection_component_eq_canonical (m j : ℕ) (hj : j ∈ L.residualIndices D)
    (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ)
      (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S)
      (z : Spec (CommRingCat.of (AlgebraicClosure κ))),
    L.geometricComponentClass D m (L.geometricReflectionPoint D m j S ρ p z) =
      L.canonicalSourceReflectionClass D m j hj := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ p z
  exact L.reflection_component_independent D m j hj S A ρ (Algebra.ofId A _)
    p (L.reflectionRepresentative D j hj) z (closedPoint (AlgebraicClosure κ))

/-- Genuine etale targets, in particular every retained finite etale algebra,
DERIVE Smooth and have the same canonical reflected component class. -/
theorem etaleReflection_component_eq_canonical (m j : ℕ)
    (hj : j ∈ L.residualIndices D) (S : Type u) [CommRing S] [Algebra A S]
    [Algebra.Etale A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ)
      (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S)
      (z : Spec (CommRingCat.of (AlgebraicClosure κ))),
    L.geometricComponentClass D m (L.geometricReflectionPoint D m j S ρ p z) =
      L.canonicalSourceReflectionClass D m j hj := by
  exact L.reflection_component_eq_canonical D m j hj S
end BasedLattice
end LocalDensityMass
