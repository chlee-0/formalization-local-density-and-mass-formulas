import LocalDensityMass.Foundations.GroupSchemes.ConnectedFamilies
import LocalDensityMass.Geometry.Smoothening.SmoothIntegralPointGroup
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroup

/-! The receiving-point specialization of `rem:connected-family`.
Reduction, smooth-test lifting and component maps use the models.
The test scheme X is arbitrary and its identity point is an A-section. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] smoothIntegralGeometricGroup smoothIntegralComponentGroup
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Reduction of an O-point of general X, with no smoothness premise. -/
def geometricReceivingSection (X : Over (Base (A := A)))
    (O : Type u) [CommRing O] [Algebra A O] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (O →ₐ[A] AlgebraicClosure κ) → (affine (A := A) O ⟶ X) →
      (Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶
        pullback X.hom (geometricResidueMap (A := A) D)) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ x
  refine pullback.lift (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ x.left) (𝟙 _) ?_
  rw [Category.assoc]
  erw [x.w, Category.id_comp]
  change Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A O)) =
    Spec.map (CommRingCat.ofHom ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction))
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact ρ.commutes a

/-- The entire receiving point is retained by the first projection. -/
theorem geometricReceivingSection_fst (X : Over (Base (A := A)))
    (O : Type u) [CommRing O] [Algebra A O] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ) (x : affine (A := A) O ⟶ X),
      geometricReceivingSection D X O ρ x ≫
        pullback.fst X.hom (geometricResidueMap (A := A) D) =
          Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ x.left := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ x
  exact pullback.lift_fst _ _ _

/-- The receiving reduction keeps the geometric field projection. -/
theorem geometricReceivingSection_snd (X : Over (Base (A := A)))
    (O : Type u) [CommRing O] [Algebra A O] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ) (x : affine (A := A) O ⟶ X),
      geometricReceivingSection D X O ρ x ≫
        pullback.snd X.hom (geometricResidueMap (A := A) D) = 𝟙 _ := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ x
  exact pullback.lift_snd _ _ _

/-- Reductions from any two receiving algebras have the same geometric class. -/
theorem smoothFamily_receivingSections_component (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    [PreconnectedSpace (pullback X.hom (geometricResidueMap (A := A) D) : Scheme)]
    (f : X ⟶ Over.mk (projection L.gram))
    {O O' : Type u} [CommRing O] [Algebra A O] [CommRing O'] [Algebra A O'] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ) (ρ' : O' →ₐ[A] AlgebraicClosure κ)
      (x : affine (A := A) O ⟶ X) (y : affine (A := A) O' ⟶ X)
      (z : Spec (CommRingCat.of (AlgebraicClosure κ))),
      L.geometricComponentClass D m (L.geometricFamilyMap D m X f
        (geometricReceivingSection D X O ρ x z)) =
      L.geometricComponentClass D m (L.geometricFamilyMap D m X f
        (geometricReceivingSection D X O' ρ' y z)) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ ρ' x y z
  exact L.smoothFamily_component_constant D m X f _ _

/-- Receiving reduction commutes with the same lifted family on both legs. -/
theorem geometricReceivingSection_family (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    (f : X ⟶ Over.mk (projection L.gram))
    (O : Type u) [CommRing O] [Algebra A O] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ) (x : affine (A := A) O ⟶ X),
      geometricReceivingSection D X O ρ x ≫ L.geometricFamilyMap D m X f =
        geometricReceivingSection D
          (affine (A := A) (L.geometricDilatationStage D m).carrier) O ρ
          (x ≫ L.smoothFamilyLift D m X f) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ x
  let b := geometricResidueMap (A := A) D
  let G := affine (A := A) (L.geometricDilatationStage D m).carrier
  let g : X ⟶ G := L.smoothFamilyLift D m X f
  let v : pullback X.hom b ⟶ pullback G.hom b := ((Over.pullback b).map g).left
  let s := geometricReceivingSection D X O ρ x
  have hvfst : v ≫ pullback.fst G.hom b = pullback.fst X.hom b ≫ g.left := by
    simp only [v, Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  have hvsnd : v ≫ pullback.snd G.hom b = pullback.snd X.hom b := by
    simp only [v, Over.pullback_map_left]
    exact pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · have he : (s ≫ v) ≫ pullback.fst G.hom b =
        Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ (x ≫ g).left := calc
      (s ≫ v) ≫ pullback.fst G.hom b = s ≫ (v ≫ pullback.fst G.hom b) :=
        Category.assoc s v _
      _ = s ≫ (pullback.fst X.hom b ≫ g.left) := congrArg (fun q => s ≫ q) hvfst
      _ = (s ≫ pullback.fst X.hom b) ≫ g.left := (Category.assoc s _ g.left).symm
      _ = (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ x.left) ≫ g.left :=
        congrArg (fun q => q ≫ g.left) (geometricReceivingSection_fst D X O ρ x)
      _ = Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ (x ≫ g).left :=
        Category.assoc _ x.left g.left
    exact he.trans (geometricReceivingSection_fst D G O ρ (x ≫ g)).symm
  · have he : (s ≫ v) ≫ pullback.snd G.hom b = 𝟙 _ :=
      (Category.assoc s v _).trans
        ((congrArg (fun q => s ≫ q) hvsnd).trans
          (geometricReceivingSection_snd D X O ρ x))
    exact he.trans (geometricReceivingSection_snd D G O ρ (x ≫ g)).symm

/-- A literal A-section identity anchor controls every receiving reduction. -/
theorem smoothFamily_receiving_identity_component (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    [PreconnectedSpace (pullback X.hom (geometricResidueMap (A := A) D) : Scheme)]
    (f : X ⟶ Over.mk (projection L.gram))
    (O : Type u) [CommRing O] [Algebra A O] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ) (x : affine (A := A) O ⟶ X)
      (x₀ : Over.mk (𝟙 (Base (A := A))) ⟶ X)
      (h₀ : letI := NaiveOrthogonal.groupObject L.gram; x₀ ≫ f = MonObj.one)
      (z : Spec (CommRingCat.of (AlgebraicClosure κ))),
      L.geometricComponentClass D m (L.geometricFamilyMap D m X f
        (geometricReceivingSection D X O ρ x z)) =
      L.geometricComponentClass D m (geometricSection D
        (affine (A := A) (L.geometricDilatationStage D m).carrier) MonObj.one z) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := NaiveOrthogonal.groupObject L.gram
  intro ρ x x₀ h₀ z
  calc
    L.geometricComponentClass D m (L.geometricFamilyMap D m X f
        (geometricReceivingSection D X O ρ x z)) =
      L.geometricComponentClass D m (L.geometricFamilyMap D m X f
        (geometricSection D X x₀ z)) :=
      L.smoothFamily_component_constant D m X f _ _
    _ = L.geometricComponentClass D m (geometricSection D
        (affine (A := A) (L.geometricDilatationStage D m).carrier) MonObj.one z) :=
      L.smoothFamily_identity_component D m X f x₀ x₀ h₀ z

/-- The value of a smooth receiving point has the unique lift. -/
theorem smoothFamilyLift_receiving_point (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    (f : X ⟶ Over.mk (projection L.gram))
    (O : Type u) [CommRing O] [Algebra A O] [Algebra.Smooth A O]
    (x : affine (A := A) O ⟶ X) :
    x ≫ L.smoothFamilyLift D m X f =
      L.smoothIsometryPointHom D O m
        (NaiveOrthogonal.affinePointsMulEquiv L.gram O (x ≫ f)) := by
  letI : Smooth (affine (A := A) O).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI := NaiveOrthogonal.groupObject L.gram
  let e := (L.geometricDilatationSource_smoothPointsMulEquiv D m
      (affine (A := A) O)).trans (NaiveOrthogonal.affinePointsMulEquiv L.gram O)
  apply e.injective
  calc
    e (x ≫ L.smoothFamilyLift D m X f) =
        NaiveOrthogonal.affinePointsMulEquiv L.gram O (x ≫ f) := by
      change NaiveOrthogonal.affinePointsMulEquiv L.gram O
        ((x ≫ L.smoothFamilyLift D m X f) ≫
          L.geometricDilatationSourceComparisonOver D m) = _
      exact congrArg (NaiveOrthogonal.affinePointsMulEquiv L.gram O)
        ((Category.assoc x (L.smoothFamilyLift D m X f)
          (L.geometricDilatationSourceComparisonOver D m)).trans
          (congrArg (fun q => x ≫ q) (L.smoothFamilyLift_comparison D m X f)))
    _ = e (L.smoothIsometryPointHom D O m
        (NaiveOrthogonal.affinePointsMulEquiv L.gram O (x ≫ f))) :=
      (e.apply_symm_apply (NaiveOrthogonal.affinePointsMulEquiv L.gram O (x ≫ f))).symm

/-- The geometric point hom retains both projections of the receiving family. -/
theorem smoothIsometryGeometricHom_receiving (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    (f : X ⟶ Over.mk (projection L.gram))
    (O : Type u) [CommRing O] [Algebra A O] [Algebra.Smooth A O] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ) (x : affine (A := A) O ⟶ X),
      (L.smoothIsometryGeometricHom D O m ρ
        (NaiveOrthogonal.affinePointsMulEquiv L.gram O (x ≫ f))).left =
      geometricReceivingSection D X O ρ x ≫ L.geometricFamilyMap D m X f := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ x
  let p := NaiveOrthogonal.affinePointsMulEquiv L.gram O (x ≫ f)
  let g := L.isometryAlgebraMap D m O p
  rw [L.smoothIsometryGeometricHom_eq D O m ρ p,
    L.geometricReceivingSection_family D m X f O ρ x,
    L.smoothFamilyLift_receiving_point D m X f O x,
    L.smoothIsometryPointHom_coordinates D O m p]
  change geometricAlgebraPoint D (L.geometricDilatationStage D m).carrier O ρ g =
    geometricReceivingSection D
      (affine (A := A) (L.geometricDilatationStage D m).carrier) O ρ (affineMap g)
  apply pullback.hom_ext
  · rw [geometricAlgebraPoint_fst, geometricReceivingSection_fst]
    exact Spec.map_comp (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom ρ.toRingHom)
  · rw [geometricAlgebraPoint_snd, geometricReceivingSection_snd]

/-- A morphism from a smooth scheme with connected geometric special fiber has
constant geometric component class. -/
theorem smoothIsometryComponentHom_connectedFamily (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    [PreconnectedSpace (pullback X.hom (geometricResidueMap (A := A) D) : Scheme)]
    (f : X ⟶ Over.mk (projection L.gram))
    {O O' : Type u} [CommRing O] [Algebra A O] [Algebra.Smooth A O]
    [CommRing O'] [Algebra A O'] [Algebra.Smooth A O'] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ) (ρ' : O' →ₐ[A] AlgebraicClosure κ)
      (x : affine (A := A) O ⟶ X) (y : affine (A := A) O' ⟶ X),
      L.smoothIsometryComponentHom D O m ρ
        (NaiveOrthogonal.affinePointsMulEquiv L.gram O (x ≫ f)) =
      L.smoothIsometryComponentHom D O' m ρ'
        (NaiveOrthogonal.affinePointsMulEquiv L.gram O' (y ≫ f)) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ ρ' x y
  change L.componentProjection D m (L.smoothIsometryGeometricHom D O m ρ
      (NaiveOrthogonal.affinePointsMulEquiv L.gram O (x ≫ f))) =
    L.componentProjection D m (L.smoothIsometryGeometricHom D O' m ρ'
      (NaiveOrthogonal.affinePointsMulEquiv L.gram O' (y ≫ f)))
  apply (L.componentProjection_eq_iff D m _ _).mpr
  rw [L.smoothIsometryGeometricHom_receiving D m X f O ρ x,
    L.smoothIsometryGeometricHom_receiving D m X f O' ρ' y]
  exact (congrArg (L.geometricComponentClass D m)
    (Scheme.Hom.comp_apply (geometricReceivingSection D X O ρ x)
      (L.geometricFamilyMap D m X f) (closedPoint (AlgebraicClosure κ)))).trans
    ((L.smoothFamily_receivingSections_component D m X f ρ ρ' x y
      (closedPoint (AlgebraicClosure κ))).trans
      (congrArg (L.geometricComponentClass D m)
        (Scheme.Hom.comp_apply (geometricReceivingSection D X O' ρ' y)
          (L.geometricFamilyMap D m X f) (closedPoint (AlgebraicClosure κ)))).symm)

/-- If a section of the family maps to the identity, the component class of the family is one. -/
theorem smoothIsometryComponentHom_connectedFamily_one (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    [PreconnectedSpace (pullback X.hom (geometricResidueMap (A := A) D) : Scheme)]
    (f : X ⟶ Over.mk (projection L.gram))
    (O : Type u) [CommRing O] [Algebra A O] [Algebra.Smooth A O] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ) (x : affine (A := A) O ⟶ X)
      (x₀ : Over.mk (𝟙 (Base (A := A))) ⟶ X)
      (h₀ : letI := NaiveOrthogonal.groupObject L.gram; x₀ ≫ f = MonObj.one),
      L.smoothIsometryComponentHom D O m ρ
        (NaiveOrthogonal.affinePointsMulEquiv L.gram O (x ≫ f)) = 1 := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := NaiveOrthogonal.groupObject L.gram
  intro ρ x x₀ h₀
  let a : affine (A := A) A ⟶ Over.mk (𝟙 (Base (A := A))) :=
    Over.homMk (affine (A := A) A).hom (by simp)
  have ha : (a ≫ x₀) ≫ f = (1 : affine (A := A) A ⟶ Over.mk (projection L.gram)) := by
    rw [Category.assoc, h₀]
    change a ≫ MonObj.one =
      CartesianMonoidalCategory.toUnit (affine (A := A) A) ≫ MonObj.one
    exact congrArg (fun q => q ≫ (MonObj.one : Over.mk (𝟙 (Base (A := A))) ⟶
      Over.mk (projection L.gram))) (CartesianMonoidalCategory.toUnit_unique a _)
  have hp : NaiveOrthogonal.affinePointsMulEquiv L.gram A ((a ≫ x₀) ≫ f) = 1 :=
    (congrArg (NaiveOrthogonal.affinePointsMulEquiv L.gram A) ha).trans
      (NaiveOrthogonal.affinePointsMulEquiv L.gram A).map_one
  have hc := L.smoothIsometryComponentHom_connectedFamily D m X f
    ρ (Algebra.ofId A (AlgebraicClosure κ)) x (a ≫ x₀)
  exact hc.trans
    ((congrArg (L.smoothIsometryComponentHom D A m
      (Algebra.ofId A (AlgebraicClosure κ))) hp).trans
      (L.smoothIsometryComponentHom D A m
        (Algebra.ofId A (AlgebraicClosure κ))).map_one)

end LocalDensityMass.BasedLattice
