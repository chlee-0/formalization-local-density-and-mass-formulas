import LocalDensityMass.Foundations.GroupCentres.AffineEtaleCenter

/-! All-scheme group diagrams on the affine-group full-family center.
Quotient equations represent natural subgroups. No group or representation
certificate for the center is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (affine (A := A) R)] (K : Type u) [Field K] [Algebra A K]
local instance groupCenterCommRing : CommRing (CenterRing (A := A) R K) := Ideal.Quotient.commRing _
variable {T U : Type u} [CommRing T] [Algebra A T] [Algebra K T] [IsScalarTower A K T]
  [CommRing U] [Algebra A U] [Algebra K U] [IsScalarTower A K U]

/-- The same ideal's equations on every scalar algebra. -/
def CenterCondition (x : affine (A := A) T ⟶ affine (A := A) R) : Prop :=
  ∀ r ∈ ideal (A := A) R K, scalarPoint R K x r = 0

theorem pointOfCoordinates_condition (f : CenterRing (A := A) R K →ₐ[K] T) :
    CenterCondition (A := A) R K (pointOfCoordinates R K f) := by
  intro r hr
  rw [scalarPoint_pointOfCoordinates, AlgHom.comp_apply]
  change f (Ideal.Quotient.mk _ r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- Exact quotient representation with no restriction on the target algebra. -/
def centerCoordinatesEquiv : (CenterRing (A := A) R K →ₐ[K] T) ≃
    {x : affine (A := A) T ⟶ affine (A := A) R // CenterCondition (A := A) R K x} where
  toFun f := ⟨pointOfCoordinates R K f, pointOfCoordinates_condition R K f⟩
  invFun x := Ideal.Quotient.liftₐ _ (scalarPoint R K x.val) x.property
  left_inv f := by
    ext c
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    change scalarPoint R K (pointOfCoordinates R K f) r = _
    rw [scalarPoint_pointOfCoordinates]
    rfl
  right_inv x := by
    apply Subtype.ext
    apply scalarPoint_injective R K
    rw [scalarPoint_pointOfCoordinates]
    ext r
    rfl

/-- Coideal coordinates give subgroup closure on all K-algebras. -/
def centerPoints : Subgroup (affine (A := A) T ⟶ affine (A := A) R) where
  carrier := {x | CenterCondition (A := A) R K x}
  one_mem' := by
    rw [← pointOfCoordinates_one R K (T := T)]
    exact pointOfCoordinates_condition R K _
  mul_mem' := by
    intro x y hx hy
    let f := (centerCoordinatesEquiv (A := A) R K).symm ⟨x, hx⟩
    let g := (centerCoordinatesEquiv (A := A) R K).symm ⟨y, hy⟩
    have hf : pointOfCoordinates R K f = x :=
      congrArg Subtype.val ((centerCoordinatesEquiv (A := A) R K).apply_symm_apply ⟨x, hx⟩)
    have hg : pointOfCoordinates R K g = y :=
      congrArg Subtype.val ((centerCoordinatesEquiv (A := A) R K).apply_symm_apply ⟨y, hy⟩)
    rw [← hf, ← hg, ← pointOfCoordinates_mul]
    exact pointOfCoordinates_condition R K _
  inv_mem' := by
    intro x hx
    let f := (centerCoordinatesEquiv (A := A) R K).symm ⟨x, hx⟩
    have hf : pointOfCoordinates R K f = x :=
      congrArg Subtype.val ((centerCoordinatesEquiv (A := A) R K).apply_symm_apply ⟨x, hx⟩)
    rw [← hf, ← pointOfCoordinates_inv]
    exact pointOfCoordinates_condition R K _

def algebraPointsEquiv : (CenterRing (A := A) R K →ₐ[K] T) ≃ centerPoints (A := A) R K (T := T) :=
  centerCoordinatesEquiv (A := A) R K

theorem centerPoints_map (φ : T →ₐ[K] U) {x : affine (A := A) T ⟶ affine (A := A) R}
    (hx : x ∈ centerPoints (A := A) R K) :
    pointsMap R (φ.restrictScalars A) x ∈ centerPoints (A := A) R K := by
  intro r hr
  rw [← scalarPoint_natural, AlgHom.comp_apply, hx r hr, map_zero]

def centerPointsMap (φ : T →ₐ[K] U) : centerPoints (A := A) R K (T := T) →* centerPoints (A := A) R K (T := U) where
  toFun x := ⟨pointsMap R (φ.restrictScalars A) x.val, centerPoints_map R K φ x.property⟩
  map_one' := Subtype.ext ((pointsMap R (φ.restrictScalars A)).map_one)
  map_mul' x y := Subtype.ext ((pointsMap R (φ.restrictScalars A)).map_mul x.val y.val)

namespace GeometricGroup
open NaiveOrthogonal
local instance (priority := 50) globalAlgebraA (X : Over (Base (A := K))) :
    Algebra A (globalRing X) := FlatGroup.LiftableReduction.ResidueGroup.globalAlgebraA X
local instance globalTower (X : Over (Base (A := K))) : IsScalarTower A K (globalRing X) :=
  FlatGroup.LiftableReduction.ResidueGroup.globalTower X

/-- Spec of the same full-family quotient over K. -/
def centerObject : Over (Base (A := K)) := affine (A := K) (CenterRing (A := A) R K)

/-- Natural subgroup points on all schemes, using their global sections. -/
def pointPresheaf : (Over (Base (A := K)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (centerPoints (A := A) R K (T := globalRing X.unop))
  map f := GrpCat.ofHom (centerPointsMap (A := A) R K (globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap _ ≫ _) = coordinates R _
    rw [coordinates_comp]
    ext c
    simp [globalPullback] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap _ ≫ _) = coordinates R (affineMap _ ≫ affineMap _ ≫ _)
    rw [coordinates_comp, coordinates_comp, coordinates_comp]
    ext c
    simp [globalPullback] <;> rfl

/-- Gamma-Spec and literal quotient coordinates represent every scheme point. -/
def schemeRepresented :
    (pointPresheaf (A := A) R K ⋙ forget GrpCat).RepresentableBy (centerObject (A := A) R K) := by
  refine { homEquiv := fun {X} =>
    ((affineOverHomEquiv (A := K) (CenterRing (A := A) R K) X).trans
      (algebraPointsEquiv (A := A) R K)), homEquiv_comp := ?_ }
  intro X Y f g
  apply Subtype.ext
  change pointOfCoordinates R K (affineOverHomEquiv (A := K) (CenterRing R K) X (f ≫ g)) = _
  exact (congrArg (fun φ : CenterRing (A := A) R K →ₐ[K] globalRing X =>
    pointOfCoordinates R K φ)
      (affineOverHomEquiv_comp (A := K) (CenterRing (A := A) R K) f g)).trans
    (pointOfCoordinates_natural R K
      (affineOverHomEquiv (A := K) (CenterRing (A := A) R K) Y g) (globalPullback f))

/-- Every categorical group diagram is derived on the geometric center. -/
def groupObject : GrpObj (centerObject (A := A) R K) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf (A := A) R K) (schemeRepresented (A := A) R K)

/-- Exact multiplication law on unrestricted scheme points. -/
def schemePointsMulEquiv (X : Over (Base (A := K))) :
    letI := groupObject (A := A) R K
    (X ⟶ centerObject (A := A) R K) ≃* centerPoints (A := A) R K (T := globalRing X) := by
  letI := groupObject (A := A) R K
  exact { toEquiv := (schemeRepresented (A := A) R K).homEquiv
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf (A := A) R K)
            (schemeRepresented (A := A) R K)).hom.app (op X)).hom.map_mul }


/-- Literal scalar-base pullback of the supplied affine group. -/
def fiberObject : Over (Base (A := K)) :=
  (Over.pullback (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := K))).obj
    (affine (A := A) R)

/-- The affine group evaluated on global sections of every K-scheme. -/
def fiberPointPresheaf : (Over (Base (A := K)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (affine (A := A) (globalRing X.unop) ⟶ affine (A := A) R)
  map f := GrpCat.ofHom (pointsMap R ((globalPullback f.unop).restrictScalars A))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap _ ≫ _) = coordinates R _
    rw [coordinates_comp]
    ext c
    simp [globalPullback] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap _ ≫ _) = coordinates R (affineMap _ ≫ affineMap _ ≫ _)
    rw [coordinates_comp, coordinates_comp, coordinates_comp]
    ext c
    simp [globalPullback] <;> rfl

/-- Pullback adjunction and Gamma-Spec give the literal fiber representation. -/
def fiberRepresented :
    (fiberPointPresheaf (A := A) R K ⋙ forget GrpCat).RepresentableBy
      (fiberObject (A := A) R K) where
  homEquiv {X} :=
    ((((Over.mapPullbackAdj (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism
      (A := A) (K := K))).homEquiv X (affine (A := A) R)).symm).trans
      (affineOverHomEquiv R (FlatGroup.LiftableReduction.ResidueGroup.baseTest (A := A) X))).trans
        (coordinatesEquiv R).symm
  homEquiv_comp {X Y} f g := by
    have hφ : affineOverHomEquiv R _
        (((Over.mapPullbackAdj (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism
          (A := A) (K := K))).homEquiv _ _).symm (f ≫ g)) =
        ((globalPullback f).restrictScalars A).comp
          (affineOverHomEquiv R _
            (((Over.mapPullbackAdj (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism
              (A := A) (K := K))).homEquiv _ _).symm g)) := by
      have he := (Over.mapPullbackAdj (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism
        (A := A) (K := K))).homEquiv_naturality_left_symm f g
      exact (congrArg (fun z => affineOverHomEquiv R
        ((Over.map (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := K))).obj X) z) he).trans
          ((affineOverHomEquiv_comp R
            ((Over.map (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := K))).map f)
            (((Over.mapPullbackAdj (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism
              (A := A) (K := K))).homEquiv Y (affine (A := A) R)).symm g)).trans (by rfl))
    exact (congrArg (fun φ : R →ₐ[A] globalRing X => affineMap φ) hφ).trans
      (affineMap_comp _ _)

/-- All group diagrams on the pullback, with no model premise. -/
def fiberGroupObject : GrpObj (fiberObject (A := A) R K) :=
  GrpObj.ofRepresentableBy _ (fiberPointPresheaf (A := A) R K) (fiberRepresented (A := A) R K)

def fiberPointsMulEquiv (X : Over (Base (A := K))) :
    letI := fiberGroupObject (A := A) R K
    (X ⟶ fiberObject (A := A) R K) ≃*
      (affine (A := A) (globalRing X) ⟶ affine (A := A) R) := by
  letI := fiberGroupObject (A := A) R K
  exact { toEquiv := (fiberRepresented (A := A) R K).homEquiv
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (fiberPointPresheaf (A := A) R K)
            (fiberRepresented (A := A) R K)).hom.app (op X)).hom.map_mul }

/-- Quotient coordinate morphism into the affine group scheme. -/
def centerMorphism : (centerObject (A := A) R K).left ⟶ (affine (A := A) R).left :=
  (universalPoint (A := A) R K).left

theorem projection_comp : (centerObject (A := A) R K).hom ≫
    FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := K) =
      centerMorphism (A := A) R K ≫ (affine (A := A) R).hom := by
  change Spec.map (CommRingCat.ofHom (algebraMap K (CenterRing (A := A) R K))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A K)) = _
  rw [centerMorphism, universalPoint]
  change _ = Spec.map (CommRingCat.ofHom _ ) ≫ Spec.map (CommRingCat.ofHom (algebraMap A R))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact ((((quotient (A := A) R K).restrictScalars A).comp
    Algebra.TensorProduct.includeRight).commutes a).symm

/-- The comparison uses the literal categorical pullback. -/
def comparison : centerObject (A := A) R K ⟶ fiberObject (A := A) R K :=
  Over.homMk (Limits.pullback.lift (centerMorphism (A := A) R K)
    (centerObject (A := A) R K).hom (projection_comp (A := A) R K).symm)
      (by simp [fiberObject, Over.pullback])

/-- The pullback adjunction has its first projection. -/
theorem fiberAdjunction_left (X : Over (Base (A := K)))
    (f : X ⟶ fiberObject (A := A) R K) :
    (((Over.mapPullbackAdj (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism
      (A := A) (K := K))).homEquiv X (affine (A := A) R)).symm f).left =
      f.left ≫ Limits.pullback.fst (affine (A := A) R).hom
        (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := K)) := by
  simp only [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Exact comparison of unrestricted scheme points is subgroup inclusion. -/
theorem comparison_points (X : Over (Base (A := K))) (g : X ⟶ centerObject (A := A) R K) :
    fiberPointsMulEquiv (A := A) R K X (g ≫ comparison (A := A) R K) =
      (schemePointsMulEquiv (A := A) R K X g).val := by
  apply (coordinatesEquiv R).injective
  let φ := affineOverHomEquiv (A := K) (CenterRing (A := A) R K) X g
  let q : R →ₐ[A] CenterRing (A := A) R K :=
    ((quotient (A := A) R K).restrictScalars A).comp Algebra.TensorProduct.includeRight
  have hr : coordinates R (pointOfCoordinates R K φ) = (φ.restrictScalars A).comp q :=
    (coordinates_comp R (φ.restrictScalars A) (universalPoint (A := A) R K)).trans
      (congrArg (fun z => (φ.restrictScalars A).comp z) (coordinates_affineMap R q))
  refine (coordinates_affineMap R _).trans (?_ : _ = _)
  refine Eq.trans ?_ hr.symm
  apply AlgHom.ext
  intro r
  change (globalHomEquiv X.left (CommRingCat.of R)
      ((((Over.mapPullbackAdj (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism
        (A := A) (K := K))).homEquiv X (affine (A := A) R)).symm
          (g ≫ comparison (A := A) R K)).left)).hom r =
    (globalHomEquiv X.left (CommRingCat.of (CenterRing (A := A) R K)) g.left).hom (q r)
  have he := congrArg (fun f : X.left ⟶ (affine (A := A) R).left =>
    (globalHomEquiv X.left (CommRingCat.of R) f).hom r)
      (fiberAdjunction_left (A := A) R K X (g ≫ comparison (A := A) R K))
  have hc : (g ≫ comparison (A := A) R K).left ≫
      Limits.pullback.fst (affine (A := A) R).hom
        (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := K)) =
      g.left ≫ centerMorphism (A := A) R K := by
    change (g.left ≫ Limits.pullback.lift (centerMorphism (A := A) R K)
      (centerObject (A := A) R K).hom (projection_comp (A := A) R K).symm) ≫
        Limits.pullback.fst (affine (A := A) R).hom
          (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := K)) = _
    exact (Category.assoc g.left _ _).trans
      (congrArg (fun z => g.left ≫ z) (Limits.pullback.lift_fst
        (centerMorphism (A := A) R K) (centerObject (A := A) R K).hom
          (projection_comp (A := A) R K).symm))
  refine he.trans ((congrArg (fun f : X.left ⟶ (affine (A := A) R).left =>
    (globalHomEquiv X.left (CommRingCat.of R) f).hom r) hc).trans ?_)
  exact congrArg (fun f : CommRingCat.of R ⟶ globalRing X => f r)
    (globalHomEquiv_spec_comp X.left (CommRingCat.of R)
      (CommRingCat.of (CenterRing (A := A) R K)) g.left (CommRingCat.ofHom q.toRingHom))

/-- The comparison acts by group homomorphisms on every scheme. -/
def comparisonPointsHom (X : Over (Base (A := K))) :
    letI := groupObject (A := A) R K
    letI := fiberGroupObject (A := A) R K
    (X ⟶ centerObject (A := A) R K) →* (X ⟶ fiberObject (A := A) R K) := by
  letI := groupObject (A := A) R K
  letI := fiberGroupObject (A := A) R K
  exact (fiberPointsMulEquiv (A := A) R K X).symm.toMonoidHom.comp
    ((centerPoints (A := A) R K).subtype.comp (schemePointsMulEquiv (A := A) R K X).toMonoidHom)

@[simp] theorem comparisonPointsHom_eq (X : Over (Base (A := K)))
    (g : X ⟶ centerObject (A := A) R K) :
    comparisonPointsHom (A := A) R K X g = g ≫ comparison (A := A) R K := by
  letI := groupObject (A := A) R K
  letI := fiberGroupObject (A := A) R K
  apply (fiberPointsMulEquiv (A := A) R K X).injective
  change (fiberPointsMulEquiv (A := A) R K X)
    ((fiberPointsMulEquiv (A := A) R K X).symm ((schemePointsMulEquiv (A := A) R K X g).val)) = _
  rw [MulEquiv.apply_symm_apply]
  exact (comparison_points (A := A) R K X g).symm

open CartesianMonoidalCategory MonoidalCategory

/-- Literal identity and multiplication comparison diagrams commute. -/
theorem comparison_isMonHom :
    letI := groupObject (A := A) R K
    letI := fiberGroupObject (A := A) R K
    IsMonHom (comparison (A := A) R K) := by
  letI := groupObject (A := A) R K
  letI := fiberGroupObject (A := A) R K
  constructor
  · have h := (comparisonPointsHom (A := A) R K (𝟙_ (Over (Base (A := K))))).map_one
    simpa only [comparisonPointsHom_eq, Hom.one_def, toUnit_unit, Category.id_comp] using h
  · have h := (comparisonPointsHom (A := A) R K
      (centerObject (A := A) R K ⊗ centerObject (A := A) R K)).map_mul (fst _ _) (snd _ _)
    simpa only [comparisonPointsHom_eq, Hom.mul_def, lift_fst_snd, Category.id_comp,
      lift_fst_comp_snd_comp] using h

/-- The inclusion is Mono over Spec K. -/
theorem comparison_mono : Mono (comparison (A := A) R K) := by
  letI := groupObject (A := A) R K
  constructor
  intro X f g h
  apply (schemePointsMulEquiv (A := A) R K X).injective
  apply Subtype.ext
  rw [← comparison_points (A := A) R K X f, ← comparison_points (A := A) R K X g, h]

theorem comparison_inv :
    letI := groupObject (A := A) R K
    letI := fiberGroupObject (A := A) R K
    GrpObj.inv ≫ comparison (A := A) R K = comparison (A := A) R K ≫ GrpObj.inv := by
  letI := groupObject (A := A) R K
  letI := fiberGroupObject (A := A) R K
  letI := comparison_isMonHom (A := A) R K
  exact GrpObj.inv_hom (comparison (A := A) R K)

end GeometricGroup
end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
  (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
  (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
  (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
attribute [local instance] Over.cartesianMonoidalCategory
local instance nextGroupBaseCommRing : CommRing (Ring H F k K π) := Ideal.Quotient.commRing _

/-- The first step supplies a group on its same next geometric center. -/
def nextCenterGroupObject :
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
    GrpObj (AffineEtaleReduction.GeometricGroup.centerObject (A := A) (Ring H F k K π) K) := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
    groupObject H F k K hk π hker hπ
  exact AffineEtaleReduction.GeometricGroup.groupObject (A := A) (Ring H F k K π) K

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}

/-- Residue data derive the next geometric-center group, with no stage certificate. -/
def geometricNextCenterGroup (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    letI := Over.cartesianMonoidalCategory (Spec (.of A))
    letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
      Ideal.Quotient.commRing _
    letI : GrpObj (AffineEtaleReduction.affine (A := A)
      (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
        L.geometricFullCenterDilatationGroup D
    letI := Over.cartesianMonoidalCategory (Spec (.of (AlgebraicClosure κ)))
    GrpObj (AffineEtaleReduction.GeometricGroup.centerObject (A := A)
      (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) (AlgebraicClosure κ)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  letI := Over.cartesianMonoidalCategory (Spec (.of A))
  letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
    Ideal.Quotient.commRing _
  letI : GrpObj (AffineEtaleReduction.affine (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
      L.geometricFullCenterDilatationGroup D
  letI := Over.cartesianMonoidalCategory (Spec (.of (AlgebraicClosure κ)))
  exact AffineEtaleReduction.GeometricGroup.groupObject (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) (AlgebraicClosure κ)
end LocalDensityMass.BasedLattice
