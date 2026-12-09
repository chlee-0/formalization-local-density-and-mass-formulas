import LocalDensityMass.Geometry.Components.RationalDescent.TensorScalarComponentGroups

/-! Semilinear scalar maps on all scheme tests use the shifted field
structure and retained pullback groups. No point operation certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ScalarFiber
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {B T : Scheme.{u}}

/-- Same entire test scheme, with its field structure changed by the scalar map. -/
def shiftedTest (f : T ≅ T) (X : Over T) : Over T := Over.mk (X.hom ≫ f.hom)

/-- The base-structure is literally unchanged by a compatible field twist. -/
def shiftedBaseIso (d : T ⟶ B) (f : T ≅ T) (h : f.hom ≫ d = d) (X : Over T) :
    Over.mk ((shiftedTest f X).hom ≫ d) ≅ Over.mk (X.hom ≫ d) :=
  testMapIso _ _ (by change (X.hom ≫ f.hom) ≫ d = _; rw [Category.assoc, h])

/-- Arbitrary-test point MulEquiv of the same retained pullback group. -/
def shiftedPoints (d : T ⟶ B) (G : Over B) [GrpObj G]
    (f : T ≅ T) (h : f.hom ≫ d = d) (X : Over T) :
    (X ⟶ (Over.pullback d).obj G) ≃* (shiftedTest f X ⟶ (Over.pullback d).obj G) :=
  (testPointsMulEquiv d G X).trans
    ((preIsoPoints G (shiftedBaseIso d f h X)).trans (testPointsMulEquiv d G (shiftedTest f X)).symm)

/-- Both full pullback projections identify the entire shifted point map. -/
theorem shiftedPoints_left (d : T ⟶ B) (G : Over B) [GrpObj G]
    (f : T ≅ T) (h : f.hom ≫ d = d) (X : Over T) (p : X ⟶ (Over.pullback d).obj G) :
    (shiftedPoints d G f h X p).left = p.left ≫ map d G f h := by
  apply pullback.hom_ext
  · simp [shiftedPoints, testPointsMulEquiv, testPointsEquiv, preIsoPoints,
      testPointToBase, testPointFromBase, shiftedBaseIso, testMapIso, Category.assoc, map_fst]
    change (𝟙 X.left ≫ (p.left ≫ pullback.fst G.hom d)) =
      (p.left ≫ map d G f h) ≫ pullback.fst G.hom d
    exact (Category.id_comp _).trans
      (((Category.assoc p.left (map d G f h) (pullback.fst G.hom d)).trans
        (congrArg (fun q => p.left ≫ q) (map_fst d G f h))).symm)
  · change pullback.lift _ (shiftedTest f X).hom _ ≫ pullback.snd G.hom d =
      (p.left ≫ map d G f h) ≫ pullback.snd G.hom d
    rw [pullback.lift_snd]
    rw [Category.assoc, map_snd, ← Category.assoc]
    have hp : p.left ≫ pullback.snd G.hom d = X.hom := p.w
    rw [hp]
    rfl

/-- The whole first projection keeps the base-point. -/
theorem shiftedPoints_fst (d : T ⟶ B) (G : Over B) [GrpObj G]
    (f : T ≅ T) (h : f.hom ≫ d = d) (X : Over T) (p : X ⟶ (Over.pullback d).obj G) :
    (shiftedPoints d G f h X p).left ≫ pullback.fst G.hom d = p.left ≫ pullback.fst G.hom d := by
  exact (congrArg
    (fun q : X.left ⟶ pullback G.hom d => q ≫ pullback.fst G.hom d)
    (shiftedPoints_left d G f h X p)).trans
      ((Category.assoc p.left (map d G f h) (pullback.fst G.hom d)).trans
        (congrArg (fun q => p.left ≫ q) (map_fst d G f h)))

/-- The whole second projection is precisely the shifted base-field structure. -/
theorem shiftedPoints_snd (d : T ⟶ B) (G : Over B) [GrpObj G]
    (f : T ≅ T) (h : f.hom ≫ d = d) (X : Over T) (p : X ⟶ (Over.pullback d).obj G) :
    (shiftedPoints d G f h X p).left ≫ pullback.snd G.hom d = X.hom ≫ f.hom :=
  (shiftedPoints d G f h X p).w

/-- Map between tests keeps its entire underlying scheme map after shifting. -/
def shiftedTestMap (f : T ≅ T) {X Y : Over T} (q : X ⟶ Y) : shiftedTest f X ⟶ shiftedTest f Y :=
  Over.homMk q.left (by
    change q.left ≫ (Y.hom ≫ f.hom) = X.hom ≫ f.hom
    rw [← Category.assoc]
    exact congrArg (fun g => g ≫ f.hom) (show q.left ≫ Y.hom = X.hom from q.w))

/-- Every scheme test morphism commutes with the scalar point MulEquiv. -/
theorem shiftedPoints_natural (d : T ⟶ B) (G : Over B) [GrpObj G]
    (f : T ≅ T) (h : f.hom ≫ d = d) {X Y : Over T} (q : X ⟶ Y)
    (p : Y ⟶ (Over.pullback d).obj G) :
    shiftedPoints d G f h X (q ≫ p) = shiftedTestMap f q ≫ shiftedPoints d G f h Y p := by
  apply Over.OverMorphism.ext
  rw [shiftedPoints_left]
  change (q.left ≫ p.left) ≫ map d G f h = q.left ≫ (shiftedPoints d G f h Y p).left
  rw [shiftedPoints_left, Category.assoc]

/-- Canonical true test isomorphism removes the terminal field twist. -/
def terminalShiftIso (f : T ≅ T) : 𝟙_ (Over T) ≅ shiftedTest f (𝟙_ (Over T)) where
  hom := Over.homMk f.inv (by change f.inv ≫ (𝟙 T ≫ f.hom) = 𝟙 T; simp)
  inv := Over.homMk f.hom (by change f.hom ≫ 𝟙 T = 𝟙 T ≫ f.hom; simp)
  hom_inv_id := by apply Over.OverMorphism.ext; exact f.inv_hom_id
  inv_hom_id := by apply Over.OverMorphism.ext; exact f.hom_inv_id
end LocalDensityMass.ScalarFiber

namespace LocalDensityMass.TensorScalarComponent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (R : Type u) [CommRing R] [Algebra k R] [GrpObj (AffineEtaleReduction.affine (A := k) R)]
local instance testScalarRight : Algebra E (R ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance testScalarGroup : GrpObj (AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := k) R E

/-- Scalar tensor maps preserve groups on all tests with their proper field twist. -/
def testPoints (τ : E ≃ₐ[k] E) (X : Over (Spec (.of E))) :
    (X ⟶ AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) ≃*
      (ScalarFiber.shiftedTest (fieldIso τ) X ⟶ AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) := by
  letI := GroupFiberNeighborhood.fiberGroup (A := k) R E
  let e := GroupFiberNeighborhood.tensorOverIso (A := k) R E
  let hh : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.hom := hh
  let hi : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom e
  letI : IsMonHom e.symm.hom := hi
  exact (@ScalarFiber.postIsoPoints _ _ _ _ _ e.symm hi X).trans
    ((ScalarFiber.shiftedPoints (GroupFiberNeighborhood.scalarBaseMap (A := k) E)
      (AffineEtaleReduction.affine (A := k) R) (fieldIso τ) (fieldIso_base τ) X).trans
        (@ScalarFiber.postIsoPoints _ _ _ _ _ e hh (ScalarFiber.shiftedTest (fieldIso τ) X)))

/-- Entire tensor scheme scalar map is retained on every test, including nonaffine tests. -/
theorem testPoints_left (τ : E ≃ₐ[k] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :
    (testPoints R τ X p).left = p.left ≫ (schemeIso R τ).hom := by
  change (ScalarFiber.shiftedPoints (GroupFiberNeighborhood.scalarBaseMap (A := k) E)
    (AffineEtaleReduction.affine (A := k) R) (fieldIso τ) (fieldIso_base τ) X
      (p ≫ (GroupFiberNeighborhood.tensorOverIso (A := k) R E).inv)).left ≫
        (pullbackSpecIso k R E).hom = _
  rw [ScalarFiber.shiftedPoints_left]
  change ((p.left ≫ (pullbackSpecIso k R E).inv) ≫ _) ≫ _ = _
  have h := point_square (pullbackSpecIso k R E) (schemeIso R τ).hom
    (ScalarFiber.map (GroupFiberNeighborhood.scalarBaseMap (A := k) E)
      (AffineEtaleReduction.affine (A := k) R) (fieldIso τ) (fieldIso_base τ))
    (schemeIso_pullback R τ) (𝟙 X.left) p.left
  simp only [Category.id_comp] at h
  exact h

/-- All tensor coefficients are retained as ring maps on the same global sections. -/
theorem testPoints_coordinates (τ : E ≃ₐ[k] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :
    (NaiveOrthogonal.affineOverHomEquiv (R ⊗[k] E) (ScalarFiber.shiftedTest (fieldIso τ) X)
      (testPoints R τ X p)).toRingHom =
    (NaiveOrthogonal.affineOverHomEquiv (R ⊗[k] E) X p).toRingHom.comp (ringEquiv R τ).toRingHom := by
  apply RingHom.ext
  intro z
  have h := congrArg (fun g => NaiveOrthogonal.globalHomEquiv X.left (.of (R ⊗[k] E)) g)
    (testPoints_left R τ X p)
  change NaiveOrthogonal.globalHomEquiv X.left (.of (R ⊗[k] E)) (testPoints R τ X p).left =
    NaiveOrthogonal.globalHomEquiv X.left (.of (R ⊗[k] E))
      (p.left ≫ Spec.map (CommRingCat.ofHom (ringEquiv R τ).toRingHom)) at h
  rw [NaiveOrthogonal.globalHomEquiv_spec_comp] at h
  exact congrArg (fun g : CommRingCat.of (R ⊗[k] E) ⟶ NaiveOrthogonal.globalRing X => g z) h

/-- Arbitrary test morphisms retain full scalar naturality of point groups. -/
theorem testPoints_natural (τ : E ≃ₐ[k] E) {X Y : Over (Spec (.of E))} (q : X ⟶ Y)
    (p : Y ⟶ AffineEtaleReduction.affine (A := E) (R ⊗[k] E)) :
    testPoints R τ X (q ≫ p) = ScalarFiber.shiftedTestMap (fieldIso τ) q ≫ testPoints R τ Y p := by
  apply Over.OverMorphism.ext
  rw [testPoints_left]
  change (q.left ≫ p.left) ≫ (schemeIso R τ).hom = q.left ≫ (testPoints R τ Y p).left
  rw [testPoints_left, Category.assoc]
end LocalDensityMass.TensorScalarComponent
