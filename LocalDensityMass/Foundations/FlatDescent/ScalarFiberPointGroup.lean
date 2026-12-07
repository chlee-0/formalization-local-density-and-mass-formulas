import LocalDensityMass.Geometry.Components.RationalDescent.ScalarFiberComponents

/-! Group-valued field-test points of a geometric pullback.
The point/projection equivalence preserves products of the retained
base-changed group; scalar precomposition supplies point automorphisms. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.ScalarFiber
universe u
variable {B T : Scheme.{u}} (d : T ⟶ B) (G : Over B) [GrpObj G]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Whole first projection of a geometric group point. -/
def pointToBase (p : 𝟙_ (Over T) ⟶ (Over.pullback d).obj G) : Over.mk d ⟶ G :=
  Over.homMk (p.left ≫ pullback.fst G.hom d) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    erw [p.w]
    simp)

/-- Inverse point lift, retaining the base-field projection. -/
def pointFromBase (p : Over.mk d ⟶ G) : 𝟙_ (Over T) ⟶ (Over.pullback d).obj G :=
  Over.homMk (pullback.lift p.left (𝟙 T) (by simp)) (by simp)

/-- Both whole projection inverse laws, with no point equivalence certificate. -/
def pointsEquiv : (𝟙_ (Over T) ⟶ (Over.pullback d).obj G) ≃ (Over.mk d ⟶ G) where
  toFun := pointToBase d G
  invFun := pointFromBase d G
  left_inv p := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp [pointFromBase, pointToBase]
    · change pullback.lift _ (𝟙 T) _ ≫ pullback.snd G.hom d = p.left ≫ pullback.snd G.hom d
      rw [pullback.lift_snd]
      exact p.w.symm
  right_inv p := by
    apply Over.OverMorphism.ext
    simp [pointFromBase, pointToBase]

/-- Pullback monoidal multiplication retains entire first-projection products. -/
theorem pointToBase_mul (p q : 𝟙_ (Over T) ⟶ (Over.pullback d).obj G) :
    pointToBase d G (p * q) = pointToBase d G p * pointToBase d G q := by
  apply Over.OverMorphism.ext
  change (p * q).left ≫ pullback.fst G.hom d = _
  rw [Hom.mul_def, Functor.obj.μ_def]
  simp only [Over.comp_left, Category.assoc, Over.pullback_map_left]
  erw [pullback.lift_fst]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Over.lift_left, Category.assoc, pointToBase, Over.homMk_left, pullback.lift_fst]
    erw [Over.μ_pullback_left_fst_fst (f := d) G G]
    simp
  · simp only [Over.lift_left, Category.assoc, pointToBase, Over.homMk_left, pullback.lift_snd]
    erw [Over.μ_pullback_left_fst_snd (f := d) G G]
    simp

/-- The point equivalence is multiplicative for the same retained group. -/
def pointsMulEquiv : (𝟙_ (Over T) ⟶ (Over.pullback d).obj G) ≃* (Over.mk d ⟶ G) where
  toEquiv := pointsEquiv d G
  map_mul' := pointToBase_mul d G

/-- A scalar isomorphism fixes the base-field test. -/
def testIso (e : T ≅ T) (he : e.hom ≫ d = d) : Over.mk d ≅ Over.mk d where
  hom := Over.homMk e.hom he
  inv := Over.homMk e.inv (by
    change e.inv ≫ d = d
    calc
      e.inv ≫ d = e.inv ≫ (e.hom ≫ d) := congrArg (fun f => e.inv ≫ f) he.symm
      _ = d := by rw [← Category.assoc, e.inv_hom_id, Category.id_comp])
  hom_inv_id := by apply Over.OverMorphism.ext; exact e.hom_inv_id
  inv_hom_id := by apply Over.OverMorphism.ext; exact e.inv_hom_id

/-- Scalar precomposition preserves the full field-test point group. -/
def basePointsScalarEquiv (e : T ≅ T) (he : e.hom ≫ d = d) :
    (Over.mk d ⟶ G) ≃* (Over.mk d ⟶ G) where
  toFun p := (testIso d e he).inv ≫ p
  invFun p := (testIso d e he).hom ≫ p
  left_inv p := by simp [← Category.assoc]
  right_inv p := by simp [← Category.assoc]
  map_mul' p q := MonObj.comp_mul _ p q

/-- True scalar automorphism of geometric field points, constructed from
base-point precomposition and the pullback group equivalence. -/
def pointsScalarEquiv (e : T ≅ T) (he : e.hom ≫ d = d) :
    (𝟙_ (Over T) ⟶ (Over.pullback d).obj G) ≃* (𝟙_ (Over T) ⟶ (Over.pullback d).obj G) :=
  (pointsMulEquiv d G).trans ((basePointsScalarEquiv d G e he).trans (pointsMulEquiv d G).symm)

/-- The point automorphism retains the literal semilinear scheme map. -/
theorem pointsScalarEquiv_left (e : T ≅ T) (he : e.hom ≫ d = d)
    (p : 𝟙_ (Over T) ⟶ (Over.pullback d).obj G) :
    (pointsScalarEquiv d G e he p).left = e.inv ≫ p.left ≫ map d G e he := by
  apply pullback.hom_ext
  · simp [pointsScalarEquiv, pointsMulEquiv, pointsEquiv, basePointsScalarEquiv,
      pointToBase, pointFromBase, testIso, Category.assoc, map_fst]
  · change pullback.lift _ (𝟙 T) _ ≫ pullback.snd G.hom d =
      (e.inv ≫ p.left ≫ map d G e he) ≫ pullback.snd G.hom d
    rw [pullback.lift_snd]
    simp only [Category.assoc, map_snd]
    have hp : p.left ≫ pullback.snd G.hom d = 𝟙 T := p.w
    rw [← Category.assoc p.left, hp]
    simp

end LocalDensityMass.ScalarFiber
