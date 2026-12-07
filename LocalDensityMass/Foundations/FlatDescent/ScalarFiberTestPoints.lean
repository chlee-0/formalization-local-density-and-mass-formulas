import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGeometricPointDetection

/-! Pullback point groups on arbitrary base tests, with both entire
projections. This extends the retained terminal-test formulation without changing it. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.ScalarFiber
universe u
variable {B T : Scheme.{u}} (d : T ⟶ B) (G : Over B) [GrpObj G]
attribute [local instance] Over.cartesianMonoidalCategory
variable (X : Over T)

def testPointToBase (p : X ⟶ (Over.pullback d).obj G) : Over.mk (X.hom ≫ d) ⟶ G :=
  Over.homMk (p.left ≫ pullback.fst G.hom d) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    erw [p.w]
    simp)

def testPointFromBase (p : Over.mk (X.hom ≫ d) ⟶ G) : X ⟶ (Over.pullback d).obj G :=
  Over.homMk (pullback.lift p.left X.hom p.w) (by simp)

/-- Arbitrary-test equivalence, retaining both full projections. -/
def testPointsEquiv : (X ⟶ (Over.pullback d).obj G) ≃ (Over.mk (X.hom ≫ d) ⟶ G) where
  toFun := testPointToBase d G X
  invFun := testPointFromBase d G X
  left_inv p := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp [testPointFromBase, testPointToBase]
    · change pullback.lift _ X.hom _ ≫ pullback.snd G.hom d = p.left ≫ pullback.snd G.hom d
      rw [pullback.lift_snd]
      exact p.w.symm
  right_inv p := by
    apply Over.OverMorphism.ext
    simp [testPointFromBase, testPointToBase]

/-- Entire first projection preserves products for every test scheme. -/
theorem testPointToBase_mul (p q : X ⟶ (Over.pullback d).obj G) :
    testPointToBase d G X (p * q) = testPointToBase d G X p * testPointToBase d G X q := by
  apply Over.OverMorphism.ext
  change (p * q).left ≫ pullback.fst G.hom d = _
  rw [Hom.mul_def, Functor.obj.μ_def]
  simp only [Over.comp_left, Category.assoc, Over.pullback_map_left]
  erw [pullback.lift_fst]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Over.lift_left, Category.assoc, testPointToBase, Over.homMk_left, pullback.lift_fst]
    erw [Over.μ_pullback_left_fst_fst (f := d) G G]
    simp
  · simp only [Over.lift_left, Category.assoc, testPointToBase, Over.homMk_left, pullback.lift_snd]
    erw [Over.μ_pullback_left_fst_snd (f := d) G G]
    simp

/-- Genuine MulEquiv on ALL test schemes, not a product-law certificate. -/
def testPointsMulEquiv : (X ⟶ (Over.pullback d).obj G) ≃* (Over.mk (X.hom ≫ d) ⟶ G) where
  toEquiv := testPointsEquiv d G X
  map_mul' := testPointToBase_mul d G X

end LocalDensityMass.ScalarFiber

namespace LocalDensityMass.ComponentAffine
universe u
variable {k R S : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Scalar-algebra equivalence gives contravariant Over-Spec iso. -/
def algebraIso (e : R ≃ₐ[k] S) :
    AffineEtaleReduction.affine (A := k) S ≅ AffineEtaleReduction.affine (A := k) R where
  hom := AffineEtaleReduction.affineMap e.toAlgHom
  inv := AffineEtaleReduction.affineMap e.symm.toAlgHom
  hom_inv_id := by
    rw [← AffineEtaleReduction.affineMap_comp]
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (e.toAlgHom.comp e.symm.toAlgHom).toRingHom) = 𝟙 _
    have h : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id k S := by
      apply AlgHom.ext; intro s; exact e.apply_symm_apply s
    rw [h]
    exact Spec.map_id _
  inv_hom_id := by
    rw [← AffineEtaleReduction.affineMap_comp]
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (e.symm.toAlgHom.comp e.toAlgHom).toRingHom) = 𝟙 _
    have h : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id k R := by
      apply AlgHom.ext; intro r; exact e.symm_apply_apply r
    rw [h]
    exact Spec.map_id _

end LocalDensityMass.ComponentAffine

namespace LocalDensityMass.ComponentAffine
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Literal coordinates of a field-valued point, retaining its entire Spec map. -/
def fieldPointCoordinates (p : 𝟙_ (Over (Spec (.of K))) ⟶ AffineEtaleReduction.affine (A := K) R) :
    R →ₐ[K] K where
  __ := (Spec.preimage p.left).hom
  commutes' a := by
    have h : CommRingCat.ofHom (algebraMap K R) ≫ Spec.preimage p.left = 𝟙 (CommRingCat.of K) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
      simpa using p.w
    exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f a) h

theorem fieldPointCoordinates_spec (p : 𝟙_ (Over (Spec (.of K))) ⟶ AffineEtaleReduction.affine (A := K) R) :
    Spec.map (CommRingCat.ofHom (fieldPointCoordinates p).toRingHom) = p.left :=
  Spec.map_preimage p.left

/-- Pair evaluation retains every tensor coefficient. -/
theorem pairEvaluation {k B C : Type u} [CommRing k] [Algebra k K]
    [CommRing B] [Algebra k B] (j : B →ₐ[k] (C → K))
    (χ : B ⊗[k] B →ₐ[k] (C × C → K))
    (hχ : ∀ b d c c', χ (b ⊗ₜ[k] d) (c,c') = j b c * j d c')
    (c d : C) (w : B ⊗[k] B) :
    Algebra.TensorProduct.productMap ((Pi.evalAlgHom k (fun _ : C => K) c).comp j)
      ((Pi.evalAlgHom k (fun _ : C => K) d).comp j) w = χ w (c,d) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul b b' => rw [Algebra.TensorProduct.productMap_apply_tmul, hχ]; rfl

end LocalDensityMass.ComponentAffine

namespace LocalDensityMass.ScalarFiber
universe u
variable {B : Scheme.{u}}
attribute [local instance] Over.cartesianMonoidalCategory

/-- Entire postcomposition by a genuine group isomorphism on arbitrary tests. -/
def postIsoPoints {G H : Over B} [GrpObj G] [GrpObj H]
    (e : G ≅ H) [IsMonHom e.hom] (X : Over B) : (X ⟶ G) ≃* (X ⟶ H) where
  toFun p := p ≫ e.hom
  invFun p := p ≫ e.inv
  left_inv p := by simp [Category.assoc]
  right_inv p := by simp [Category.assoc]
  map_mul' p q := MonObj.mul_comp p q e.hom

/-- Test-domain isomorphisms preserve the whole point group by
precomposition, without a group assumption on the test scheme. -/
def preIsoPoints (G : Over B) [GrpObj G] {X Y : Over B} (e : X ≅ Y) :
    (Y ⟶ G) ≃* (X ⟶ G) where
  toFun p := e.hom ≫ p
  invFun p := e.inv ≫ p
  left_inv p := by simp [← Category.assoc]
  right_inv p := by simp [← Category.assoc]
  map_mul' p q := MonObj.comp_mul e.hom p q

end LocalDensityMass.ScalarFiber

namespace LocalDensityMass.ScalarFiber
universe u
variable {B T U : Scheme.{u}}
attribute [local instance] Over.cartesianMonoidalCategory

/-- Whole group transport and TWO field-test pullbacks compose before
specialization. No point-operation certificate is an input. -/
def residueTestPointsMulEquiv (d : T ⟶ B) (d' : U ⟶ B)
    (G : Over B) [GrpObj G] (X : Over T) (H : Over T)
    (e : (Over.pullback d).obj G ≅ H)
    (eX : Over.mk d' ≅ Over.mk (X.hom ≫ d)) :
    letI := GrpObj.ofIso e
    (X ⟶ H) ≃* (𝟙_ (Over U) ⟶ (Over.pullback d').obj G) := by
  letI := GrpObj.ofIso e
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.symm.hom := show IsMonHom e.inv from inferInstance
  exact (postIsoPoints e.symm X).trans
    ((testPointsMulEquiv d G X).trans ((preIsoPoints G eX).trans (pointsMulEquiv d' G).symm))

end LocalDensityMass.ScalarFiber

namespace LocalDensityMass.ScalarFiber
universe u
/-- Literal equality of structure maps gives the identity on the entire test scheme. -/
def testMapIso {B T : Scheme.{u}} (f g : T ⟶ B) (h : f = g) : Over.mk f ≅ Over.mk g where
  hom := Over.homMk (𝟙 T) ((Category.id_comp g).trans h.symm)
  inv := Over.homMk (𝟙 T) ((Category.id_comp f).trans h)
  hom_inv_id := by apply Over.OverMorphism.ext; exact Category.id_comp _
  inv_hom_id := by apply Over.OverMorphism.ext; exact Category.id_comp _
end LocalDensityMass.ScalarFiber
