import LocalDensityMass.Foundations.FiniteGroups.CyclicPointCoordinates
import LocalDensityMass.Geometry.Components.ComponentSchemes.FiniteFunctionComponentGroupCore
import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints

/-! The constant cyclic group and its group scalar pullback
live over the receiving commutative ring, including the constructed DVR. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.IntegralCyclicScheme
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
  [GrpObj (affine (A := A) R)] (O : Type u) [CommRing O] [Algebra A O]

def scalarMap : Spec (.of O) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A O))

abbrev target := (Over.pullback (scalarMap (A := A) O)).obj (affine (A := A) R)

def targetGroup : GrpObj (target (A := A) R O) :=
  Functor.grpObjObj (F := Over.pullback (scalarMap (A := A) O))

variable (S : Type u) [CommRing S] [Algebra O S] [Algebra A S] [IsScalarTower A O S]

/-- The identity on Spec S compares the two scalar structures. -/
def baseTestIso : affine (A := A) S ≅
    Over.mk ((affine (A := O) S).hom ≫ scalarMap (A := A) O) :=
  ScalarFiber.testMapIso _ _ (by
    change Spec.map (CommRingCat.ofHom (algebraMap A S)) =
      Spec.map (CommRingCat.ofHom (algebraMap O S)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A O))
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq A O S))

/-- All affine test points of the O-pullback have the A-group law. -/
def points :
    letI := targetGroup (A := A) R O
    (affine (A := O) S ⟶ target (A := A) R O) ≃* (affine (A := A) S ⟶ affine (A := A) R) := by
  letI := targetGroup (A := A) R O
  exact (ScalarFiber.testPointsMulEquiv (scalarMap (A := A) O) (affine (A := A) R)
    (affine (A := O) S)).trans (ScalarFiber.preIsoPoints (affine (A := A) R) (baseTestIso O S))

theorem points_apply (p : affine (A := O) S ⟶ target (A := A) R O) :
    ((points (A := A) R O S) p).left = p.left ≫
      pullback.fst (affine (A := A) R).hom (scalarMap (A := A) O) := by
  simp [points, ScalarFiber.testPointsMulEquiv, ScalarFiber.testPointsEquiv,
    ScalarFiber.testPointToBase, ScalarFiber.preIsoPoints, baseTestIso,
    ScalarFiber.testMapIso]

theorem points_natural {T : Type u} [CommRing T] [Algebra O T] [Algebra A T]
    [IsScalarTower A O T] (φ : S →ₐ[O] T) (p : affine (A := O) S ⟶ target (A := A) R O) :
    (points (A := A) R O T) (affineMap φ ≫ p) =
      affineMap (φ.restrictScalars A) ≫ (points (A := A) R O S) p := by
  apply Over.OverMorphism.ext
  simp only [points_apply, Over.comp_left, Category.assoc]
  rfl

variable (l : ℕ) [NeZero l]
  (g : affine (A := A) O ⟶ affine (A := A) R) (hg : orderOf g = l)

/-- Universe lift of the finite cyclic labels. No labels are discarded. -/
abbrev labels := ULift.{u} (Multiplicative (ZMod l))

abbrev constant := affine (A := O) (labels.{u} l → O)

/-- Exact reindexing retains every old cyclic coefficient. -/
def relabel : (Multiplicative (ZMod l) → O) ≃ₐ[O] (labels.{u} l → O) where
  toFun f c := f c.down
  invFun f c := f ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def familyCoefficients : R →ₐ[A] (labels.{u} l → O) :=
  ((relabel O l).toAlgHom.restrictScalars A).comp
    (CyclicPointCoordinates.coefficients R l g hg)

def familyMap : affine (A := A) (labels.{u} l → O) ⟶ affine (A := A) R :=
  affineMap (familyCoefficients R O l g hg)

def constantGroup : GrpObj (constant O l) :=
  FiniteFunctionGroup.schemeGroup (k := O) (C := labels.{u} l)

/-- Morphism over O to the group pulled back to O. -/
def morphism : constant O l ⟶ target (A := A) R O :=
  (points (A := A) R O (labels.{u} l → O)).symm (familyMap R O l g hg)

theorem points_morphism :
    (points (A := A) R O (labels.{u} l → O)) (morphism R O l g hg) = familyMap R O l g hg :=
  (points (A := A) R O (labels.{u} l → O)).apply_symm_apply _

theorem morphism_fst :
    (morphism R O l g hg).left ≫ pullback.fst (affine (A := A) R).hom
      (scalarMap (A := A) O) = (familyMap R O l g hg).left := by
  rw [← points_apply, points_morphism]

theorem morphism_snd :
    (morphism R O l g hg).left ≫ pullback.snd (affine (A := A) R).hom
      (scalarMap (A := A) O) = (constant O l).hom :=
  (morphism R O l g hg).w

/-- Each label is a true O-section of the constant group. -/
def evaluation (c : Multiplicative (ZMod l)) : affine (A := O) O ⟶ constant O l :=
  affineMap (Pi.evalAlgHom O (fun _ : labels.{u} l => O) ⟨c⟩)

theorem morphism_evaluation (c : Multiplicative (ZMod l)) :
    (points (A := A) R O O) (evaluation O l c ≫ morphism R O l g hg) =
      CyclicPoint.hom l g hg c := by
  rw [evaluation, points_natural, points_morphism]
  apply (coordinatesEquiv R).injective
  change coordinates R _ = coordinates R _
  rw [coordinates_comp]
  simp only [familyMap, coordinates_affineMap]
  rfl

theorem morphism_generator :
    (points (A := A) R O O) (evaluation O l (Multiplicative.ofAdd (1 : ZMod l)) ≫
      morphism R O l g hg) = g := by
  rw [morphism_evaluation, CyclicPoint.hom_generator]

def leftCoefficients : (labels.{u} l → O) →ₐ[O]
    (labels.{u} l × labels.{u} l → O) where
  toFun f p := f p.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def rightCoefficients : (labels.{u} l → O) →ₐ[O]
    (labels.{u} l × labels.{u} l → O) where
  toFun f p := f p.2
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- The full pair-coordinate scheme is the product over O. -/
def pairComparison : affine (A := O)
    (labels.{u} l × labels.{u} l → O) ⟶
      constant O l ⊗ constant O l :=
  affineMap (FiniteFunctionGroup.pairEquiv (k := O)
    (C := labels.{u} l)).toAlgHom ≫
      ComponentAffine.tensorComparison (labels.{u} l → O)

theorem pairComparison_fst : pairComparison O l ≫ fst (constant O l) (constant O l) =
    affineMap (leftCoefficients O l) := by
  rw [pairComparison, Category.assoc, ComponentAffine.tensorComparison_fst,
    ← affineMap_comp]
  apply congrArg affineMap
  apply AlgHom.ext
  intro f
  funext p
  change (FiniteFunctionGroup.pairEquiv (k := O) (C := labels.{u} l)) (f ⊗ₜ[O] 1) p = f p.1
  rw [FiniteFunctionGroup.mixedEquiv_tmul]
  exact mul_one _

theorem pairComparison_snd : pairComparison O l ≫ snd (constant O l) (constant O l) =
    affineMap (rightCoefficients O l) := by
  rw [pairComparison, Category.assoc, ComponentAffine.tensorComparison_snd,
    ← affineMap_comp]
  apply congrArg affineMap
  apply AlgHom.ext
  intro f
  funext p
  change (FiniteFunctionGroup.pairEquiv (k := O) (C := labels.{u} l)) (1 ⊗ₜ[O] f) p = f p.2
  rw [FiniteFunctionGroup.mixedEquiv_tmul]
  exact one_mul _

theorem pairComparison_mul :
    letI := constantGroup O l
    pairComparison O l ≫ μ[constant O l] =
      affineMap (FiniteFunctionGroup.productCoefficients (k := O)
        (C := labels.{u} l)) := by
  letI := constantGroup O l
  have hm : ComponentAffine.tensorComparison (labels.{u} l → O) ≫ μ[constant O l] =
      affineMap (FiniteFunctionGroup.comultiplication (k := O) (C := labels.{u} l)) := by
    exact FiniteFunctionGroup.schemeGroup_multiplication (k := O) (C := labels.{u} l)
  rw [pairComparison, Category.assoc, hm, ← affineMap_comp]
  apply congrArg affineMap
  apply AlgHom.ext
  intro f
  exact (FiniteFunctionGroup.pairEquiv (k := O)
    (C := labels.{u} l)).apply_symm_apply _

theorem pairComparison_epi : Epi (pairComparison O l).left := by
  haveI : IsIso (affineMap (FiniteFunctionGroup.pairEquiv (k := O)
      (C := labels.{u} l)).toAlgHom).left := by
    change IsIso (ComponentAffine.algebraIso
      (FiniteFunctionGroup.pairEquiv (k := O) (C := labels.{u} l))).hom.left
    infer_instance
  change Epi ((affineMap (FiniteFunctionGroup.pairEquiv (k := O)
    (C := labels.{u} l)).toAlgHom).left ≫
      (pullbackSpecIso O (labels.{u} l → O)
        (labels.{u} l → O)).inv)
  infer_instance

/-- Multiplication is checked on the entire finite pair algebra, over O. -/
theorem morphism_mul :
    letI := constantGroup O l
    letI := targetGroup (A := A) R O
    μ[constant O l] ≫ morphism R O l g hg =
      (morphism R O l g hg ⊗ₘ morphism R O l g hg) ≫ μ[target (A := A) R O] := by
  letI := constantGroup O l
  letI := targetGroup (A := A) R O
  have h : affineMap (FiniteFunctionGroup.productCoefficients (k := O)
      (C := labels.{u} l)) ≫ morphism R O l g hg =
      (affineMap (leftCoefficients O l) ≫ morphism R O l g hg) *
        (affineMap (rightCoefficients O l) ≫ morphism R O l g hg) := by
    apply (points (A := A) R O (labels.{u} l × labels.{u} l → O)).injective
    rw [map_mul, points_natural, points_natural, points_natural, points_morphism]
    apply (coordinatesEquiv R).injective
    change coordinates R _ = coordinates R _
    rw [coordinates_mul, coordinates_comp, coordinates_comp, coordinates_comp]
    simp only [familyMap, coordinates_affineMap]
    apply AlgHom.ext
    intro r
    funext p
    have hp (w : R ⊗[A] R) :
        (Algebra.TensorProduct.lift
          (((leftCoefficients O l).restrictScalars A).comp (familyCoefficients R O l g hg))
          (((rightCoefficients O l).restrictScalars A).comp (familyCoefficients R O l g hg))
          (fun _ _ => Commute.all _ _) w) p =
            CyclicPointCoordinates.pairEvaluation R l g hg w (p.1.down,p.2.down) := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero, Pi.zero_apply]
      | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
      | tmul x y => rfl
    simp only [AlgHom.comp_apply]
    rw [hp]
    exact congrArg (fun f : R →ₐ[A]
      (Multiplicative (ZMod l) × Multiplicative (ZMod l) → O) => f r (p.1.down,p.2.down))
        (CyclicPointCoordinates.multiplication R l g hg).symm
  have hh : pairComparison O l ≫ μ[constant O l] ≫ morphism R O l g hg =
      pairComparison O l ≫ (morphism R O l g hg ⊗ₘ morphism R O l g hg) ≫
        μ[target (A := A) R O] := by
    rw [← Category.assoc, pairComparison_mul, h]
    rw [Hom.mul_def, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
      rw [← Category.assoc, pairComparison_fst]
    · simp [Category.assoc]
      rw [← Category.assoc, pairComparison_snd]
  apply Over.OverMorphism.ext
  letI := pairComparison_epi O l
  apply (cancel_epi (pairComparison O l).left).mp
  exact congrArg (fun z => z.left) hh

/-- A multiplicative morphism into a group also preserves its unit. -/
theorem isMonHom_of_multiplication {B : Scheme.{u}} {G H : Over B}
    [GrpObj G] [GrpObj H] (f : G ⟶ H)
    (hm : μ[G] ≫ f = (f ⊗ₘ f) ≫ μ[H]) : IsMonHom f where
  mul_hom := hm
  one_hom := by
    have hp (X : Over B) (p q : X ⟶ G) : (p*q) ≫ f = (p ≫ f) * (q ≫ f) := by
      rw [Hom.mul_def, Category.assoc, hm, ← Category.assoc, lift_map, Hom.mul_def]
    have h := hp (𝟙_ (Over B)) 1 1
    rw [one_mul] at h
    have hu : (1 : 𝟙_ (Over B) ⟶ G) ≫ f = 1 :=
      mul_left_cancel (h.symm.trans (mul_one _).symm)
    simpa only [Hom.one_def, toUnit_unit, Category.id_comp] using hu

/-- Genuine integral O-base group morphism, derived from the whole cyclic equations. -/
theorem morphism_isMonHom :
    letI := constantGroup O l
    letI := targetGroup (A := A) R O
    IsMonHom (morphism R O l g hg) := by
  letI := constantGroup O l
  letI := targetGroup (A := A) R O
  exact isMonHom_of_multiplication _ (morphism_mul R O l g hg)

/-- The scheme morphism gives a group hom on every scheme test over O. -/
def testPoints (X : Over (Spec (.of O))) :
    letI := constantGroup O l
    letI := targetGroup (A := A) R O
    (X ⟶ constant O l) →* (X ⟶ target (A := A) R O) := by
  letI := constantGroup O l
  letI := targetGroup (A := A) R O
  letI := morphism_isMonHom R O l g hg
  exact { toFun p := p ≫ morphism R O l g hg
          map_one' := MonObj.one_comp _
          map_mul' p q := MonObj.mul_comp p q _ }

/-- Entire reduction is retained over arbitrary receiving rings. -/
theorem morphism_reduction {E : Type u} [CommRing E] [Algebra A E]
    (ρ : O →ₐ[A] E) (c : Multiplicative (ZMod l)) :
    pointsMap R ρ ((points (A := A) R O O)
      (evaluation O l c ≫ morphism R O l g hg)) =
        pointsMap R ρ (CyclicPoint.hom l g hg c) :=
  congrArg (pointsMap R ρ) (morphism_evaluation R O l g hg c)

end LocalDensityMass.IntegralCyclicScheme
