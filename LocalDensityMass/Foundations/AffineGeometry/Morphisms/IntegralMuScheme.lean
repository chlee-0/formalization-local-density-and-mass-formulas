import LocalDensityMass.Foundations.FiniteGroups.PolynomialCyclicSplit
import LocalDensityMass.Foundations.FiniteGroups.IntegralCyclicScheme

/-! The polynomial root-of-unity scheme, its integral cyclic splitting,
and its morphism to the group pulled back to the receiving ring. -/

noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.PolynomialCyclicSplit
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {O : Type u} [CommRing O] (l : ℕ) [NeZero l]

/-- Reindex the full function algebra by the very same cyclic labels. -/
def relabel : (Fin l → O) ≃ₐ[O] (IntegralCyclicScheme.labels.{u} l → O) where
  toFun f c := f ((ZMod.finEquiv l).symm c.down.toAdd)
  invFun f i := f ⟨Multiplicative.ofAdd (ZMod.finEquiv l i)⟩
  left_inv f := by ext i; simp
  right_inv f := by ext c; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable (a : O) (ha : a ^ l = 1)

/-- The literal character function, retaining the old label exponent. -/
def character : IntegralCyclicScheme.labels.{u} l → O := fun c => a ^ c.down.toAdd.val

@[simp] theorem relabel_evaluation_root :
    relabel (O := O) l (evaluation l a ha (AdjoinRoot.root (polynomial (O := O) l))) =
      character l a := by
  ext c
  change evaluation l a ha (AdjoinRoot.root (polynomial (O := O) l))
    ((ZMod.finEquiv l).symm c.down.toAdd) = _
  rw [evaluation_root]
  congr 1
  cases l with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

include ha in
/-- The root character respects the cyclic label product. -/
theorem character_mul (c d : IntegralCyclicScheme.labels.{u} l) :
    character l a (c * d) = character l a c * character l a d := by
  change a ^ (c.down.toAdd + d.down.toAdd).val = _
  rw [ZMod.val_add, ← pow_eq_pow_mod _ ha, pow_add]
  rfl

variable [Nontrivial O]
variable (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))

/-- The entire polynomial algebra is the labelled constant cyclic algebra. -/
def labelledSplitting : coordinate (O := O) l ≃ₐ[O] (IntegralCyclicScheme.labels.{u} l → O) :=
  (splitting l a ha hu).trans (relabel l)

@[simp] theorem labelledSplitting_root :
    labelledSplitting l a ha hu (AdjoinRoot.root (polynomial (O := O) l)) = character l a :=
  relabel_evaluation_root l a ha

/-- All polynomial coefficients retain their label evaluation. -/
theorem labelledSplitting_mk (f : O[X]) (c : IntegralCyclicScheme.labels.{u} l) :
    labelledSplitting l a ha hu (AdjoinRoot.mk (polynomial (O := O) l) f) c =
      f.eval (a ^ c.down.toAdd.val) := by
  change evaluation l a ha (AdjoinRoot.mk (polynomial (O := O) l) f)
    ((ZMod.finEquiv l).symm c.down.toAdd) = _
  rw [evaluation_mk]
  congr 2
  cases l with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- Whole quotient scalar comparison, including every old coefficient and label. -/
theorem labelledSplitting_scalar {E : Type u} [CommRing E] [Nontrivial E]
    (ρ : O →+* E) (w : coordinate (O := O) l) (c : IntegralCyclicScheme.labels.{u} l) :
    ρ (labelledSplitting l a ha hu w c) =
      labelledSplitting l (ρ a) (by rw [← map_pow, ha, map_one])
        (fun i j hij => by simpa only [map_sub, map_pow] using (hu i j hij).map ρ) (scalarMap l ρ w) c := by
  exact evaluation_scalar l a ha ρ w ((ZMod.finEquiv l).symm c.down.toAdd)

/-- The polynomial mu_l scheme over O. -/
abbrev scheme := AffineEtaleReduction.affine (A := O) (coordinate (O := O) l)

/-- The genuine integral scheme splitting, with the full evaluation map. -/
def schemeIso : IntegralCyclicScheme.constant O l ≅ scheme (O := O) l :=
  ComponentAffine.algebraIso (labelledSplitting l a ha hu)

/-- Group structure transferred through the integral polynomial splitting. -/
def schemeGroup : GrpObj (scheme (O := O) l) :=
  letI := IntegralCyclicScheme.constantGroup O l
  GrpObj.ofIso (schemeIso l a ha hu)

/-- The integral splitting is a group-scheme isomorphism. -/
theorem schemeIso_isMonHom :
    letI := IntegralCyclicScheme.constantGroup O l
    letI := schemeGroup l a ha hu
    IsMonHom (schemeIso l a ha hu).hom := by
  letI := IntegralCyclicScheme.constantGroup O l
  exact CategoryTheory.isMonHom_ofIso (schemeIso l a ha hu)

/-- Polynomial counit: the universal root evaluates to one. -/
def counit : coordinate (O := O) l →ₐ[O] O :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId O O) 1 (by simp [polynomial])

/-- Polynomial comultiplication: the universal root maps to t tensor t. -/
def comultiplication : coordinate (O := O) l →ₐ[O]
    (coordinate (O := O) l) ⊗[O] (coordinate (O := O) l) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId O _)
    ((AdjoinRoot.root (polynomial (O := O) l)) ⊗ₜ[O] (AdjoinRoot.root (polynomial (O := O) l))) (by
      change Polynomial.eval₂ (Algebra.ofId O _).toRingHom
        ((AdjoinRoot.root (polynomial (O := O) l)) ⊗ₜ[O]
          (AdjoinRoot.root (polynomial (O := O) l))) (X ^ l - 1 : O[X]) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one, Algebra.TensorProduct.tmul_pow,
        root_pow, Algebra.TensorProduct.one_def, sub_self])

/-- Polynomial inversion: the universal root maps to t to the power l minus one. -/
def antipode : coordinate (O := O) l →ₐ[O] coordinate (O := O) l :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId O _)
    ((AdjoinRoot.root (polynomial (O := O) l)) ^ (l - 1)) (by
      change Polynomial.eval₂ (Algebra.ofId O _).toRingHom
        (AdjoinRoot.root (polynomial (O := O) l) ^ (l - 1)) (X ^ l - 1 : O[X]) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one, ← pow_mul, Nat.mul_comm, pow_mul, root_pow, one_pow, sub_self])

/-- The full inverse square, proved by cyclic multiplication and unit cancellation. -/
theorem antipode_square :
    (FiniteFunctionGroup.antipode (k := O)).comp (labelledSplitting l a ha hu).toAlgHom =
      (labelledSplitting l a ha hu).toAlgHom.comp (antipode (O := O) l) := by
  apply AdjoinRoot.algHom_ext
  change (labelledSplitting l a ha hu (AdjoinRoot.root (polynomial (O := O) l))) ∘ Inv.inv = _
  rw [labelledSplitting_root]
  ext c
  simp only [AlgHom.comp_apply, antipode, AdjoinRoot.liftAlgHom_root]
  change character l a c⁻¹ = (labelledSplitting l a ha hu)
    ((AdjoinRoot.root (polynomial (O := O) l)) ^ (l - 1)) c
  rw [map_pow, labelledSplitting_root]
  have hc : character l a c * character l a c⁻¹ = 1 := by
    rw [← character_mul l a ha, mul_inv_cancel]
    simp [character]
  have hu' : IsUnit (character l a c) := ⟨⟨character l a c, character l a c⁻¹,
    hc, by simpa only [mul_comm] using hc⟩,rfl⟩
  apply hu'.mul_left_cancel
  simp only [Pi.pow_apply]
  rw [hc, ← pow_succ', Nat.sub_add_cancel (NeZero.one_le (n := l))]
  change 1 = (a ^ c.down.toAdd.val) ^ l
  rw [← pow_mul, Nat.mul_comm, pow_mul, ha, one_pow]

/-- The full comultiplication square identifies the transported law with mu_l multiplication. -/
theorem comultiplication_square :
    (Algebra.TensorProduct.map (labelledSplitting l a ha hu).toAlgHom
      (labelledSplitting l a ha hu).toAlgHom).comp (comultiplication (O := O) l) =
    (FiniteFunctionGroup.comultiplication (k := O)).comp (labelledSplitting l a ha hu).toAlgHom := by
  apply AdjoinRoot.algHom_ext
  apply (FiniteFunctionGroup.pairEquiv (k := O)).injective
  ext cd
  rcases cd with ⟨c,d⟩
  simp only [AlgHom.comp_apply, comultiplication, AdjoinRoot.liftAlgHom_root,
    Algebra.TensorProduct.map_tmul,
    FiniteFunctionGroup.mixedEquiv_tmul, FiniteFunctionGroup.comultiplication_coefficient]
  change (labelledSplitting l a ha hu (AdjoinRoot.root (polynomial (O := O) l))) c *
    (labelledSplitting l a ha hu (AdjoinRoot.root (polynomial (O := O) l))) d =
      (labelledSplitting l a ha hu (AdjoinRoot.root (polynomial (O := O) l))) (c * d)
  rw [labelledSplitting_root]
  exact (character_mul l a ha c d).symm

/-- Entire counit square, not just equality at field points. -/
theorem counit_square :
    (FiniteFunctionGroup.counit (k := O)).comp (labelledSplitting l a ha hu).toAlgHom =
      counit (O := O) l := by
  apply AdjoinRoot.algHom_ext
  simp [counit, labelledSplitting_root, FiniteFunctionGroup.counit, character]

/-- The transported scheme product is exactly the standard polynomial mu_l product. -/
theorem schemeGroup_multiplication :
    letI := schemeGroup l a ha hu
    ComponentAffine.tensorComparison (coordinate (O := O) l) ≫ μ[scheme (O := O) l] =
      AffineEtaleReduction.affineMap (comultiplication (O := O) l) := by
  letI := IntegralCyclicScheme.constantGroup O l
  letI := schemeGroup l a ha hu
  let e := labelledSplitting l a ha hu
  let θ := Algebra.TensorProduct.map e.toAlgHom e.toAlgHom
  haveI : IsIso (AffineEtaleReduction.affineMap θ) :=
    show IsIso (ComponentAffine.algebraIso (Algebra.TensorProduct.congr e e)).hom from inferInstance
  letI : IsMonHom (schemeIso l a ha hu).hom := schemeIso_isMonHom l a ha hu
  apply (cancel_epi (AffineEtaleReduction.affineMap θ)).mp
  rw [← Category.assoc, ← ComponentAffine.tensorComparison_natural]
  change ComponentAffine.tensorComparison _ ≫
    ((schemeIso l a ha hu).hom ⊗ₘ (schemeIso l a ha hu).hom) ≫ μ[scheme (O := O) l] = _
  have hm : ComponentAffine.tensorComparison (IntegralCyclicScheme.labels.{u} l → O) ≫
      μ[IntegralCyclicScheme.constant O l] =
      AffineEtaleReduction.affineMap (FiniteFunctionGroup.comultiplication
        (k := O) (C := IntegralCyclicScheme.labels.{u} l)) := by
    exact FiniteFunctionGroup.schemeGroup_multiplication
      (k := O) (C := IntegralCyclicScheme.labels.{u} l)
  rw [← IsMonHom.mul_hom, ← Category.assoc, hm]
  change AffineEtaleReduction.affineMap _ ≫ AffineEtaleReduction.affineMap e.toAlgHom = _
  rw [← AffineEtaleReduction.affineMap_comp, ← AffineEtaleReduction.affineMap_comp]
  exact congrArg AffineEtaleReduction.affineMap (comultiplication_square l a ha hu).symm

/-- The group unit is the polynomial counit, with t mapping to one. -/
theorem schemeGroup_unit :
    letI := schemeGroup l a ha hu
    (η[scheme (O := O) l]).left =
      Spec.map (CommRingCat.ofHom (counit (O := O) l).toRingHom) := by
  letI := IntegralCyclicScheme.constantGroup O l
  letI := schemeGroup l a ha hu
  letI : IsMonHom (schemeIso l a ha hu).hom := schemeIso_isMonHom l a ha hu
  have h := IsMonHom.one_hom (schemeIso l a ha hu).hom
  have h' := congrArg (fun f => f.left) h
  change (η[IntegralCyclicScheme.constant O l]).left ≫
    Spec.map (CommRingCat.ofHom (labelledSplitting l a ha hu).toAlgHom.toRingHom) = _ at h'
  have hunit : (η[IntegralCyclicScheme.constant O l]).left =
      Spec.map (CommRingCat.ofHom (FiniteFunctionGroup.counit
        (k := O) (C := IntegralCyclicScheme.labels.{u} l)).toRingHom) := by
    exact FiniteFunctionGroup.schemeGroup_unit
      (k := O) (C := IntegralCyclicScheme.labels.{u} l)
  rw [hunit, ← Spec.map_comp] at h'
  apply h'.symm.trans
  exact congrArg Spec.map (congrArg (fun f : coordinate (O := O) l →ₐ[O] O =>
    CommRingCat.ofHom f.toRingHom) (counit_square l a ha hu))

/-- The group inverse is the polynomial inversion, with t mapping to t^(l-1). -/
theorem schemeGroup_inverse :
    letI := schemeGroup l a ha hu
    (ι[scheme (O := O) l]).left =
      Spec.map (CommRingCat.ofHom (antipode (O := O) l).toRingHom) := by
  letI := IntegralCyclicScheme.constantGroup O l
  letI := schemeGroup l a ha hu
  letI : IsMonHom (schemeIso l a ha hu).hom := schemeIso_isMonHom l a ha hu
  apply (cancel_epi (schemeIso l a ha hu).hom.left).mp
  have h := congrArg (fun f => f.left) (GrpObj.inv_hom (schemeIso l a ha hu).hom)
  change (ι[IntegralCyclicScheme.constant O l]).left ≫
    Spec.map (CommRingCat.ofHom (labelledSplitting l a ha hu).toAlgHom.toRingHom) =
      (schemeIso l a ha hu).hom.left ≫ (ι[scheme (O := O) l]).left at h
  have hinv : (ι[IntegralCyclicScheme.constant O l]).left =
      Spec.map (CommRingCat.ofHom (FiniteFunctionGroup.antipode
        (k := O) (C := IntegralCyclicScheme.labels.{u} l)).toRingHom) := by
    exact FiniteFunctionGroup.schemeGroup_inverse
      (k := O) (C := IntegralCyclicScheme.labels.{u} l)
  rw [← h, hinv]
  change Spec.map (CommRingCat.ofHom _ ) ≫ Spec.map (CommRingCat.ofHom _) =
    Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (congrArg (fun f => CommRingCat.ofHom f.toRingHom)
    (antipode_square l a ha hu))

end LocalDensityMass.PolynomialCyclicSplit

namespace LocalDensityMass.IntegralMuScheme
universe u
attribute [local instance] Over.cartesianMonoidalCategory
open PolynomialCyclicSplit
variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
  [GrpObj (AffineEtaleReduction.affine (A := A) R)]
  (O : Type u) [CommRing O] [Nontrivial O] [Algebra A O]
  (l : ℕ) [NeZero l] (a : O) (ha : a ^ l = 1)
  (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
  (g : AffineEtaleReduction.affine (A := A) O ⟶ AffineEtaleReduction.affine (A := A) R)
  (hg : orderOf g = l)

/-- Mu_l morphism to the group pulled back over O. -/
def morphism : scheme (O := O) l ⟶ IntegralCyclicScheme.target (A := A) R O :=
  (schemeIso l a ha hu).inv ≫ IntegralCyclicScheme.morphism R O l g hg

/-- The entire mu_l scheme map preserves unit and multiplication over the correct O-base. -/
theorem morphism_isMonHom :
    letI := schemeGroup l a ha hu
    letI := IntegralCyclicScheme.targetGroup (A := A) R O
    IsMonHom (morphism R O l a ha hu g hg) := by
  letI := IntegralCyclicScheme.constantGroup O l
  letI := schemeGroup l a ha hu
  letI := IntegralCyclicScheme.targetGroup (A := A) R O
  letI : IsMonHom (schemeIso l a ha hu).hom := schemeIso_isMonHom l a ha hu
  letI := IntegralCyclicScheme.morphism_isMonHom R O l g hg
  change IsMonHom ((schemeIso l a ha hu).inv ≫ IntegralCyclicScheme.morphism R O l g hg)
  infer_instance

/-- Every old cyclic label is retained as a genuine polynomial mu_l point. -/
def labelledPoint (c : Multiplicative (ZMod l)) :
    AffineEtaleReduction.affine (A := O) O ⟶ scheme (O := O) l :=
  IntegralCyclicScheme.evaluation O l c ≫ (schemeIso l a ha hu).hom

/-- Full coordinates of each labelled polynomial point, including the universal root. -/
theorem labelledPoint_coordinates (c : Multiplicative (ZMod l)) :
    AffineEtaleReduction.coordinates (coordinate (O := O) l) (labelledPoint O l a ha hu c) =
      (Pi.evalAlgHom O (fun _ : IntegralCyclicScheme.labels.{u} l => O) ⟨c⟩).comp
        (labelledSplitting l a ha hu).toAlgHom := by
  change AffineEtaleReduction.coordinates _ (AffineEtaleReduction.affineMap _ ≫
    AffineEtaleReduction.affineMap _) = _
  rw [← AffineEtaleReduction.affineMap_comp, AffineEtaleReduction.coordinates_affineMap]

/-- Every old polynomial coefficient has its literal expected point value. -/
theorem labelledPoint_polynomial (c : Multiplicative (ZMod l)) (f : O[X]) :
    AffineEtaleReduction.coordinates (coordinate (O := O) l) (labelledPoint O l a ha hu c)
      (AdjoinRoot.mk (polynomial (O := O) l) f) = f.eval (a ^ c.toAdd.val) := by
  rw [labelledPoint_coordinates]
  exact labelledSplitting_mk l a ha hu f ⟨c⟩

/-- The primitive-root label is the polynomial point t maps to a. -/
theorem labelledPoint_generator_root :
    AffineEtaleReduction.coordinates (coordinate (O := O) l)
      (labelledPoint O l a ha hu (Multiplicative.ofAdd (1 : ZMod l)))
      (AdjoinRoot.root (polynomial (O := O) l)) = a := by
  rw [labelledPoint_coordinates]
  change labelledSplitting l a ha hu (AdjoinRoot.root (polynomial (O := O) l)) _ = a
  rw [labelledSplitting_root]
  change a ^ (1 : ZMod l).val = a
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ ha, pow_one]

/-- Whole source-point values, for every cyclic label. -/
theorem morphism_label (c : Multiplicative (ZMod l)) :
    IntegralCyclicScheme.points (A := A) R O O
      (labelledPoint O l a ha hu c ≫ morphism R O l a ha hu g hg) =
        CyclicPoint.hom l g hg c := by
  simp only [labelledPoint, morphism, Category.assoc, Iso.hom_inv_id_assoc]
  exact IntegralCyclicScheme.morphism_evaluation R O l g hg c

/-- The primitive-root label maps to the same complete group point. -/
theorem morphism_generator :
    IntegralCyclicScheme.points (A := A) R O O
      (labelledPoint O l a ha hu (Multiplicative.ofAdd (1 : ZMod l)) ≫
        morphism R O l a ha hu g hg) = g := by
  rw [morphism_label, CyclicPoint.hom_generator]

/-- The entire reduction of every label uses the retained scalar map. -/
theorem morphism_reduction {E : Type u} [CommRing E] [Algebra A E]
    (ρ : O →ₐ[A] E) (c : Multiplicative (ZMod l)) :
    AffineEtaleReduction.pointsMap R ρ
      (IntegralCyclicScheme.points (A := A) R O O
        (labelledPoint O l a ha hu c ≫ morphism R O l a ha hu g hg)) =
      AffineEtaleReduction.pointsMap R ρ (CyclicPoint.hom l g hg c) := by
  rw [morphism_label]

/-- Group homomorphism on every test scheme over O. -/
def testPoints (X : Over (NaiveOrthogonal.Base (A := O))) :
    letI := schemeGroup l a ha hu
    letI := IntegralCyclicScheme.targetGroup (A := A) R O
    (X ⟶ scheme (O := O) l) →* (X ⟶ IntegralCyclicScheme.target (A := A) R O) := by
  letI := schemeGroup l a ha hu
  letI := IntegralCyclicScheme.targetGroup (A := A) R O
  letI := morphism_isMonHom R O l a ha hu g hg
  exact { toFun p := p ≫ morphism R O l a ha hu g hg
          map_one' := MonObj.one_comp _
          map_mul' p q := MonObj.mul_comp p q _ }


/-- The entire mu_l morphism has the inverse-splitting coordinate hom. -/
theorem morphism_coordinates :
    letI : Algebra A (coordinate (O := O) l) :=
      ((algebraMap O (coordinate (O := O) l)).comp (algebraMap A O)).toAlgebra
    letI : SMul A (coordinate (O := O) l) := Algebra.toSMul
    letI : SMul O (coordinate (O := O) l) := Algebra.toSMul
    letI : Module A (coordinate (O := O) l) := Algebra.toModule
    letI : Module O (coordinate (O := O) l) := Algebra.toModule
    letI : IsScalarTower A O (coordinate (O := O) l) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    AffineEtaleReduction.coordinates R
      (IntegralCyclicScheme.points (A := A) R O (coordinate (O := O) l)
        (morphism R O l a ha hu g hg)) =
      ((labelledSplitting l a ha hu).symm.toAlgHom.restrictScalars A).comp
        (IntegralCyclicScheme.familyCoefficients R O l g hg) := by
  letI : Algebra A (coordinate (O := O) l) :=
    ((algebraMap O (coordinate (O := O) l)).comp (algebraMap A O)).toAlgebra
  letI : SMul A (coordinate (O := O) l) := Algebra.toSMul
  letI : SMul O (coordinate (O := O) l) := Algebra.toSMul
  letI : Module A (coordinate (O := O) l) := Algebra.toModule
  letI : Module O (coordinate (O := O) l) := Algebra.toModule
  letI : IsScalarTower A O (coordinate (O := O) l) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := IntegralCyclicScheme.points_natural (A := A) R O
    (IntegralCyclicScheme.labels.{u} l → O) (labelledSplitting l a ha hu).symm.toAlgHom
    (IntegralCyclicScheme.morphism R O l g hg)
  rw [IntegralCyclicScheme.points_morphism] at h
  have hc := congrArg (AffineEtaleReduction.coordinates R) h
  simpa only [morphism, schemeIso, ComponentAffine.algebraIso,
    IntegralCyclicScheme.familyMap, AffineEtaleReduction.coordinates_comp,
    AffineEtaleReduction.coordinates_affineMap] using hc

/-- Every coefficient of the morphism evaluates at every label. -/
theorem morphism_coordinates_label (r : R) (c : Multiplicative (ZMod l)) :
    letI : Algebra A (coordinate (O := O) l) :=
      ((algebraMap O (coordinate (O := O) l)).comp (algebraMap A O)).toAlgebra
    letI : SMul A (coordinate (O := O) l) := Algebra.toSMul
    letI : SMul O (coordinate (O := O) l) := Algebra.toSMul
    letI : Module A (coordinate (O := O) l) := Algebra.toModule
    letI : Module O (coordinate (O := O) l) := Algebra.toModule
    letI : IsScalarTower A O (coordinate (O := O) l) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    labelledSplitting l a ha hu
      (AffineEtaleReduction.coordinates R
        (IntegralCyclicScheme.points (A := A) R O (coordinate (O := O) l)
          (morphism R O l a ha hu g hg)) r) ⟨c⟩ =
        AffineEtaleReduction.coordinates R (CyclicPoint.hom l g hg c) r := by
  letI : Algebra A (coordinate (O := O) l) :=
    ((algebraMap O (coordinate (O := O) l)).comp (algebraMap A O)).toAlgebra
  letI : SMul A (coordinate (O := O) l) := Algebra.toSMul
  letI : SMul O (coordinate (O := O) l) := Algebra.toSMul
  letI : Module A (coordinate (O := O) l) := Algebra.toModule
  letI : Module O (coordinate (O := O) l) := Algebra.toModule
  letI : IsScalarTower A O (coordinate (O := O) l) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [morphism_coordinates]
  change labelledSplitting l a ha hu
    ((labelledSplitting l a ha hu).symm
      (IntegralCyclicScheme.familyCoefficients R O l g hg r)) ⟨c⟩ = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

/-- The whole morphism commutes with the quotient scalar map. The
receiving order is explicit generically. The source constructor derives it. -/
theorem morphism_coordinates_scalar
    {E : Type u} [CommRing E] [Nontrivial E] [Algebra A E]
    (ρ : O →ₐ[A] E) (hρ : orderOf (AffineEtaleReduction.pointsMap R ρ g) = l) (r : R) :
    letI : Algebra A (coordinate (O := O) l) :=
      ((algebraMap O (coordinate (O := O) l)).comp (algebraMap A O)).toAlgebra
    letI : SMul A (coordinate (O := O) l) := Algebra.toSMul
    letI : SMul O (coordinate (O := O) l) := Algebra.toSMul
    letI : Module A (coordinate (O := O) l) := Algebra.toModule
    letI : Module O (coordinate (O := O) l) := Algebra.toModule
    letI : IsScalarTower A O (coordinate (O := O) l) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra A (coordinate (O := E) l) :=
      ((algebraMap E (coordinate (O := E) l)).comp (algebraMap A E)).toAlgebra
    letI : SMul A (coordinate (O := E) l) := Algebra.toSMul
    letI : SMul E (coordinate (O := E) l) := Algebra.toSMul
    letI : Module A (coordinate (O := E) l) := Algebra.toModule
    letI : Module E (coordinate (O := E) l) := Algebra.toModule
    letI : IsScalarTower A E (coordinate (O := E) l) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    PolynomialCyclicSplit.scalarMap l ρ.toRingHom
      (AffineEtaleReduction.coordinates R
        (IntegralCyclicScheme.points (A := A) R O (coordinate (O := O) l)
          (morphism R O l a ha hu g hg)) r) =
      AffineEtaleReduction.coordinates R
        (IntegralCyclicScheme.points (A := A) R E (coordinate (O := E) l)
          (morphism R E l (ρ a) (by rw [← map_pow, ha, map_one])
            (fun i j hij => by simpa only [map_sub, map_pow] using (hu i j hij).map ρ)
            (AffineEtaleReduction.pointsMap R ρ g) hρ)) r := by
  letI : Algebra A (coordinate (O := O) l) :=
    ((algebraMap O (coordinate (O := O) l)).comp (algebraMap A O)).toAlgebra
  letI : SMul A (coordinate (O := O) l) := Algebra.toSMul
  letI : SMul O (coordinate (O := O) l) := Algebra.toSMul
  letI : Module A (coordinate (O := O) l) := Algebra.toModule
  letI : Module O (coordinate (O := O) l) := Algebra.toModule
  letI : IsScalarTower A O (coordinate (O := O) l) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (coordinate (O := E) l) :=
    ((algebraMap E (coordinate (O := E) l)).comp (algebraMap A E)).toAlgebra
  letI : SMul A (coordinate (O := E) l) := Algebra.toSMul
  letI : SMul E (coordinate (O := E) l) := Algebra.toSMul
  letI : Module A (coordinate (O := E) l) := Algebra.toModule
  letI : Module E (coordinate (O := E) l) := Algebra.toModule
  letI : IsScalarTower A E (coordinate (O := E) l) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let haE : (ρ a) ^ l = 1 := by rw [← map_pow, ha, map_one]
  let huE : ∀ i j : Fin l, i ≠ j → IsUnit ((ρ a) ^ (i : ℕ) - (ρ a) ^ (j : ℕ)) :=
    fun i j hij => by simpa only [map_sub, map_pow] using (hu i j hij).map ρ
  apply (labelledSplitting l (ρ a) haE huE).injective
  funext c
  rcases c with ⟨c⟩
  have hL := morphism_coordinates_label R O l a ha hu g hg r c
  have hR := morphism_coordinates_label R E l (ρ a) haE huE
    (AffineEtaleReduction.pointsMap R ρ g) hρ r c
  have hs := labelledSplitting_scalar l a ha hu ρ.toRingHom
    (AffineEtaleReduction.coordinates R
      (IntegralCyclicScheme.points (A := A) R O (coordinate (O := O) l)
        (morphism R O l a ha hu g hg)) r) ⟨c⟩
  have hn := congrArg (fun p => AffineEtaleReduction.coordinates R p r)
    (CyclicPoint.hom_natural l g hg (AffineEtaleReduction.pointsMap R ρ) hρ c)
  have hn' : ρ (AffineEtaleReduction.coordinates R (CyclicPoint.hom l g hg c) r) =
      AffineEtaleReduction.coordinates R
        (CyclicPoint.hom l (AffineEtaleReduction.pointsMap R ρ g) hρ c) r := by
    simpa only [AffineEtaleReduction.pointsMap, MonoidHom.coe_mk, OneHom.coe_mk,
      AffineEtaleReduction.coordinates_comp, AlgHom.comp_apply] using hn.symm
  exact hs.symm.trans ((congrArg ρ hL).trans (hn'.trans hR.symm))

end LocalDensityMass.IntegralMuScheme
