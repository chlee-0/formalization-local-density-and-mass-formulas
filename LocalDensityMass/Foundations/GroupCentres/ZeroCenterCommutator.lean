import LocalDensityMass.Foundations.GroupCentres.GeometricCenterFactor
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConnectedZeroDimensionalMap
import Mathlib.GroupTheory.Nilpotent

/-! The finite whole-centre argument uses families and upper central series. No reduced-centre or family-constancy certificate. -/
noncomputable section
open commutatorElement
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ZeroCenterCommutator
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory

/-- Unit preservation and whole coordinate constancy determine the entire map.
The family need not preserve multiplication, and the target retains nilpotents. -/
theorem unit_anchored_eq_one {k : Type u} [Field k]
    (G Z : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [GrpObj Z]
    [IsAffine G.left] [IsAffine Z.left] [LocallyOfFiniteType Z.hom]
    [IsReduced G.left] [ConnectedSpace G.left]
    (hd : topologicalKrullDim Z.left = 0) (f : G ⟶ Z)
    (hu : η[G] ≫ f = η[Z]) : f = 1 := by
  have hf := ConnectedZeroDimensionalMap.coordinate_factor G Z hd f
  rw [GroupCommutatorFamily.counit_of_unit G f hu] at hf
  let cZ : CommRingCat.of (NaiveOrthogonal.globalRing Z) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (GroupGammaUnitFibre.counit Z).toRingHom
  let sG : CommRingCat.of k ⟶ CommRingCat.of (NaiveOrthogonal.globalRing G) :=
    CommRingCat.ofHom (algebraMap k (NaiveOrthogonal.globalRing G))
  have hg : f.left.appTop = cZ ≫ sG := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact DFunLike.congr_fun hf r
  apply Over.OverMorphism.ext
  change f.left = G.hom ≫ η[Z].left
  apply (cancel_mono Z.left.isoSpec.hom).mp
  rw [← Scheme.isoSpec_hom_naturality f.left,hg,Spec.map_comp,← Category.assoc]
  rw [show G.left.isoSpec.hom ≫ Spec.map sG = G.hom from
    ComponentAffine.globalIso_structure G]
  rw [show Spec.map cZ = η[Z].left ≫ Z.left.isoSpec.hom from
    GroupGammaUnitFibre.counit_spec Z,Category.assoc]

/-- The affine base test is the terminal base scheme. -/
def affineUnitIso (k : Type u) [Field k] :
    affine (A := k) k ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap k k))
    rw [Category.id_comp]
    exact (Spec.map_id _).symm)

/-- Both precomposition inverses compare terminal and affine field points. -/
def unitPoints {k : Type u} [Field k]
    (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] :
    (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) ≃* (affine (A := k) k ⟶ G) where
  toFun a := (affineUnitIso k).hom ≫ a
  invFun p := (affineUnitIso k).inv ≫ p
  left_inv a := by simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  right_inv p := by simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  map_mul' a b := MonObj.comp_mul _ _ _

theorem unitPoints_constant {k : Type u} [Field k]
    (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) :
    unitPoints G a = GroupCommutatorFamily.constant G a (affine (A := k) k) := by
  change (affineUnitIso k).hom ≫ a = toUnit _ ≫ a
  congr 1
  exact Subsingleton.elim _ _

/-- Upper-series stabilization propagates from the second step to every step. -/
theorem upperCentralSeries_le_first {H : Type u} [Group H]
    (h : Subgroup.upperCentralSeries H 2 ≤ Subgroup.upperCentralSeries H 1) (n : ℕ) :
    Subgroup.upperCentralSeries H n ≤ Subgroup.upperCentralSeries H 1 := by
  induction n with
  | zero => rw [Subgroup.upperCentralSeries_zero]; exact bot_le
  | succ n ih =>
    intro x hx
    apply h
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    exact ih (Subgroup.mem_upperCentralSeries_succ_iff.mp hx y)

theorem first_eq_top_of_second_le_first {H : Type u} [Group H]
    (h : Subgroup.upperCentralSeries H 2 ≤ Subgroup.upperCentralSeries H 1)
    (N : ℕ) (hN : Subgroup.upperCentralSeries H N = ⊤) :
    Subgroup.upperCentralSeries H 1 = ⊤ := by
  apply top_unique
  rw [← hN]
  exact upperCentralSeries_le_first h N

variable {k : Type u} [Field k] [IsAlgClosed k]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  [Algebra.FiniteType k R] [IsReduced R] [ConnectedSpace (PrimeSpectrum R)]
local instance ownZeroCentreGroup : GrpObj (AffineGroupCenter.object (k := k) R) :=
  AffineGroupCenter.groupObject R
local instance ownZeroCentreFinite : LocallyOfFiniteType (AffineGroupCenter.object (k := k) R).hom := by
  letI : Algebra.FiniteType k (AffineGroupCenter.Ring (k := k) R) := inferInstance
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance
local instance ownZeroSourceAffine : IsAffine (affine (A := k) R).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
local instance ownZeroSourceReduced : IsReduced (affine (A := k) R).left :=
  inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
local instance ownZeroSourceConnected : ConnectedSpace (affine (A := k) R).left :=
  inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
local instance ownZeroTargetAffine : IsAffine (AffineGroupCenter.object (k := k) R).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (AffineGroupCenter.Ring (k := k) R))))

/-- The whole-centre factor is the unit map in the dimension-zero case. -/
theorem familyFactor_eq_one (hd : topologicalKrullDim (AffineGroupCenter.object (k := k) R).left = 0)
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R)
    (h : ∀ (p q : affine (A := k) k ⟶ affine (A := k) R),
      Commute ⁅p,GroupCommutatorFamily.constant (affine (A := k) R) a _⁆ q) :
    GeometricCenterFactor.familyFactor R a h = 1 :=
  unit_anchored_eq_one _ _ hd _ (by
    simpa only [MonObj.one_eq_one] using GeometricCenterFactor.familyFactor_unit R a h)

/-- Equality of the entire commutator family, not only field points. -/
theorem family_eq_one (hd : topologicalKrullDim (AffineGroupCenter.object (k := k) R).left = 0)
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R)
    (h : ∀ (p q : affine (A := k) k ⟶ affine (A := k) R),
      Commute ⁅p,GroupCommutatorFamily.constant (affine (A := k) R) a _⁆ q) :
    GroupCommutatorFamily.family (affine (A := k) R) a = 1 := by
  rw [← GeometricCenterFactor.familyFactor_comp R a h,familyFactor_eq_one R hd a h]
  letI := AffineGroupCenter.inclusion_isMonHom (k := k) R
  exact MonObj.one_comp _

/-- Every receiving scheme sees the unit commutator,including infinitesimals. -/
theorem commutator_eq_one (hd : topologicalKrullDim (AffineGroupCenter.object (k := k) R).left = 0)
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R)
    (h : ∀ (p q : affine (A := k) k ⟶ affine (A := k) R),
      Commute ⁅p,GroupCommutatorFamily.constant (affine (A := k) R) a _⁆ q)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) R) :
    ⁅p,GroupCommutatorFamily.constant (affine (A := k) R) a X⁆ = 1 := by
  rw [← GroupCommutatorFamily.family_point,family_eq_one R hd a h,MonObj.comp_one]

/-- Membership in the second upper centre supplies the geometric
second-centrality input. The parameter remains a true closure-field point. -/
theorem second_upper_le_first
    (hd : topologicalKrullDim (AffineGroupCenter.object (k := k) R).left = 0) :
    Subgroup.upperCentralSeries (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R) 2 ≤
      Subgroup.upperCentralSeries (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R) 1 := by
  intro a ha
  let e := unitPoints (affine (A := k) R)
  have h (p q : affine (A := k) k ⟶ affine (A := k) R) :
      Commute ⁅p,GroupCommutatorFamily.constant (affine (A := k) R) a _⁆ q := by
    have hz := Subgroup.mem_upperCentralSeries_succ_iff.mp ha (e.symm p)
    rw [Subgroup.upperCentralSeries_one] at hz
    have hi := (Subgroup.center _).inv_mem hz
    rw [commutatorElement_inv] at hi
    have hc : Commute ⁅e.symm p,a⁆ (e.symm q) := (Subgroup.mem_center_iff.mp hi (e.symm q)).symm
    have he := congrArg e hc.eq
    simp only [map_mul,map_commutatorElement,MulEquiv.apply_symm_apply] at he
    have hea : e a = GroupCommutatorFamily.constant (affine (A := k) R) a _ :=
      unitPoints_constant _ a
    rw [hea] at he
    exact he
  rw [Subgroup.upperCentralSeries_one,Subgroup.mem_center_iff]
  intro p
  exact commutatorElement_eq_one_iff_mul_comm.mp
    (commutator_eq_one R hd a h _ p)

/-- Stabilization and a finite upper-series bound make every
geometric point commute. This alone is not promoted to a scheme equation. -/
theorem geometric_commute
    (hd : topologicalKrullDim (AffineGroupCenter.object (k := k) R).left = 0)
    (N : ℕ) (hN : Subgroup.upperCentralSeries
      (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R) N = ⊤)
    (p q : affine (A := k) k ⟶ affine (A := k) R) : Commute p q := by
  let e := unitPoints (affine (A := k) R)
  have ht := first_eq_top_of_second_le_first (second_upper_le_first R hd) N hN
  rw [Subgroup.upperCentralSeries_one] at ht
  have hp : e.symm p ∈ Subgroup.center _ := by rw [ht]; exact Subgroup.mem_top _
  have hc : Commute (e.symm p) (e.symm q) := (Subgroup.mem_center_iff.mp hp (e.symm q)).symm
  have he := congrArg e hc.eq
  simp only [map_mul,MulEquiv.apply_symm_apply] at he
  exact he

/-- Whole coordinate detection, not point-group promotion,constructs both
inverse scheme maps to the possibly nonreduced whole centre. -/
def wholeCenterIso
    (hd : topologicalKrullDim (AffineGroupCenter.object (k := k) R).left = 0)
    (N : ℕ) (hN : Subgroup.upperCentralSeries
      (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ affine (A := k) R) N = ⊤) :
    affine (A := k) R ≅ AffineGroupCenter.object (k := k) R := by
  have hc (p q : R →ₐ[k] k) : Commute
      (affineMap (p.comp (AlgHom.id k R))) (affineMap q) := by
    exact geometric_commute R hd N hN (affineMap p) (affineMap q)
  let f := GeometricCenterFactor.factor (AlgHom.id k R) hc
  let i := AffineGroupCenter.inclusion (k := k) R
  have hf : f ≫ i = 𝟙 _ := by
    rw [GeometricCenterFactor.factor_comp]
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  letI := AffineGroupCenter.inclusion_closed (k := k) R
  letI : Mono i := Over.mono_of_mono_left _
  refine ⟨f,i,hf,?_⟩
  apply (cancel_mono i).mp
  rw [Category.assoc,hf,Category.comp_id,Category.id_comp]

end LocalDensityMass.ZeroCenterCommutator
