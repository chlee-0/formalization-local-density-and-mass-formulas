import LocalDensityMass.Invariants.HyperbolicSchemeTransport
import LocalDensityMass.Geometry.Smoothening.ProductGroupSchemesBasic
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRawFamilyPullback

/-! The naive conjugation and its lifts preserve the group laws. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice NaiveOrthogonal AffineEtaleReduction Matrix

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F : Type u} [CommRing A] [IsDomain A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n m : ℕ}
  {L : BasedLattice A F n} {M : BasedLattice A F m}

local notation "NL" => Over.mk (projection L.gram)
local notation "NM" => Over.mk (projection M.gram)
local instance naiveSourceGroup : GrpObj NL := groupObject L.gram
local instance naiveTargetGroup : GrpObj NM := groupObject M.gram

/-- Integral conjugation is a homomorphism on both matrix arrays over every algebra. -/
def integralIsometry_naivePointHom (e : L.IntegralIsometry M)
    (T : Type u) [CommRing T] [Algebra A T] : Point L.gram T →* Point M.gram T := by
  let f := e.toLinearEquiv
  let c := f.toLinearMap.toMatrix'.map (algebraMap A T)
  let b := f.symm.toLinearMap.toMatrix'.map (algebraMap A T)
  have hcancel {i j : ℕ} (g : (Fin i → A) ≃ₗ[A] (Fin j → A)) :
      g.toLinearMap.toMatrix'.map (algebraMap A T) *
        g.symm.toLinearMap.toMatrix'.map (algebraMap A T) = 1 := by
    have h : g.toLinearMap.comp g.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact g.apply_symm_apply x
    rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp, h, LinearMap.toMatrix'_id]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hcb : c * b = 1 := hcancel f
  have hbc : b * c = 1 := by simpa only [LinearEquiv.symm_symm] using hcancel f.symm
  have hmul (x y : Matrix (Fin n) (Fin n) T) :
      c * (x * y) * b = (c * x * b) * (c * y * b) := by
    calc
      _ = c * (x * (1 * y)) * b := by rw [Matrix.one_mul]
      _ = _ := by rw [← hbc]; simp only [Matrix.mul_assoc]
  refine { toFun := integralIsometry_naivePoint e, map_one' := ?_, map_mul' := ?_ }
  · apply Point.ext <;> change c * (1 : Matrix (Fin n) (Fin n) T) * b = 1 <;>
      rw [Matrix.mul_one, hcb]
  · intro x y
    apply Point.ext
    · exact hmul x.matrix y.matrix
    · exact hmul y.inverse x.inverse

/-- On every scheme test, postcomposition is the same whole conjugation over global sections. -/
theorem integralIsometry_naiveHom_points (e : L.IntegralIsometry M)
    (X : Over (Base (A := A))) (p : X ⟶ NL) :
    schemePointsMulEquiv M.gram X (p ≫ integralIsometry_naiveHom e) =
      integralIsometry_naivePointHom e (globalRing X) (schemePointsMulEquiv L.gram X p) := by
  let coord := integralIsometry_naiveCoordinates e
  have hcoord : overHomEquiv M.gram X (p ≫ integralIsometry_naiveHom e) =
      (overHomEquiv L.gram X p).comp coord := by
    have h := globalHomEquiv_spec_comp X.left
      (CommRingCat.of (Ring M.gram)) (CommRingCat.of (Ring L.gram))
      p.left (CommRingCat.ofHom coord.toRingHom)
    apply AlgHom.ext
    intro r
    exact congrArg (fun φ : CommRingCat.of (Ring M.gram) ⟶ globalRing X => φ r) h
  change represented M.gram (overHomEquiv M.gram X (p ≫ integralIsometry_naiveHom e)) =
    integralIsometry_naivePoint e (represented L.gram (overHomEquiv L.gram X p))
  rw [hcoord]
  exact integralIsometry_naiveCoordinates_represented e _

/-- Conjugation of the whole naive scheme is a group morphism. -/
theorem integralIsometry_naiveHom_isMonHom (e : L.IntegralIsometry M) :
    IsMonHom (integralIsometry_naiveHom e) := by
  apply ProductGroup.isMonHom_of_points
  · intro X
    apply (schemePointsMulEquiv M.gram X).injective
    rw [integralIsometry_naiveHom_points, map_one, map_one, map_one]
  · intro X p q
    apply (schemePointsMulEquiv M.gram X).injective
    simp only [integralIsometry_naiveHom_points, map_mul]

variable {κ : Type u} [IsDiscreteValuationRing A] [Field κ] [Fintype κ] [CharP κ 2]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (D : DyadicBase A κ)
  (L : BasedLattice A F n)

local notation "Stage(" K ", " j ")" => affine (A := A) (GroupAlgebra.carrier (BasedLattice.geometricDilatationStage K D j))
local notation "Compare(" K ", " j ")" => BasedLattice.geometricDilatationSourceComparisonOver K D j
local notation "Bound(" K ", " j ")" => BasedLattice.geometricDilatationStage_identityDefect K D 0 ≤ j
local instance stageSourceGroup (i : ℕ) : GrpObj (Stage(L, i)) :=
  (L.geometricDilatationStage D i).group
local instance stageTargetGroup (j : ℕ) : GrpObj (Stage(M, j)) :=
  (M.geometricDilatationStage D j).group

set_option maxHeartbeats 600000 in
/-- The smooth-stage lift preserves the group laws. -/
theorem integralIsometry_stageHom_isMonHom (e : L.IntegralIsometry M)
    (i j : ℕ) (hi : Bound(L, i)) :
    IsMonHom (integralIsometry_stageHom D L e i j hi) := by
  let h := integralIsometry_stageHom D L e i j hi
  let : Smooth (Stage(L, i)).hom := (L.geometricDilatationStage_terminalSmooth D i hi).2.2
  let := L.geometricDilatationSourceComparison_isMonHom D i
  let := M.geometricDilatationSourceComparison_isMonHom D j
  let := integralIsometry_naiveHom_isMonHom e
  have hm (X : Over (Base (A := A))) [Smooth X.hom] (x y : X ⟶ Stage(L, i)) :
      (x * y) ≫ h = (x ≫ h) * (y ≫ h) := by
    apply (M.geometricDilatationSource_smoothSchemeHomEquiv D j X).injective
    change ((x * y) ≫ h) ≫ Compare(M, j) = ((x ≫ h) * (y ≫ h)) ≫ Compare(M, j)
    simp only [h, Category.assoc, integralIsometry_stageHom_comparison, MonObj.mul_comp]
  constructor
  · let : Smooth (𝟙_ (Over (Base (A := A)))).hom := by
      change Smooth (𝟙 (Base (A := A)))
      infer_instance
    apply (M.geometricDilatationSource_smoothSchemeHomEquiv D j (𝟙_ _)).injective
    change (η[Stage(L, i)] ≫ h) ≫ Compare(M, j) = η[Stage(M, j)] ≫ Compare(M, j)
    rw [Category.assoc, show h ≫ Compare(M, j) = Compare(L, i) ≫ integralIsometry_naiveHom e
      from integralIsometry_stageHom_comparison D L e i j hi]
    simp only [← Category.assoc, IsMonHom.one_hom]
  · let : Smooth (Stage(L, i) ⊗ Stage(L, i)).hom := by
      change Smooth (pullback.fst (Stage(L, i)).hom (Stage(L, i)).hom ≫ (Stage(L, i)).hom)
      infer_instance
    have hl : CartesianMonoidalCategory.lift (fst (Stage(L, i)) (Stage(L, i)) ≫ h)
        (snd (Stage(L, i)) (Stage(L, i)) ≫ h) = h ⊗ₘ h := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp, hl] using
      hm (Stage(L, i) ⊗ Stage(L, i)) (fst _ _) (snd _ _)

local notation "Reduction" => Spec.map (CommRingCat.ofHom D.reduction)

/-- The special-fibre isomorphism on the two literal residue schemes. -/
def integralIsometry_residueIso (e : L.IntegralIsometry M)
    (i j : ℕ) (hi : Bound(L, i)) (hj : Bound(M, j)) :
    L.componentResidueObject D i ≅ M.componentResidueObject D j :=
  (L.componentResidueGroupIso D i).symm ≪≫
    ((Over.pullback Reduction).mapIso (integralIsometry_stageIso D L e i j hi hj) ≪≫
      (M.componentResidueGroupIso D j))

set_option maxHeartbeats 600000 in
/-- The special-fibre transport respects the residue group structures. -/
theorem integralIsometry_residueIso_isMonHom (e : L.IntegralIsometry M)
    (i j : ℕ) (hi : Bound(L, i)) (hj : Bound(M, j)) :
    letI := L.componentResidueGroupObject D i
    letI := M.componentResidueGroupObject D j
    IsMonHom (integralIsometry_residueIso D L e i j hi hj).hom := by
  let : GrpObj (L.componentResiduePullback D i) :=
    Functor.grpObjObj (F := Over.pullback Reduction)
  let : GrpObj (M.componentResiduePullback D j) :=
    Functor.grpObjObj (F := Over.pullback Reduction)
  let := L.componentResidueGroupObject D i
  let := M.componentResidueGroupObject D j
  let := integralIsometry_stageHom_isMonHom D L e i j hi
  let : IsMonHom ((Over.pullback Reduction).map (integralIsometry_stageHom D L e i j hi)) :=
    Functor.map.instIsMonHom (F := Over.pullback Reduction) _ _ _
  let : IsMonHom (L.componentResidueGroupIso D i).hom :=
    CategoryTheory.isMonHom_ofIso _
  let : IsMonHom (L.componentResidueGroupIso D i).inv :=
    CategoryTheory.instIsMonHomInvOfHom _
  let : IsMonHom (M.componentResidueGroupIso D j).hom :=
    CategoryTheory.isMonHom_ofIso _
  change IsMonHom ((L.componentResidueGroupIso D i).inv ≫
    (Over.pullback Reduction).map (integralIsometry_stageHom D L e i j hi) ≫
    (M.componentResidueGroupIso D j).hom)
  infer_instance

set_option maxHeartbeats 600000 in
/-- Specialization of conjugation commutes with the stage projections. -/
theorem integralIsometry_residueIso_stage (e : L.IntegralIsometry M)
    (i j : ℕ) (hi : Bound(L, i)) (hj : Bound(M, j)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    let R := (L.geometricDilatationStage D i).carrier
    let S := (M.geometricDilatationStage D j).carrier
    (integralIsometry_residueIso D L e i j hi hj).hom.left ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : S →ₐ[A] κ ⊗[A] S).toRingHom) =
    Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : R →ₐ[A] κ ⊗[A] R).toRingHom) ≫
      (integralIsometry_stageHom D L e i j hi).left := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let R := (L.geometricDilatationStage D i).carrier
  let S := (M.geometricDilatationStage D j).carrier
  let r := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : R →ₐ[A] κ ⊗[A] R).toRingHom)
  let s := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : S →ₐ[A] κ ⊗[A] S).toRingHom)
  let isoL := (Over.forget (Spec (CommRingCat.of κ))).mapIso
    (L.componentResidueGroupIso D i)
  let isoM := (Over.forget (Spec (CommRingCat.of κ))).mapIso
    (M.componentResidueGroupIso D j)
  let h := integralIsometry_stageHom D L e i j hi
  change (isoL.inv ≫ ((Over.pullback Reduction).map h).left ≫ isoM.hom) ≫ s = r ≫ h.left
  have hM : isoM.inv ≫ pullback.fst (Stage(M, j)).hom Reduction = s :=
    M.componentResidueGroupIso_inv_stage D j
  have hL : isoL.inv ≫ pullback.fst (Stage(L, i)).hom Reduction = r :=
    L.componentResidueGroupIso_inv_stage D i
  have hfst : ((Over.pullback Reduction).map h).left ≫
      pullback.fst (Stage(M, j)).hom Reduction =
        pullback.fst (Stage(L, i)).hom Reduction ≫ h.left := by
    exact pullback.lift_fst _ _ _
  simp only [← hM, ← hL, Category.assoc, Iso.hom_inv_id_assoc, hfst] <;>
    exact (Category.assoc _ _ _).symm

end LocalDensityMass.Manuscript.Section07
