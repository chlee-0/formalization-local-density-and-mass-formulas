import LocalDensityMass.Invariants.HyperbolicResidueArrowPullback

/-! The empty ordered hyperbolic extension on the point, model and residue objects. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Matrix CategoryTheory.MonObj

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice NaiveOrthogonal AffineEtaleReduction

universe u

attribute [local instance] Over.cartesianMonoidalCategory

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

private theorem compareResiduePullbacks
    {C E : Type*} [Category C] [Category E] (G : C ⥤ E)
    {X Y : C} {X' Y' : E}
    (I : G.obj X ≅ X') (J : G.obj Y ≅ Y') (a b : X ⟶ Y) (f g : X' ⟶ Y')
    (hf : f = I.inv ≫ G.map a ≫ J.hom) (hg : g = I.inv ≫ G.map b ≫ J.hom)
    (h : b = a) : f = g :=
  hf.trans ((congrArg (fun v : X ⟶ Y => I.inv ≫ G.map v ≫ J.hom) h.symm).trans hg.symm)

variable {A F κ : Type u} [commRingA : CommRing A] [domainA : IsDomain A]
  [dvrA : IsDiscreteValuationRing A] [completeA : IsAdicComplete (maximalIdeal A) A]
  [charZeroA : CharZero A] [fieldF : Field F] [algebraAF : Algebra A F]
  [fractionF : IsFractionRing A F] [fieldκ : Field κ] [finiteκ : Fintype κ]
  [charTwoκ : CharP κ 2] {n : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n)

local notation "Stage(" K ", " i ")" => affine (A := A) (GroupAlgebra.carrier (BasedLattice.geometricDilatationStage K D i))
local notation "Bound(" K ", " i ")" => BasedLattice.geometricDilatationStage_identityDefect K D 0 ≤ i
local notation "Res(" K ", " i ")" => BasedLattice.componentResidueObject K D i
local notation "Reduction" => Spec.map (CommRingCat.ofHom D.reduction)

section Empty

variable (t : Fin 0 → ℕ)

local notation "EmptySum" => multiHyperbolicSum D L t
local notation "emptyIso" => QuadraticMap.IsometryEquiv.symm (hyperbolicEmptyIsometry D L t)

private theorem twistCoordinates_empty {T : Type u} [CommRing T]
    (x : Fin n → T) (y : Fin 0 → Fin 2 → T) : twistCoordinates (x, y) = x := by
  have h (z : Fin n → T) : ((twistCoordinates (k := 0)).symm z).1 = z := by
    funext j
    rfl
  rw [← h (twistCoordinates (x, y)), LinearEquiv.symm_apply_apply]

private theorem emptyMatrix {T : Type u} [CommRing T] (P : Matrix (Fin n) (Fin n) T) :
    hyperbolicMatrixExtension (k := 0) P = P := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  change (hyperbolicMatrixExtension (k := 0) P).mulVec x = P.mulVec x
  simpa only [twistCoordinates_empty] using
    (hyperbolicMatrixExtension_coordinates (k := 0) P x (0 : Fin 0 → Fin 2 → T))

/-- The empty extension and the inverse integral isometry have both arrays equal. -/
theorem hyperbolicEmpty_naivePoint {T : Type u} [CommRing T] [Algebra A T]
    (p : Point L.gram T) :
    L.hyperbolicNaivePoint D t p = integralIsometry_naivePoint (emptyIso) p := by
  have hlin : (emptyIso).toLinearEquiv = LinearEquiv.refl A (Fin n → A) := by
    apply LinearEquiv.ext
    intro x
    change twistCoordinates (k := 0) (x, _) = x
    exact twistCoordinates_empty _ _
  let c := (emptyIso).toLinearEquiv.toLinearMap.toMatrix'.map (algebraMap A T)
  let b := (emptyIso).toLinearEquiv.symm.toLinearMap.toMatrix'.map (algebraMap A T)
  have hc : c = 1 := by
    dsimp only [c]
    rw [hlin, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hb : b = 1 := by
    dsimp only [b]
    rw [hlin, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  apply Point.ext
  · change hyperbolicMatrixExtension (k := 0) p.matrix = c * p.matrix * b
    rw [emptyMatrix, hc, hb, Matrix.one_mul, Matrix.mul_one]
  · change hyperbolicMatrixExtension (k := 0) p.inverse = c * p.inverse * b
    rw [emptyMatrix, hc, hb, Matrix.one_mul, Matrix.mul_one]

/-- The naive scheme extension for the empty family is integral transport. -/
theorem hyperbolicEmpty_naiveHom :
    L.hyperbolicNaiveExtension D t = integralIsometry_naiveHom (emptyIso) := by
  let X := Over.mk (projection L.gram)
  letI : GrpObj X := groupObject L.gram
  letI : GrpObj (Over.mk (projection (EmptySum).gram)) := groupObject (EmptySum).gram
  apply (schemePointsMulEquiv (EmptySum).gram X).injective
  rw [← Category.id_comp (integralIsometry_naiveHom (emptyIso)), integralIsometry_naiveHom_points]
  exact ((schemeRepresented (EmptySum).gram).homEquiv.apply_symm_apply _).trans
    (hyperbolicEmpty_naivePoint D L t _)

set_option maxHeartbeats 1500000 in
/-- The two empty-family integral model arrows have the same naive specialization. -/
private theorem hyperbolicEmpty_stageHom (i j : ℕ) (hi : Bound(L, i)) :
    let e : L.IntegralIsometry EmptySum := emptyIso
    let f : Stage(L, i) ⟶ Stage(EmptySum, j) := L.hyperbolicModelExtension D t i j hi
    let g : Stage(L, i) ⟶ Stage(EmptySum, j) := integralIsometry_stageHom D L e i j hi
    g = f := by
  intro e f g
  apply L.hyperbolicModelExtension_unique D t i j hi
  calc
    _ = L.geometricDilatationSourceComparisonOver D i ≫ integralIsometry_naiveHom e :=
      integralIsometry_stageHom_comparison D L e i j hi
    _ = _ := congrArg (L.geometricDilatationSourceComparisonOver D i ≫ ·)
      (hyperbolicEmpty_naiveHom D L t).symm

set_option maxHeartbeats 1500000 in
/-- The empty extension on the special fibre is the inverse empty-family isometry. -/
theorem hyperbolicEmpty_residueExtension (i j : ℕ) (hi : Bound(L, i)) (hj : Bound(EmptySum, j)) :
    let e : L.IntegralIsometry EmptySum := emptyIso
    let f : Res(L, i) ⟶ Res(EmptySum, j) := hyperbolicFamily_residueExtension D L t i j hi
    let g : Res(L, i) ≅ Res(EmptySum, j) := integralIsometry_residueIso D L e i j hi hj
    f = g.hom := by
  intro e f g
  let R : Over (Spec (CommRingCat.of A)) ⥤ Over (Spec (CommRingCat.of κ)) :=
    Over.pullback Reduction
  let fA : Stage(L, i) ⟶ Stage(EmptySum, j) := L.hyperbolicModelExtension D t i j hi
  let gA : Stage(L, i) ⟶ Stage(EmptySum, j) := integralIsometry_stageHom D L e i j hi
  let I : R.obj (Stage(L, i)) ≅ Res(L, i) := L.componentResidueGroupIso D i
  let J : R.obj (Stage(EmptySum, j)) ≅ Res(EmptySum, j) := (EmptySum).componentResidueGroupIso D j
  let hStage := @hyperbolicEmpty_stageHom A F κ
    commRingA domainA dvrA completeA charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ
    n D L t i j hi
  let hFamily := @hyperbolicFamily_residueExtension_eq_pullback A F κ
    commRingA domainA dvrA completeA charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ
    n D L 0 t i j hi
  let hIso := @integralIsometry_residueIso_hom A F κ
    commRingA domainA dvrA completeA charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ
    n (n + 2 * 0) D L EmptySum e i j hi hj
  with_reducible
    refine @compareResiduePullbacks
      (Over (Spec (CommRingCat.of A))) (Over (Spec (CommRingCat.of κ))) _ _ R
      (Stage(L, i)) (Stage(EmptySum, j)) (Res(L, i)) (Res(EmptySum, j))
      I J fA gA f g.hom ?_ ?_ ?_
  · with_reducible exact hFamily
  · with_reducible exact hIso
  · with_reducible exact hStage

end Empty

end LocalDensityMass.Manuscript.Section07
