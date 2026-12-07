import LocalDensityMass.Invariants.HyperbolicResidueEvaluation
import LocalDensityMass.Lattice.HyperbolicIntegralPointExtension
import LocalDensityMass.Foundations.LatticeTheory.EvenIntegralWord

/-! The family extension commutes with reduction of integral points.
This supplies the individual reflection-label comparison in Lemma 7.9. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Matrix
open scoped BigOperators CategoryTheory.Obj CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice AffineEtaleReduction NaiveOrthogonal

universe u

attribute [local instance] Over.cartesianMonoidalCategory

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

variable {A F κ : Type u} [commRingA : CommRing A] [domainA : IsDomain A]
  [dvrA : IsDiscreteValuationRing A] [completeA : IsAdicComplete (maximalIdeal A) A]
  [charZeroA : CharZero A] [fieldF : Field F] [algebraAF : Algebra A F]
  [fractionF : IsFractionRing A F] [fieldκ : Field κ] [finiteκ : Fintype κ]
  [charTwoκ : CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local notation "Bound(" K ", " i ")" =>
  (@BasedLattice.geometricDilatationStage_identityDefect A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D 0 ≤ i)
local notation "Stage(" K ", " i ")" =>
  affine (A := A) (GroupAlgebra.carrier
    (@BasedLattice.geometricDilatationStage A F κ commRingA domainA dvrA
      charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i))
local notation "Res(" K ", " i ")" =>
  (@BasedLattice.componentResidueObject A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i)
local notation "Family(" t ")" =>
  (@multiHyperbolicSum A F κ commRingA domainA dvrA charZeroA fieldF algebraAF fractionF
    fieldκ finiteκ charTwoκ n _ D L t)
local notation "XBase" => Over (NaiveOrthogonal.Base (A := κ))
local notation "Hom(" X ", " Y ")" => (@Quiver.Hom XBase _ X Y)
local notation "FamilyArrow(" t ", " i ", " j ", " hi ")" =>
  (@hyperbolicFamily_residueExtension A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ n D L _ t i j hi)
local notation "ResPoint(" K ", " i ", " g ")" =>
  (@BasedLattice.integralResiduePoint A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i g)
local notation "Reduction" => Spec.map (CommRingCat.ofHom D.reduction)
local notation "X" => affine (A := κ) κ

/-- The integral point, reduced and then projected to the stage,
has the same entire first projection as its integral lift. -/
private theorem integralResidue_firstProjection (i : ℕ) (g : Point L.gram A) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.integralResiduePoint D i g).left ≫
      (L.componentResidueGroupIso D i).inv.left ≫
        pullback.fst (Stage(L, i)).hom Reduction =
      (affineMap (Algebra.ofId A κ) ≫ L.integralIsometryPointHom D i g).left := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D i
  rw [L.componentResidueGroupIso_inv_stage D i,
    L.integralIsometryPointHom_coordinates]
  let R := (L.geometricDilatationStage D i).carrier
  let j : R →ₐ[A] κ ⊗[A] R := Algebra.TensorProduct.includeRight
  let ev := L.smoothResidueEvaluation D i (Algebra.ofId A κ) g
  let p := L.isometryAlgebraMap D i A g
  change Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ Spec.map (CommRingCat.ofHom j.toRingHom) =
    Spec.map (CommRingCat.ofHom (Algebra.ofId A κ).toRingHom) ≫ Spec.map (CommRingCat.ofHom p.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f : R →+* κ => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro r
  exact L.smoothResidueEvaluation_includeRight D i (Algebra.ofId A κ) g r

-- Compare the two pullback projections for the residue schemes.
private theorem residuePointCompare {B K : Scheme.{u}} (d : K ⟶ B)
    {G H : Over B} {R S Y : Over K}
    (e : G ⟶ H) (I : (Over.pullback d).obj G ≅ R)
    (J : (Over.pullback d).obj H ≅ S)
    (p : Y ⟶ R) (q : Y ⟶ S) (x : Y.left ⟶ G.left) (y : Y.left ⟶ H.left)
    (hp : p.left ≫ I.inv.left ≫ pullback.fst G.hom d = x)
    (hq : q.left ≫ J.inv.left ≫ pullback.fst H.hom d = y)
    (hxy : x ≫ e.left = y) :
    p ≫ (I.inv ≫ (Over.pullback d).map e ≫ J.hom) = q := by
  let z := (Over.pullback d).map e
  have hz : z.left ≫ pullback.fst H.hom d = pullback.fst G.hom d ≫ e.left :=
    pullback.lift_fst _ _ _
  apply (cancel_mono J.inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (p.left ≫ I.inv.left ≫ z.left) ≫ pullback.fst H.hom d =
      (q.left ≫ J.inv.left) ≫ pullback.fst H.hom d
    calc
      _ = (p.left ≫ I.inv.left ≫ pullback.fst G.hom d) ≫ e.left := by
        simp only [Category.assoc, hz]
      _ = x ≫ e.left := congrArg (· ≫ e.left) hp
      _ = y := hxy
      _ = _ := by rw [Category.assoc]; exact hq.symm
  · exact (p ≫ I.inv ≫ z).w.trans (q ≫ J.inv).w.symm

section Family

attribute [local irreducible] BasedLattice.componentResidueProjection
  BasedLattice.geometricDilatationStage_identityDefect BasedLattice.multiHyperbolicSum

variable {k : ℕ} (t : Fin k → ℕ) (i j : ℕ)

local notation "M" => Family(t)

set_option diagnostics true in
/-- Reduction of the integral point commutes with the family arrow. -/
theorem orderedFamilyResidue_integralPoint (hi : Bound(L, i)) (g : Point L.gram A) :
    let gM : Point (BasedLattice.gram M) A := L.hyperbolicNaivePoint D t g
    let p : Hom(X, Res(L, i)) := ResPoint(L, i, g)
    let q : Hom(X, Res(M, j)) := ResPoint(M, j, gM)
    let f : Hom(Res(L, i), Res(M, j)) := FamilyArrow(t, i, j, hi)
    p ≫ f = q := by
  intro gM p q f
  letI : Algebra A κ := D.reduction.toAlgebra
  let e : Stage(L, i) ⟶ Stage(M, j) := L.hyperbolicModelExtension D t i j hi
  let I : (Over.pullback Reduction).obj (Stage(L, i)) ≅ Res(L, i) :=
    L.componentResidueGroupIso D i
  let J : (Over.pullback Reduction).obj (Stage(M, j)) ≅ Res(M, j) :=
    (M).componentResidueGroupIso D j
  let a := affineMap (Algebra.ofId A κ)
  let x : (X).left ⟶ (Stage(L, i)).left := (a ≫ L.integralIsometryPointHom D i g).left
  let y : (X).left ⟶ (Stage(M, j)).left :=
    (a ≫ (M).integralIsometryPointHom D j gM).left
  have hp : p.left ≫ I.inv.left ≫ pullback.fst (Stage(L, i)).hom Reduction = x :=
    integralResidue_firstProjection L D i g
  have hq : q.left ≫ J.inv.left ≫ pullback.fst (Stage(M, j)).hom Reduction = y :=
    integralResidue_firstProjection M D j gM
  have he : L.integralIsometryPointHom D i g ≫ e =
      (M).integralIsometryPointHom D j gM :=
    L.hyperbolicModelExtension_integralPoint D t i j hi g
  have hxy : x ≫ e.left = y := by
    change ((a ≫ L.integralIsometryPointHom D i g) ≫ e).left = _
    rw [Category.assoc, he]
  have hf : f = I.inv ≫ (Over.pullback Reduction).map e ≫ J.hom := rfl
  rw [hf]
  exact residuePointCompare Reduction e I J p q x y hp hq hxy

end Family

end LocalDensityMass.Manuscript.Section07
