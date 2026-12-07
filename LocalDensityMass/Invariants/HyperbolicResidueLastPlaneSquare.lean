import LocalDensityMass.Invariants.HyperbolicResidueArrowPullback

/-! The ordered last-plane square on the residue objects. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice AffineEtaleReduction

private theorem residueSquareThroughIsos
    {C : Type*} [Category C] {X Y Z W X' Y' Z' W' : C}
    (I : X ≅ X') (H : Y ≅ Y') (P : Z ≅ Z') (N : W ≅ W')
    (a : X ⟶ Y) (b : Y ⟶ W) (c : X ⟶ Z) (d : Z ⟶ W)
    (h : a ≫ b = c ≫ d) :
    (I.inv ≫ a ≫ H.hom) ≫ (H.inv ≫ b ≫ N.hom) =
      (I.inv ≫ c ≫ P.hom) ≫ (P.inv ≫ d ≫ N.hom) := by
  calc
    _ = I.inv ≫ (a ≫ b) ≫ N.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = I.inv ≫ (c ≫ d) ≫ N.hom :=
      congrArg (fun g : X ⟶ W => I.inv ≫ g ≫ N.hom) h
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem residueSquareOfPullback
    {C E : Type*} [Category C] [Category E] (G : C ⥤ E)
    {X Y Z W : C} {X' Y' Z' W' : E}
    (I : G.obj X ≅ X') (H : G.obj Y ≅ Y') (P : G.obj Z ≅ Z') (N : G.obj W ≅ W')
    (a : X ⟶ Y) (b : Y ⟶ W) (c : X ⟶ Z) (d : Z ⟶ W)
    (flat : X' ⟶ Y') (transport : Y' ⟶ W') (prefixArrow : X' ⟶ Z') (last : Z' ⟶ W')
    (hFlat : flat = I.inv ≫ G.map a ≫ H.hom)
    (hTransport : transport = H.inv ≫ G.map b ≫ N.hom)
    (hPrefix : prefixArrow = I.inv ≫ G.map c ≫ P.hom)
    (hLast : last = P.inv ≫ G.map d ≫ N.hom)
    (h : a ≫ b = c ≫ d) : flat ≫ transport = prefixArrow ≫ last := by
  have hm := congrArg (fun g : X ⟶ W => G.map g) h
  rw [Functor.map_comp, Functor.map_comp] at hm
  rw [hFlat, hTransport, hPrefix, hLast]
  exact residueSquareThroughIsos I H P N (G.map a) (G.map b) (G.map c) (G.map d) hm

universe u

variable {A F κ : Type u} [commRingA : CommRing A] [domainA : IsDomain A]
  [dvrA : IsDiscreteValuationRing A] [completeA : IsAdicComplete (maximalIdeal A) A]
  [charZeroA : CharZero A] [fieldF : Field F] [algebraAF : Algebra A F]
  [fractionF : IsFractionRing A F] [fieldκ : Field κ] [finiteκ : Fintype κ] [charTwoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin (k + 1) → ℕ)

local notation "Stage(" K ", " j ")" =>
  affine (A := A) (GroupAlgebra.carrier (BasedLattice.geometricDilatationStage K D j))
local notation "Res(" K ", " j ")" => BasedLattice.componentResidueObject K D j
local notation "Bound(" K ", " j ")" => BasedLattice.geometricDilatationStage_identityDefect K D 0 ≤ j
local notation "Reduction" => Spec.map (CommRingCat.ofHom D.reduction)
local notation "Pfx" => multiHyperbolicSum D L (Fin.init t)
local notation "last" => (fun _ : Fin 1 => t (Fin.last k))
local notation "LFlat" => multiHyperbolicSum D L t
local notation "LNested" => multiHyperbolicSum D Pfx last
local notation "eLast" => hyperbolicLastPlaneIsometry D L t

set_option maxHeartbeats 1100000 in
/-- Base-changing the stage square yields the ordered ambient residue square. -/
theorem hyperbolicLastPlane_residueSquare (i p f j : ℕ)
    (hi : Bound(L, i)) (hp : Bound(Pfx, p)) (hf : Bound(LFlat, f)) (hj : Bound(LNested, j)) :
    let flat : Res(L, i) ⟶ Res(LFlat, f) := hyperbolicFamily_residueExtension D L t i f hi
    let transport : Res(LFlat, f) ≅ Res(LNested, j) :=
      integralIsometry_residueIso (M := LNested) D LFlat eLast f j hf hj
    let prefixMap : Res(L, i) ⟶ Res(Pfx, p) :=
      hyperbolicFamily_residueExtension D L (Fin.init t) i p hi
    let lastMap : Res(Pfx, p) ⟶ Res(LNested, j) :=
      (Pfx).hyperbolicResidueExtension D (t (Fin.last k)) p j hp
    flat ≫ transport.hom = prefixMap ≫ lastMap := by
  intro flat transport prefixMap lastMap
  -- Bind the integral equality before comparing the four residue morphisms.
  let hStage := @hyperbolicLastPlane_stageSquare_arrows A F κ
    commRingA domainA dvrA completeA charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ
    n k D L t i p f j hi hp hf
  let Fκ : Over (Spec (CommRingCat.of A)) ⥤ Over (Spec (CommRingCat.of κ)) :=
    Over.pullback Reduction
  let a : Stage(L, i) ⟶ Stage(LFlat, f) := L.hyperbolicModelExtension D t i f hi
  let b : Stage(LFlat, f) ⟶ Stage(LNested, j) :=
    integralIsometry_stageHom (M := LNested) D LFlat eLast f j hf
  let c : Stage(L, i) ⟶ Stage(Pfx, p) :=
    L.hyperbolicModelExtension D (Fin.init t) i p hi
  let d : Stage(Pfx, p) ⟶ Stage(LNested, j) :=
    (Pfx).hyperbolicModelExtension D last p j hp
  let I : Fκ.obj (Stage(L, i)) ≅ Res(L, i) := L.componentResidueGroupIso D i
  let P : Fκ.obj (Stage(Pfx, p)) ≅ Res(Pfx, p) := (Pfx).componentResidueGroupIso D p
  let H : Fκ.obj (Stage(LFlat, f)) ≅ Res(LFlat, f) := (LFlat).componentResidueGroupIso D f
  let N : Fκ.obj (Stage(LNested, j)) ≅ Res(LNested, j) :=
    (LNested).componentResidueGroupIso D j
  have hFlat : flat = I.inv ≫ Fκ.map a ≫ H.hom :=
    hyperbolicFamily_residueExtension_eq_pullback (A := A) (F := F) (κ := κ) D L t i f hi
  let hTransport := @integralIsometry_residueIso_hom A F κ
    commRingA domainA dvrA completeA charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ
    (n + 2 * (k + 1)) ((n + 2 * k) + 2 * 1) D LFlat LNested eLast f j hf hj
  let hPrefix := @hyperbolicFamily_residueExtension_eq_pullback A F κ
    commRingA domainA dvrA completeA charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ
    n D L k (Fin.init t) i p hi
  let hLast := @hyperbolicResidueExtension_eq_pullback A F κ
    commRingA domainA dvrA completeA charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ
    (n + 2 * k) D Pfx (t (Fin.last k)) p j hp
  with_reducible
    refine @residueSquareOfPullback
      (Over (Spec (CommRingCat.of A))) (Over (Spec (CommRingCat.of κ))) _ _ Fκ
      (Stage(L, i)) (Stage(LFlat, f)) (Stage(Pfx, p)) (Stage(LNested, j))
      (Res(L, i)) (Res(LFlat, f)) (Res(Pfx, p)) (Res(LNested, j))
      I H P N a b c d flat transport.hom prefixMap lastMap ?_ ?_ ?_ ?_ ?_
  · with_reducible exact hFlat
  · with_reducible exact hTransport
  · with_reducible exact hPrefix
  · with_reducible exact hLast
  · with_reducible exact hStage

end LocalDensityMass.Manuscript.Section07
