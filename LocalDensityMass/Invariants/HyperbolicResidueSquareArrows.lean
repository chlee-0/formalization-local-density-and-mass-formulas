import LocalDensityMass.Invariants.HyperbolicResidueEvaluation
import LocalDensityMass.Lattice.HyperbolicResidueExtension

/-! The stage equality and the arrows used in its residue pullback. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice AffineEtaleReduction

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n m k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) {M : BasedLattice A F m}

local notation "Stage(" K ", " j ")" =>
  affine (A := A) (GroupAlgebra.carrier (BasedLattice.geometricDilatationStage K D j))
local notation "Res(" K ", " j ")" => BasedLattice.componentResidueObject K D j
local notation "Bound(" K ", " j ")" => BasedLattice.geometricDilatationStage_identityDefect K D 0 ≤ j
local notation "Reduction" => Spec.map (CommRingCat.ofHom D.reduction)

set_option maxHeartbeats 500000 in
/-- The forward residue transport is the pullback of the stage arrow
between the two residue comparison isomorphisms. -/
theorem integralIsometry_residueIso_hom (e : L.IntegralIsometry M)
    (i j : ℕ) (hi : Bound(L, i)) (hj : Bound(M, j)) :
    let h : Res(L, i) ⟶ Res(M, j) := (integralIsometry_residueIso D L e i j hi hj).hom
    let a : Stage(L, i) ⟶ Stage(M, j) := integralIsometry_stageHom D L e i j hi
    h = (L.componentResidueGroupIso D i).inv ≫
      (Over.pullback Reduction).map a ≫ (M.componentResidueGroupIso D j).hom := rfl

/-- The literal one-plane residue map is the family extension on a singleton. -/
theorem hyperbolicFamily_residueExtension_singleton (s i j : ℕ) (hi : Bound(L, i)) :
    L.hyperbolicResidueExtension D s i j hi =
      hyperbolicFamily_residueExtension D L (fun _ : Fin 1 => s) i j hi := rfl

variable (t : Fin (k + 1) → ℕ)

local notation "Pfx" => multiHyperbolicSum D L (Fin.init t)
local notation "last" => (fun _ : Fin 1 => t (Fin.last k))
local notation "LFlat" => multiHyperbolicSum D L t
local notation "LNested" => multiHyperbolicSum D Pfx last
local notation "eLast" => hyperbolicLastPlaneIsometry D L t

set_option maxHeartbeats 600000 in
/-- The checked stage square names the four arrows used in the residue pullback. -/
theorem hyperbolicLastPlane_stageSquare_arrows (i p f j : ℕ)
    (hi : Bound(L, i)) (hp : Bound(Pfx, p)) (hf : Bound(LFlat, f)) :
    let a : Stage(L, i) ⟶ Stage(LFlat, f) := L.hyperbolicModelExtension D t i f hi
    let b : Stage(LFlat, f) ⟶ Stage(LNested, j) :=
      integralIsometry_stageHom (M := LNested) D LFlat eLast f j hf
    let c : Stage(L, i) ⟶ Stage(Pfx, p) :=
      L.hyperbolicModelExtension D (Fin.init t) i p hi
    let d : Stage(Pfx, p) ⟶ Stage(LNested, j) :=
      (Pfx).hyperbolicModelExtension D last p j hp
    a ≫ b = c ≫ d :=
  hyperbolicLastPlane_stageSquare (A := A) (F := F) (κ := κ) (n := n) (k := k) D L t i p f j hi hp hf

end LocalDensityMass.Manuscript.Section07
