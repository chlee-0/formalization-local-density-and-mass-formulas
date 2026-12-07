import LocalDensityMass.Invariants.HyperbolicResidueSquareArrows

/-! The ordered extension arrows under the residue base change. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice AffineEtaleReduction

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n)

local notation "Stage(" K ", " j ")" =>
  affine (A := A) (GroupAlgebra.carrier (BasedLattice.geometricDilatationStage K D j))
local notation "Res(" K ", " j ")" => BasedLattice.componentResidueObject K D j
local notation "Bound(" K ", " j ")" => BasedLattice.geometricDilatationStage_identityDefect K D 0 ≤ j
local notation "Reduction" => Spec.map (CommRingCat.ofHom D.reduction)
/-- The family residue arrow is the conjugated pullback of its stage
arrow. This applies to the flat family and to the prefix. -/
theorem hyperbolicFamily_residueExtension_eq_pullback {k : ℕ}
    (t : Fin k → ℕ) (i j : ℕ) (hi : Bound(L, i)) :
    let M := multiHyperbolicSum D L t
    let h : Res(L, i) ⟶ Res(M, j) := hyperbolicFamily_residueExtension D L t i j hi
    let a : Stage(L, i) ⟶ Stage(M, j) := L.hyperbolicModelExtension D t i j hi
    h = (L.componentResidueGroupIso D i).inv ≫
      (Over.pullback Reduction).map a ≫ (M.componentResidueGroupIso D j).hom := rfl

/-- The last-plane arrow uses the same comparison on the one-plane
extension. -/
theorem hyperbolicResidueExtension_eq_pullback
    (s i j : ℕ) (hi : Bound(L, i)) :
    let t : Fin 1 → ℕ := fun _ => s
    let M := multiHyperbolicSum D L t
    let h : Res(L, i) ⟶ Res(M, j) := L.hyperbolicResidueExtension D s i j hi
    let a : Stage(L, i) ⟶ Stage(M, j) := L.hyperbolicModelExtension D t i j hi
    h = (L.componentResidueGroupIso D i).inv ≫
      (Over.pullback Reduction).map a ≫ (M.componentResidueGroupIso D j).hom :=
  (hyperbolicFamily_residueExtension_singleton D L s i j hi).trans
    (hyperbolicFamily_residueExtension_eq_pullback D L (fun _ : Fin 1 => s) i j hi)

end LocalDensityMass.Manuscript.Section07
