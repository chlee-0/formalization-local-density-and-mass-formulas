import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionNamedCoordinateEquality

noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open Lean Meta Elab Tactic
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B

/-- Every other full factor is the identity on same reduced parameter fibre. -/
theorem reflectionNamedReducedCoordinates_other (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (j : ℕ) (hj : j ≠ i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D j
    L.reflectionReducedFullCoordinates D i m hm j =
      L.reflectionReducedIdentityCoordinates D i j := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D j
  apply L.reflectionNamedParameter_maps_ext (K := AlgebraicClosure κ) D i
  intro η
  have h := L.reflectionFullCoordinateFieldPoints D i η
  dsimp only [reflectionFullCoordinateFieldComparison] at h
  have hOther := (h m hm).2 j hj
  have hMap := L.reflectionReducedIdentityCoordinates_map
    (T := AlgebraicClosure κ) D i j η
  -- Assemble ordinary equality symmetry/composition with explicit arguments.
  -- The Lean kernel checks the entire generated proof at the type.
  run_tac do
    withMainContext do
      let mut otherData : Option (Expr × Expr) := none
      let mut mapData : Option (Expr × Expr) := none
      for d in ← getLCtx do
        match d.userName.eraseMacroScopes.toString with
        | "hOther" => otherData := some (d.toExpr, d.type)
        | "hMap" => mapData := some (d.toExpr, d.type)
        | _ => pure ()
      let some (ho, ot) := otherData | throwError "missing proved original field equality"
      let some (hm, mt) := mapData | throwError "missing proved whole receiving equality"
      let ot ← whnf ot
      let mt ← whnf mt
      unless ot.isAppOfArity ``Eq 3 && mt.isAppOfArity ``Eq 3 do
        throwError "expected whole coordinate equality statements"
      let os := ot.getAppArgs
      let ms := mt.getAppArgs
      let actual ← instantiateMVars os[0]!
      let mapped ← instantiateMVars ms[0]!
      unless actual == mapped do
        let aa := actual.getAppArgs
        let ma := mapped.getAppArgs
        unless aa.size == 8 && ma.size == 8 do
          throwError "expected original AlgHom carrier arguments"
        for k in [:8] do
          if k != 5 then
            unless aa[k]! == ma[k]! do
              throwError "non-receiving carrier argument differs"
        unless (← isDefEq aa[5]! ma[5]!) do
          throwError "receiving semiring projections are not definitionally equal"
      let ls := ot.getAppFn.constLevels!
      let hs := mkAppN (mkConst ``Eq.symm ls) #[ms[0]!, ms[1]!, ms[2]!, hm]
      let proof := mkAppN (mkConst ``Eq.trans ls) #[os[0]!, os[1]!, os[2]!, ms[1]!, ho, hs]
      (← getMainGoal).assign proof
      replaceMainGoal []


end LocalDensityMass.BasedLattice
