import LocalDensityMass.Foundations.LatticeTheory.ModularPivot
import LocalDensityMass.Foundations.OrthogonalGroups.OrthogonalDecomposition

/-! Finite integral orthogonal modular assembly by strict rank induction.
The pivot and complement are constructed over the DVR.
Equal scales are permitted here; merging and Jordan-rank invariance are separate. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] [IsDiscreteValuationRing A] {n : ℕ}

/-- A finite orthogonal modular assembly. No assembly certificate is an
input to the public existence theorem below. Repeated scales are permitted. -/
structure FiniteModularAssembly (L : BasedLattice A F n) (π : A) where
  index : Type
  [fintype : Fintype index]
  [decidableEq : DecidableEq index]
  rank : index → ℕ
  decomposition : L.BasedOrthogonalDecomposition index rank
  scale : index → ℕ
  modular : ∀ j, (decomposition.block j).IsModular π (scale j)

attribute [instance] FiniteModularAssembly.fintype FiniteModularAssembly.decidableEq

namespace MinimumScalePivot
variable {L : BasedLattice A F n} {π : A} (B : L.MinimumScalePivot π) (hπ : π ≠ 0)

/-- The head inclusion retains the block pairing even when the tail
has rank zero. -/
theorem coordinateSplitting_head_pairing (x y : Fin B.rank → A) :
    L.h (B.coordinateSplitting hπ (x,0)) (B.coordinateSplitting hπ (y,0)) =
      B.block.h x y := by
  have hp := (B.presentation hπ).blockSplitting_pairing B.embedding hπ
    B.scaleDivides B.restriction (x,0) (y,0)
  have hhead (v : Fin B.rank → A) :
      B.coordinateSplitting hπ (v, 0) = B.splitting hπ (v, 0) := by
    change B.splitting hπ (v, (B.complementBasis hπ).equivFun.symm 0) =
      B.splitting hπ (v, 0)
    rw [map_zero]
  rw [hhead x, hhead y]
  change L.h (B.splitting hπ (x, 0)) (B.splitting hπ (y, 0)) =
    B.block.h x y + L.h (0 : Fin n → A) 0 at hp
  rw [map_zero, add_zero] at hp
  exact hp

/-- A rank-zero complement terminates the iteration with one block. -/
def terminalAssembly (hz : Module.finrank A (B.complement hπ) = 0) :
    L.FiniteModularAssembly π := by
  let T := Fin (Module.finrank A (B.complement hπ)) → A
  haveI : Subsingleton T := by dsimp [T]; rw [hz]; infer_instance
  letI : Unique T := { default := 0, uniq := fun _ => Subsingleton.elim _ _ }
  let E : (Unit → Fin B.rank → A) ≃ₗ[A] (Fin n → A) :=
    (LinearEquiv.funUnique Unit A (Fin B.rank → A)).trans
      ((LinearEquiv.prodUnique (R := A) (M := Fin B.rank → A) (M₂ := T)).symm.trans
        (B.coordinateSplitting hπ))
  refine { index := Unit
           rank := fun _ => B.rank
           decomposition := { block := fun _ => B.block
                              assembly := E
                              restriction := ?_
                              orthogonal := ?_ }
           scale := fun _ => B.scale
           modular := fun _ => B.modular }
  · intro j x y
    cases j
    change L.h (B.coordinateSplitting hπ (x,0))
      (B.coordinateSplitting hπ (y,0)) = B.block.h x y
    exact B.coordinateSplitting_head_pairing hπ x y
  · intro j k hjk
    exact (hjk (Subsingleton.elim _ _)).elim

/-- Prepend the pivot to an assembly of its positive-rank complement.
Coordinates and both pairing equations are transported, not assumed. -/
def prependAssembly (hpos : 0 < Module.finrank A (B.complement hπ))
    (J : (B.complementLattice hπ hpos).FiniteModularAssembly π) :
    L.FiniteModularAssembly π := by
  let rank : Option J.index → ℕ := Option.rec B.rank J.rank
  let block : ∀ j, BasedLattice A F (rank j) :=
    Option.rec B.block J.decomposition.block
  let scale : Option J.index → ℕ := Option.rec B.scale J.scale
  let E : ((j : Option J.index) → Fin (rank j) → A) ≃ₗ[A] (Fin n → A) :=
    (LinearEquiv.piOptionEquivProd A).trans
      (((LinearEquiv.refl A (Fin B.rank → A)).prodCongr J.decomposition.assembly).trans
        (B.coordinateSplitting hπ))
  have hn (x : Fin B.rank → A) :
      E (Pi.single none x) = B.coordinateSplitting hπ (x,0) := by
    change B.coordinateSplitting hπ ((Pi.single none x : (j : Option J.index) → Fin (rank j) → A) none,
      J.decomposition.assembly (fun a =>
        (Pi.single none x : (j : Option J.index) → Fin (rank j) → A) (some a))) = _
    apply congrArg (B.coordinateSplitting hπ)
    apply Prod.ext
    · simp
    · have ht : (fun a : J.index =>
          (Pi.single none x : (j : Option J.index) → Fin (rank j) → A) (some a)) = 0 := by
        funext a; simp
      rw [ht, map_zero]
  have hs (j : J.index) (x : Fin (J.rank j) → A) :
      E (Pi.single (some j) x) =
        B.coordinateSplitting hπ (0,J.decomposition.assembly (Pi.single j x)) := by
    change B.coordinateSplitting hπ ((Pi.single (some j) x : (k : Option J.index) → Fin (rank k) → A) none,
      J.decomposition.assembly (fun a =>
        (Pi.single (some j) x : (k : Option J.index) → Fin (rank k) → A) (some a))) = _
    apply congrArg (B.coordinateSplitting hπ)
    apply Prod.ext
    · simp
    · apply congrArg J.decomposition.assembly
      funext a
      by_cases ha : a = j
      · subst a; simp
      · simp [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne (fun h => ha (Option.some.inj h))]
  refine { index := Option J.index
           rank := rank
           decomposition := { block := block
                              assembly := E
                              restriction := ?_
                              orthogonal := ?_ }
           scale := scale
           modular := ?_ }
  · intro j x y
    cases j with
    | none => rw [hn,hn]; exact B.coordinateSplitting_head_pairing hπ x y
    | some j =>
      rw [hs,hs,B.coordinateSplitting_pairing hπ hpos]
      simpa using J.decomposition.restriction j x y
  · intro j k hjk x y
    cases j <;> cases k
    · exact (hjk rfl).elim
    · rw [hn,hs,B.coordinateSplitting_pairing hπ hpos]; simp
    · rw [hs,hn,B.coordinateSplitting_pairing hπ hpos]; simp
    · rw [hs,hs,B.coordinateSplitting_pairing hπ hpos]
      simpa using J.decomposition.orthogonal _ _ (fun h => hjk (congrArg some h)) x y
  · intro j
    cases j with
    | none => exact B.modular
    | some j => exact J.modular j

end MinimumScalePivot

/-- Every positive-rank integral DVR lattice has a finite orthogonal
modular assembly. No pivot, inverse, splitting or iteration certificate is
requested. Empty complements terminate the strict rank induction. -/
theorem exists_finiteModularAssembly (L : BasedLattice A F n) (π : A) (hπ : Irreducible π) :
    Nonempty (L.FiniteModularAssembly π) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let B := L.minimumScalePivot π hπ
    by_cases hz : Module.finrank A (B.complement hπ.ne_zero) = 0
    · exact ⟨B.terminalAssembly hπ.ne_zero hz⟩
    · have hpos : 0 < Module.finrank A (B.complement hπ.ne_zero) := Nat.pos_of_ne_zero hz
      obtain ⟨J⟩ := ih _ (B.complement_rank_lt hπ.ne_zero)
        (B.complementLattice hπ.ne_zero hpos)
      exact ⟨B.prependAssembly hπ.ne_zero hpos J⟩

/-- Chosen finite integral assembly, built from the lattice and DVR. -/
def finiteModularAssembly (L : BasedLattice A F n) (π : A) (hπ : Irreducible π) :
    L.FiniteModularAssembly π := Classical.choice (L.exists_finiteModularAssembly π hπ)

variable (L : BasedLattice A F n) (π : A) (hπ : Irreducible π)

/-- The attained maximum of the constructed modular family. No bound
certificate or identification with determinant valuation is an input. -/
def modularScaleBound : ℕ :=
  let J := L.finiteModularAssembly π hπ
  J.decomposition.largestScale J.scale

theorem modularScaleBound_occurs :
    ∃ j, (L.finiteModularAssembly π hπ).scale j = L.modularScaleBound π hπ :=
  (L.finiteModularAssembly π hπ).decomposition.largestScale_occurs _

/-- The canonical filtration for every DVR lattice, using its
constructed ambient integral blocks rather than a supplied splitting. -/
theorem pairingLattice_finiteModular (i : ℕ) :
    let J := L.finiteModularAssembly π hπ
    L.pairingLattice π i =
      ⨆ j, L.scalarLattice (J.decomposition.blockRange j) (π^(i-J.scale j)) := by
  exact (L.finiteModularAssembly π hπ).decomposition.pairingLattice_jordan
    π hπ.ne_zero _ (L.finiteModularAssembly π hπ).modular i

theorem pairingLattice_scaleIdeal_finiteModular (i : ℕ) :
    let J := L.finiteModularAssembly π hπ
    L.scaleIdeal (L.pairingLattice π i) =
      ⨆ j, Ideal.span {π^(2*(i-J.scale j)+J.scale j)} := by
  exact (L.finiteModularAssembly π hπ).decomposition.pairingLattice_scaleIdeal_jordan
    π hπ.ne_zero _ (L.finiteModularAssembly π hπ).modular i

theorem occurring_scaleIdeal_finiteModular (j : (L.finiteModularAssembly π hπ).index) :
    L.scaleIdeal (L.pairingLattice π ((L.finiteModularAssembly π hπ).scale j)) =
      Ideal.span {π^((L.finiteModularAssembly π hπ).scale j)} :=
  (L.finiteModularAssembly π hπ).decomposition.occurring_scaleIdeal π hπ.ne_zero
    _ (L.finiteModularAssembly π hπ).modular j

variable [CharZero A] {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

/-- The source weight bound now needs no Jordan-assembly hypothesis. -/
theorem canonicalWeightExponent_bound_finiteModular
    (j : (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).index) :
    L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible
      ((L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).scale j) ≤
      D.ramificationIndex +
        (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).scale j :=
  (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).decomposition.canonicalWeightExponent_bound D _
      (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).modular j

theorem normLattice_eq_pairing_above_modularScaleBound {i : ℕ}
    (hi : L.modularScaleBound D.uniformizer D.uniformizer_irreducible +
      D.ramificationIndex < i) :
    L.normLattice D.uniformizer i = L.pairingLattice D.uniformizer i :=
  (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).decomposition.normLattice_eq_pairing D _
      (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).modular hi

/-- Strict largest-scale plus e vanishing for the canonical residual
space of every dyadic lattice. The full assembly is constructed internally. -/
theorem residual_subsingleton_above_modularScaleBound {i : ℕ}
    (hi : L.modularScaleBound D.uniformizer D.uniformizer_irreducible +
      D.ramificationIndex < i) : Subsingleton (L.Residual D i) :=
  (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).decomposition.residual_subsingleton D _
      (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).modular hi

theorem residualSupport_subset_modularScaleBound :
    L.residualSupport D ⊆ Set.Iic
      (L.modularScaleBound D.uniformizer D.uniformizer_irreducible+D.ramificationIndex) :=
  (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).decomposition.residualSupport_subset D _
      (L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).modular

end LocalDensityMass.BasedLattice
