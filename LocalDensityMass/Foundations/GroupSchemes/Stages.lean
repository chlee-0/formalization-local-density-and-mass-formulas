import LocalDensityMass.Foundations.GroupSchemes.PhiBar
import LocalDensityMass.Foundations.GroupSchemes.UniformTwo
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

/-! The A-defined stages of Cho3.11. No receiverwise quadratic-kernel
recomputation or stabilization certificate is part of this construction. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

private structure SmoothStageData where
  carrier : NonUnitalSubalgebra A L.initialEnd
  adjoint_mem : ∀ {X}, X ∈ carrier → L.initialAdjoint X ∈ carrier

private theorem stagePhi_zero : L.initialPhi 0=0 := by
  simpa only [zero_smul,zero_mul] using L.initialPhi_smul (0:A) 0

private def choStageStep (P : SmoothStageData L) : SmoothStageData L where
  carrier := {
    carrier := {X | X ∈ P.carrier ∧
      (∃ Z ∈ P.carrier, L.initialPhi X=L.initialPsi Z) ∧
      (∃ Z ∈ P.carrier, L.initialPhi (L.initialAdjoint X)=L.initialPsi Z)}
    zero_mem' := by
      refine ⟨P.carrier.zero_mem,⟨0,P.carrier.zero_mem,?_⟩,⟨0,P.carrier.zero_mem,?_⟩⟩
      · rw [stagePhi_zero,map_zero]
      · rw [map_zero,stagePhi_zero,map_zero]
    add_mem' := by
      rintro X Y ⟨hX,⟨Z,hZ,hZX⟩,⟨Zad,hZad,hZXad⟩⟩ ⟨hY,⟨W,hW,hWY⟩,⟨Wad,hWad,hWYad⟩⟩
      refine ⟨P.carrier.add_mem hX hY,?_,?_⟩
      · refine ⟨Z+W+L.initialAdjoint X*Y,
          P.carrier.add_mem (P.carrier.add_mem hZ hW) (P.carrier.mul_mem (P.adjoint_mem hX) hY),?_⟩
        rw [L.initialPhi_add,hZX,hWY,map_add,map_add]
      · refine ⟨Zad+Wad+L.initialAdjoint (L.initialAdjoint X)*L.initialAdjoint Y,
          P.carrier.add_mem (P.carrier.add_mem hZad hWad)
            (P.carrier.mul_mem (P.adjoint_mem (P.adjoint_mem hX)) (P.adjoint_mem hY)),?_⟩
        rw [map_add,L.initialPhi_add,hZXad,hWYad,map_add,map_add]
    smul_mem' := by
      rintro a X ⟨hX,⟨Z,hZ,hZX⟩,⟨Zad,hZad,hZXad⟩⟩
      refine ⟨P.carrier.smul_mem a hX,?_,?_⟩
      · refine ⟨(a*a) • Z,P.carrier.smul_mem _ hZ,?_⟩
        rw [L.initialPhi_smul,hZX,map_smul]
      · refine ⟨(a*a) • Zad,P.carrier.smul_mem _ hZad,?_⟩
        rw [map_smul,L.initialPhi_smul,hZXad,map_smul]
    mul_mem' := by
      rintro X Y ⟨hX,⟨Z,hZ,hZX⟩,⟨Zad,hZad,hZXad⟩⟩ ⟨hY,⟨W,hW,hWY⟩,⟨Wad,hWad,hWYad⟩⟩
      refine ⟨P.carrier.mul_mem hX hY,?_,?_⟩
      · refine ⟨L.initialAdjoint Y*Z*Y,
          P.carrier.mul_mem (P.carrier.mul_mem (P.adjoint_mem hY) hZ) hY,?_⟩
        exact L.initialPhi_mul_witness X Y Z hZX
      · refine ⟨L.initialAdjoint (L.initialAdjoint X)*Wad*L.initialAdjoint X,
          P.carrier.mul_mem (P.carrier.mul_mem (P.adjoint_mem (P.adjoint_mem hX)) hWad)
            (P.adjoint_mem hX),?_⟩
        rw [L.initialAdjoint_mul]
        exact L.initialPhi_mul_witness (L.initialAdjoint Y)
          (L.initialAdjoint X) Wad hWYad }
  adjoint_mem := by
    rintro X ⟨hX,hPhi,hPhiad⟩
    refine ⟨P.adjoint_mem hX,hPhiad,?_⟩
    rw [L.initialAdjoint_involutive X]
    exact hPhi

private def choStageData : ℕ → SmoothStageData L
  | 0 => { carrier := ⊤
           adjoint_mem := by intro X hX;exact NonUnitalAlgebra.mem_top }
  | m+1 => choStageStep L (choStageData m)

/-- Same source A-stages,from T0,phi,psi and adjoint. -/
def smoothStage (m : ℕ) : NonUnitalSubalgebra A L.initialEnd :=
  (choStageData L m).carrier

/-- The initial stage is all of T0. -/
theorem smoothStage_zero : L.smoothStage 0=⊤ := rfl

/-- Exact source intersection of both kernels, with witnesses in the previous A-stage. -/
theorem smoothStage_succ_iff (m : ℕ) (X : L.initialEnd) :
    X ∈ L.smoothStage (m+1) ↔ X ∈ L.smoothStage m ∧
      (∃ Z ∈ L.smoothStage m, L.initialPhi X=L.initialPsi Z) ∧
      (∃ Z ∈ L.smoothStage m,
        L.initialPhi (L.initialAdjoint X)=L.initialPsi Z) := Iff.rfl

/-- Each stage is stable under the same integral adjoint. -/
theorem smoothStage_adjoint_mem (m : ℕ) {X : L.initialEnd}
    (hX : X ∈ L.smoothStage m) : L.initialAdjoint X ∈ L.smoothStage m :=
  (choStageData L m).adjoint_mem hX

/-- The recursively defined A-stages form a descending chain. -/
theorem smoothStage_succ_le (m : ℕ) : L.smoothStage (m+1) ≤ L.smoothStage m :=
  fun _ hX => ((L.smoothStage_succ_iff m _).mp hX).1

/-- Equality of two stages propagates through their same specified step. -/
theorem smoothStage_succ_eq_of_eq {i j : ℕ}
    (h : L.smoothStage i=L.smoothStage j) :
    L.smoothStage (i+1)=L.smoothStage (j+1) := by
  ext X
  simp only [L.smoothStage_succ_iff,h]

/-- The first equality persists;no caller stabilization bound is introduced. -/
theorem smoothStage_stable_of_succ_eq {i : ℕ}
    (h : L.smoothStage i=L.smoothStage (i+1)) :
    ∀ k : ℕ, L.smoothStage i=L.smoothStage (i+k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _=L.smoothStage (i+1) := h
      _=L.smoothStage ((i+k)+1) := L.smoothStage_succ_eq_of_eq ih
      _=_ := by rw [Nat.add_assoc]

/-- explicit2X witnesses put the uniform lower lattice in every A-stage. -/
theorem smoothStage_two_mem (m : ℕ) (X : L.initialEnd) :
    (2:A) • X ∈ L.smoothStage m := by
  induction m generalizing X with
  | zero =>
    rw [L.smoothStage_zero]
    exact NonUnitalAlgebra.mem_top
  | succ m ih =>
    apply (L.smoothStage_succ_iff m _).mpr
    refine ⟨ih X,?_,?_⟩
    · exact ⟨(2:A) • (L.initialAdjoint X*X),ih _,L.initialPhi_two_witness X⟩
    · refine ⟨(2:A) • (L.initialAdjoint (L.initialAdjoint X)*L.initialAdjoint X),ih _,?_⟩
      rw [map_smul]
      exact L.initialPhi_two_witness (L.initialAdjoint X)
end LocalDensityMass.BasedLattice
