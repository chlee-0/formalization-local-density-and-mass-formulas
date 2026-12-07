import LocalDensityMass.Foundations.GroupSchemes.Stages
import LocalDensityMass.Foundations.FlatDescent.ResidueScalars
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Stabilization of the A-stages over the dyadic base.
Finite residue data supplies quotient finiteness internally. No stage bound is assumed. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Uniform lower lattice,as the range of multiplication by2. -/
def twoLower : Submodule A L.initialEnd :=
  LinearMap.range ((2:A) • (LinearMap.id : L.initialEnd →ₗ[A] L.initialEnd))

theorem twoLower_le_stage (m : ℕ) :
    L.twoLower ≤ (L.smoothStage m).toSubmodule := by
  rintro _ ⟨X,rfl⟩
  exact L.smoothStage_two_mem m X

/-- T0 is internally finite over a Noetherian coefficient ring. -/
theorem initialEnd_finite [IsNoetherianRing A] :
    Module.Finite A L.initialEnd := by
  letI : IsNoetherian A L.initialEnd :=
    isNoetherian_of_injective L.initialEnd.val.toLinearMap Subtype.coe_injective
  infer_instance

/-- Each A-stage is finite internally. No caller finite-generation premise is added. -/
theorem smoothStage_finite [IsNoetherianRing A] (m : ℕ) :
    Module.Finite A (L.smoothStage m) := by
  letI : Module.Finite A L.initialEnd := L.initialEnd_finite
  letI : IsNoetherian A (L.smoothStage m) :=
    isNoetherian_of_injective (L.smoothStage m).toSubmodule.subtype Subtype.coe_injective
  infer_instance

variable [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

include D in
/-- The finite residue data proves finiteness of T0/(2T0), not a caller premise. -/
theorem twoLower_quotient_finite :
    Finite (L.initialEnd ⧸ L.twoLower) := by
  let π := D.uniformizer
  let r := D.ramificationIndex
  let R := CongruenceRing π r
  let ρ : A →+* R := Ideal.Quotient.mk (Ideal.span {π^r})
  have hρ : Function.Surjective ρ := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker ρ=Ideal.span {π^r} := Ideal.mk_ker
  letI : Module.Finite A L.initialEnd := L.initialEnd_finite
  letI : Finite R := D.quotient_finite r
  have hpow (X : L.initialEnd) : π^r • X ∈ L.twoLower := by
    refine ⟨(↑D.twoUnit⁻¹:A) • X,?_⟩
    change (2:A) • ((↑D.twoUnit⁻¹:A) • X)=π^r • X
    rw [smul_smul]
    have he : (2:A)*(↑D.twoUnit⁻¹:A)=π^r := by
      rw [D.two_eq]
      change (D.twoUnit:A)*π^r*(↑D.twoUnit⁻¹:A)=π^r
      calc
        _=((D.twoUnit:A)*(↑D.twoUnit⁻¹:A))*π^r := by ring
        _=π^r := by simp
    rw [he]
  letI := ResidueScalars.module ρ hρ
    (ResidueScalars.quotient_kernel_annihilates ρ (π^r) hk L.twoLower hpow)
  letI := ResidueScalars.finiteModule ρ hρ
    (ResidueScalars.quotient_kernel_annihilates ρ (π^r) hk L.twoLower hpow)
  exact Module.finite_of_finite R

include D in
/-- Cho3.12 stabilization follows from the internally finite lower quotient. -/
theorem smoothStage_exists_stabilization :
    ∃ α : ℕ, ∀ m, α ≤ m → L.smoothStage α=L.smoothStage m := by
  let Q := L.initialEnd ⧸ L.twoLower
  letI : Finite Q := L.twoLower_quotient_finite D
  letI : IsArtinian A Q := isArtinian_of_finite (R:=A) (M:=Q)
  have ha : Antitone L.smoothStage := antitone_nat_of_succ_le L.smoothStage_succ_le
  let chain : ℕ →o (Submodule A Q)ᵒᵈ := {
    toFun m := ((L.smoothStage m).toSubmodule).map L.twoLower.mkQ
    monotone' := fun i j hij => Submodule.map_mono (show (L.smoothStage j).toSubmodule ≤
      (L.smoothStage i).toSubmodule from ha hij) }
  obtain ⟨α,hα⟩ := IsArtinian.monotone_stabilizes chain
  refine ⟨α,?_⟩
  intro m hm
  apply NonUnitalSubalgebra.toSubmodule_injective
  have he := congrArg (Submodule.comap L.twoLower.mkQ) (hα m hm)
  change Submodule.comap L.twoLower.mkQ
      (((L.smoothStage α).toSubmodule).map L.twoLower.mkQ)=
    Submodule.comap L.twoLower.mkQ
      (((L.smoothStage m).toSubmodule).map L.twoLower.mkQ) at he
  rw [Submodule.comap_map_mkQ,Submodule.comap_map_mkQ,
    sup_eq_right.mpr (L.twoLower_le_stage α),
    sup_eq_right.mpr (L.twoLower_le_stage m)] at he
  exact he
/-- Least tail-stabilization index of the source A-stages. -/
def stabilizationIndex : ℕ := by
  classical
  exact Nat.find (L.smoothStage_exists_stabilization D)

/-- The index is supplied internally, with no caller bound. -/
theorem smoothStage_stabilizes (m : ℕ) (hm : L.stabilizationIndex D ≤ m) :
    L.smoothStage (L.stabilizationIndex D)=L.smoothStage m := by
  classical
  exact Nat.find_spec (L.smoothStage_exists_stabilization D) m hm

/-- Same stabilized non-unital A-algebra,inside T0. -/
def stableEnd : NonUnitalSubalgebra A L.initialEnd :=
  L.smoothStage (L.stabilizationIndex D)

/-- Same Htilde is the entire psi image of the stabilized A-lattice. -/
def stableForms : Submodule A L.initialForms :=
  (L.stableEnd D).toSubmodule.map L.initialPsi

/-- The exact witness puts phi on Ttilde into Htilde. -/
theorem stableEnd_phi_mem {X : L.initialEnd}
    (hX : X ∈ L.stableEnd D) :
    L.initialPhi X ∈ L.stableForms D := by
  let α := L.stabilizationIndex D
  have he : L.smoothStage α=L.smoothStage (α+1) :=
    L.smoothStage_stabilizes D _ (Nat.le_succ α)
  have hnext : X ∈ L.smoothStage (α+1) := he ▸ hX
  obtain ⟨Z,hZ,hZX⟩ := ((L.smoothStage_succ_iff α X).mp hnext).2.1
  exact ⟨Z,hZ,hZX.symm⟩

end LocalDensityMass.BasedLattice
