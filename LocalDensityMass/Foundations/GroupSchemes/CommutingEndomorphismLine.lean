import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A common eigenline for an arbitrary commuting family over a closed field.
The eigenvector is constructed by strict eigenspace induction;no eigenbasis
or finite index family is supplied. -/
noncomputable section
open Module
universe u
namespace LocalDensityMass.CommutingEndomorphism
variable {k V I : Type u} [Field k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [Module.Finite k V] [Nontrivial V]

/-- All members of an arbitrarily indexed commuting family have ONE common
nonzero eigenvector. Scalars may depend on the member. -/
theorem exists_eigenvector (f : I → Module.End k V)
    (hf : ∀ i j, Commute (f i) (f j)) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : k, f i v = c • v := by
  classical
  suffices ∀ d : ℕ, ∀ (W : Type u) [AddCommGroup W] [Module k W]
      [Module.Finite k W] [Nontrivial W], Module.finrank k W = d →
      ∀ (g : I → Module.End k W), (∀ i j, Commute (g i) (g j)) →
      ∃ v : W, v ≠ 0 ∧ ∀ i, ∃ c : k, g i v = c • v by
    exact this _ V rfl f hf
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro W _ _ _ _ hd g hg
    by_cases hs : ∀ i, ∃ c : k, g i = c • (1 : Module.End k W)
    · obtain ⟨v,hv⟩ := exists_ne (0 : W)
      refine ⟨v,hv,fun i => ?_⟩
      obtain ⟨c,hc⟩ := hs i
      exact ⟨c,by rw [hc]; rfl⟩
    · push_neg at hs
      obtain ⟨i,hi⟩ := hs
      obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (g i)
      let E : Submodule k W := (g i).eigenspace c
      have hE : E ≠ ⊥ := hc
      haveI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
      have htop : E ≠ ⊤ := by
        intro he
        apply hi c
        ext v
        have hv : v ∈ (g i).eigenspace c := by change v ∈ E; rw [he]; trivial
        exact (Module.End.mem_eigenspace_iff.mp hv)
      have stable (j : I) : ∀ v ∈ E, g j v ∈ E := by
        intro v hv
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        calc
          g i (g j v) = g j (g i v) := LinearMap.congr_fun (hg i j).eq v
          _ = c • g j v := by rw [hv,map_smul]
      let gE (j : I) : Module.End k E := (g j).restrict (stable j)
      have commE : ∀ j l, Commute (gE j) (gE l) := by
        intro j l
        change gE j * gE l = gE l * gE j
        ext v
        exact LinearMap.congr_fun (hg j l).eq v.val
      have hdim : Module.finrank k E < d := hd ▸ Submodule.finrank_lt htop
      obtain ⟨v,hv,he⟩ := ih _ hdim E rfl gE commE
      refine ⟨v.val,fun h => hv (Subtype.ext h),fun j => ?_⟩
      obtain ⟨a,ha⟩ := he j
      exact ⟨a,congrArg Subtype.val ha⟩
end LocalDensityMass.CommutingEndomorphism
