import LocalDensityMass.Invariants.CylinderSampleSections

/-! Uniqueness and refinement of the labels of an integral Cho cylinder. -/

noncomputable section

open Set

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

include hm in
/-- Integral reduction reaches every label on the prescribed first-residue
branch. There is a unique set of branch-supported labels for a fixed
integral cylinder at a given depth. At finer depths its labels are the
inverse image under the quotient map, restricted to the branch. -/
theorem density_Cylinder_labelRefinement
    (z : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer 1) :
    let B := L.wholeRhoFibreRing D
    let R := CongruenceRing D.uniformizer
    let s := D.densityQuotientReductionLE
    let red (r : ℕ) : A →ₐ[A] R r := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ r})
    let Q (k : ℕ) := B →ₐ[A] R (k + 1)
    let branch (k : ℕ) : Set (Q k) := {p | (s 1 (k + 1) (Nat.succ_pos k)).comp p = z}
    let X := {x : B →ₐ[A] A // (red 1).comp x = z}
    let rho (k : ℕ) (x : X) : Q k := (red (k + 1)).comp x.val
    let tau (j r : ℕ) (h : j ≤ r) (p : Q r) : Q j := (s (j + 1) (r + 1) (Nat.succ_le_succ h)).comp p
    (∀ k, range (rho k) = branch k) ∧
    (∀ k (S T : Set (Q k)), S ⊆ branch k → T ⊆ branch k →
      (rho k ⁻¹' S = rho k ⁻¹' T ↔ S = T)) ∧
    (∀ j r (h : j ≤ r) (S : Set (Q j)) (T : Set (Q r)), T ⊆ branch r →
      (rho j ⁻¹' S = rho r ⁻¹' T ↔ T = branch r ∩ (tau j r h ⁻¹' S))) := by
  intro B R s red Q branch X rho tau
  have factor (i j : ℕ) (h : i ≤ j) : (s i j h).comp (red j) = red i :=
    AlgHom.ext fun _ => rfl
  have hFirst (k : ℕ) (x : B →ₐ[A] A) :
      (s 1 (k + 1) (Nat.succ_pos k)).comp ((red (k + 1)).comp x) = (red 1).comp x := by
    rw [← AlgHom.comp_assoc, factor]
  have hRange (k : ℕ) : range (rho k) = branch k := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact (hFirst k x.val).trans x.property
    · intro hp
      obtain ⟨x, hx⟩ := L.density_Point_lift D m hm (k + 1) (Nat.succ_pos k) p
      have hz : (red 1).comp x = z := by
        rw [← hFirst k x, hx]
        exact hp
      exact ⟨⟨x, hz⟩, hx⟩
  have hSame (k : ℕ) (S T : Set (Q k)) (hS : S ⊆ branch k) (hT : T ⊆ branch k) :
      rho k ⁻¹' S = rho k ⁻¹' T ↔ S = T := by
    rw [← hRange k] at hS hT
    refine ⟨fun h => ?_, fun h => congrArg (Set.preimage (rho k)) h⟩
    simpa only [image_preimage_eq_of_subset hS, image_preimage_eq_of_subset hT] using
      congrArg (Set.image (rho k)) h
  refine ⟨hRange, hSame, ?_⟩
  intro j r h S T hT
  have hRho : (fun x => tau j r h (rho r x)) = rho j := by
    funext x
    change (s (j + 1) (r + 1) (Nat.succ_le_succ h)).comp
      ((red (r + 1)).comp x.val) = (red (j + 1)).comp x.val
    rw [← AlgHom.comp_assoc, factor]
  have hPull : rho r ⁻¹' (branch r ∩ (tau j r h ⁻¹' S)) = rho j ⁻¹' S := by
    rw [inter_comm, ← hRange r, preimage_inter_range, preimage_preimage, hRho]
  rw [← hPull, hSame r _ T inter_subset_left hT, eq_comm]

end LocalDensityMass.BasedLattice
