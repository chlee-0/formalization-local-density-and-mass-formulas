import LocalDensityMass.Invariants.StageCylinderTransport
import LocalDensityMass.Invariants.SmoothStageCylinderFiniteParameters

/-! Centered finite parameters on the whole Cho cylinder. -/

noncomputable section

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

include hm in
/-- One centered parametrization of the entire Cho cylinder descends to
every finer point fibre, including the cylinder label at extra
depth zero. Both reductions are the quotient arrows. -/
theorem density_CylinderFiniteParameters (r : ℕ) (hr : 0 < r)
    (w : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) :
    let C := L.wholeRhoFibreRing D
    let R := CongruenceRing D.uniformizer
    let red (k : ℕ) : A →ₐ[A] R k := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ k})
    let s := D.densityQuotientReductionLE
    let I := ULift.{u} (Fin (n * (n - 1) / 2))
    let Fibre := {x : C →ₐ[A] A // (red r).comp x = w}
    let Fine (a : ℕ) := {y : C →ₐ[A] R (r + a) //
      (s r (r + a) (Nat.le_add_right r a)).comp y = w}
    ∀ x : Fibre, ∃ (N : (I → A) ≃ Fibre) (E : ∀ a, (I → R a) ≃ Fine a),
      N 0 = x ∧
      (∀ a (v : I → A), (E a (fun j => red a (v j))).val = (red (r + a)).comp (N v).val) ∧
      ∀ (a t : ℕ) (h : a ≤ t) (v : I → R t),
        (s (r + a) (r + t) (Nat.add_le_add_left h r)).comp (E t v).val =
          (E a (fun j => s a t h (v j))).val := by
  intro C R red s I Fibre Fine x
  let B := (L.geometricDilatationStage D m).carrier
  let tr (T : Type u) [CommRing T] [Algebra A T] : (C →ₐ[A] T) ≃ (B →ₐ[A] T) :=
    L.densityStagePointEquiv D m hm T
  let w' := tr (R r) w
  let z := (s 1 r hr).comp w'
  obtain ⟨U, hU⟩ := L.density_StageCylinderEquiv D m hm r hr w
  obtain ⟨f, i, z', hf, hz, he, hb, e, er, heval, hEval, stage⟩ :=
    L.density_smoothStageCylinderFiniteParameters D m hm z
  let wStage : {q : B →ₐ[A] R r // (s 1 r hr).comp q = z} := ⟨w', rfl⟩
  obtain ⟨M, F, hzero, hcoord, hIntegral, hFinite⟩ := stage r hr wStage (U x)
  let S (a : ℕ) := {y : B →ₐ[A] R (r + a) //
    (s r (r + a) (Nat.le_add_right r a)).comp y = w'}
  have hcomp {T V : Type u} [CommRing T] [Algebra A T] [CommRing V] [Algebra A V]
      (q : T →ₐ[A] V) (v : C →ₐ[A] T) :
      tr V (q.comp v) = q.comp (tr T v) :=
    L.density_StagePointEquiv_comp D m hm q v
  let T (a : ℕ) : Fine a ≃ S a :=
    (tr (R (r + a))).subtypeEquiv (fun y => by
      change (s r (r + a) (Nat.le_add_right r a)).comp y = w ↔
        (s r (r + a) (Nat.le_add_right r a)).comp (tr (R (r + a)) y) = w'
      rw [← hcomp]
      exact (tr (R r)).injective.eq_iff.symm)
  let N : (I → A) ≃ Fibre := M.trans U.symm
  let E (a : ℕ) : (I → R a) ≃ Fine a := (F a).trans (T a).symm
  have hN (v : I → A) : tr A (N v).val = (M v).val.val :=
    (hU (N v)).symm.trans
      (congrArg (fun y => y.val.val) (U.apply_symm_apply (M v)))
  have hE (a : ℕ) (v : I → R a) : tr (R (r + a)) (E a v).val = (F a v).val :=
    congrArg Subtype.val ((T a).apply_symm_apply (F a v))
  refine ⟨N, E, ?_, ?_, ?_⟩
  · apply U.injective
    exact (U.apply_symm_apply (M 0)).trans hzero
  · intro a v
    apply (tr (R (r + a))).injective
    rw [hE, hcomp, hN]
    exact hIntegral a v
  · intro a t h v
    apply (tr (R (r + a))).injective
    rw [hcomp, hE t, hE a]
    exact hFinite a t h v

end LocalDensityMass.BasedLattice
