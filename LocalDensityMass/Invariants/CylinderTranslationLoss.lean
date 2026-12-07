import LocalDensityMass.Invariants.StageTranslationCompatibility
import LocalDensityMass.Invariants.CylinderCoarseApproximation

/-! Transport of the Cho cylinder errors and all their minimizers. -/

noncomputable section

open Set

namespace LocalDensityMass.Manuscript.Section07

/-- A commuting pair of label bijections transports all the disagreement
weights and the full set of minimizing coarse labels. -/
theorem cylinderDisagreements_equiv {P P' Q Q' : Type*}
    (reduce : Q → P) (reduce' : Q' → P') (coarse : P ≃ P') (fine : Q ≃ Q')
    (h : ∀ x, reduce' (fine x) = coarse (reduce x))
    (T : Set Q) (w : ℝ) :
    let loss (S : Set P) := (cylinderDisagreements reduce T S : ℝ) / w
    let loss' (S' : Set P') := (cylinderDisagreements reduce' (fine '' T) S' : ℝ) / w
    (∀ S, loss' (coarse '' S) = loss S) ∧
      (∀ S, (∀ U, loss S ≤ loss U) ↔ ∀ U', loss' (coarse '' S) ≤ loss' U') := by
  intro loss loss'
  have hLoss (S : Set P) : loss' (coarse '' S) = loss S := by
    have e := fine.subtypeEquiv
      (p := fun x => ¬ (x ∈ T ↔ reduce x ∈ S))
      (q := fun x => ¬ (x ∈ fine '' T ↔ reduce' x ∈ coarse '' S))
      (fun x => by
        rw [h]
        simp only [fine.injective.mem_set_image, coarse.injective.mem_set_image])
    have hc : cylinderDisagreements reduce' (fine '' T) (coarse '' S) =
        cylinderDisagreements reduce T S :=
      (Nat.card_congr e).symm
    dsimp only [loss, loss']
    rw [hc]
  refine ⟨hLoss, fun S => ⟨?_, ?_⟩⟩
  · intro hMin U'
    have hImage : coarse '' (coarse.symm '' U') = U' := by
      rw [Set.image_image]
      simp only [Equiv.apply_symm_apply, Set.image_id']
    rw [← hImage, hLoss, hLoss]
    exact hMin _
  · intro hMin U
    simpa only [hLoss] using hMin (coarse '' U)

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

open CategoryTheory AlgebraicGeometry AffineEtaleReduction Manuscript.Section07
open scoped CategoryTheory.MonObj

attribute [local instance] Over.cartesianMonoidalCategory

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local notation "B" => GroupAlgebra.carrier (geometricDilatationStage L D m)
local notation "C" => L.wholeRhoFibreRing D

/-- The left translation is natural in the receiving algebra,
with the multiplier taken along the same map as the translated point. -/
theorem densityStageLeftEquiv_comp {T U : Type u}
    [CommRing T] [Algebra A T] [CommRing U] [Algebra A U]
    (s : T →ₐ[A] U) (g x : C →ₐ[A] T) :
    s.comp (L.densityStageLeftEquiv D m hm T g x) =
      L.densityStageLeftEquiv D m hm U (s.comp g) (s.comp x) := by
  let : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group
  let eT := L.densityFromStagePointEquiv D m hm T
  let eU := L.densityFromStagePointEquiv D m hm U
  let p := pointsMap B s
  have hNat (y : affine (A := A) T ⟶ affine (A := A) B) :
      s.comp (eT y) = eU (p y) := by
    let E := L.densityStagePointEquiv D m hm U
    apply E.injective
    change E (s.comp ((L.densityStagePointEquiv D m hm T).symm (coordinates B y))) =
      E (E.symm (coordinates B (affineMap s ≫ y)))
    rw [Equiv.apply_symm_apply, L.density_StagePointEquiv_comp,
      Equiv.apply_symm_apply, coordinates_comp]
  have hg : s.comp g = eU (p (eT.symm g)) := by
    simpa only [Equiv.apply_symm_apply] using hNat (eT.symm g)
  have hx : s.comp x = eU (p (eT.symm x)) := by
    simpa only [Equiv.apply_symm_apply] using hNat (eT.symm x)
  change s.comp (eT (eT.symm g * eT.symm x)) = eU (eU.symm (s.comp g) * eU.symm (s.comp x))
  rw [hNat, hg, hx, Equiv.symm_apply_apply, Equiv.symm_apply_apply, map_mul]

/-- The same integral left shift on the coarse and fine labels preserves
every normalized disagreement and every minimizing coarse cylinder. -/
theorem density_Cylinder_translationLoss
    (g : C →ₐ[A] A) (z : C →ₐ[A] CongruenceRing D.uniformizer 1)
    (j r : ℕ) (hj : 0 < j) (hjr : j ≤ r) :
    let R := CongruenceRing D.uniformizer
    let Q (a : ℕ) := C →ₐ[A] R a
    let down := D.densityQuotientReductionLE
    let red (a : ℕ) : A →ₐ[A] R a := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ a})
    let shift (a : ℕ) := L.densityStageLeftEquiv D m hm (R a) ((red a).comp g)
    let P (a : ℕ) (ha : 0 < a) (v : Q 1) := {x : Q a // (down 1 a ha).comp x = v}
    let z' := shift 1 z
    let hr := hj.trans_le hjr
    ∃ (coarse : P j hj z ≃ P j hj z') (fine : P r hr z ≃ P r hr z')
      (reduce : P r hr z → P j hj z) (reduce' : P r hr z' → P j hj z'),
      (∀ x, (coarse x).val = shift j x.val) ∧ (∀ x, (fine x).val = shift r x.val) ∧
      (∀ x, (reduce x).val = (down j r hjr).comp x.val) ∧
      (∀ x, (reduce' x).val = (down j r hjr).comp x.val) ∧
      (∀ x, reduce' (fine x) = coarse (reduce x)) ∧
      ∀ T : Set (P r hr z),
        let w := (Nat.card κ : ℝ) ^ (r * (n * (n - 1) / 2))
        let loss (S : Set (P j hj z)) := (cylinderDisagreements reduce T S : ℝ) / w
        let loss' (S' : Set (P j hj z')) :=
          (cylinderDisagreements reduce' (fine '' T) S' : ℝ) / w
        (∀ S, loss' (coarse '' S) = loss S) ∧
          (∀ S, (∀ U, loss S ≤ loss U) ↔ ∀ U', loss' (coarse '' S) ≤ loss' U') := by
  intro R Q down red shift P z' hr
  have hShift (a b : ℕ) (hab : a ≤ b) (x : Q b) :
      (down a b hab).comp (shift b x) = shift a ((down a b hab).comp x) := by
    have hRed : (down a b hab).comp (red b) = red a := AlgHom.ext fun _ => rfl
    have h := L.densityStageLeftEquiv_comp D m hm (down a b hab) ((red b).comp g) x
    change (down a b hab).comp (shift b x) =
      L.densityStageLeftEquiv D m hm (R a) ((down a b hab).comp ((red b).comp g))
        ((down a b hab).comp x) at h
    rwa [← AlgHom.comp_assoc, hRed] at h
  let onBranch (a : ℕ) (ha : 0 < a) : P a ha z ≃ P a ha z' :=
    (shift a).subtypeEquiv (q := fun x => (down 1 a ha).comp x = z') (fun x => by
      rw [hShift]
      exact (shift 1).injective.eq_iff.symm)
  have hQuot : (down 1 j hj).comp (down j r hjr) = down 1 r hr := by
    apply AlgHom.ext
    intro x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  let restrict (v : Q 1) (x : P r hr v) : P j hj v :=
    ⟨(down j r hjr).comp x.val, by
      rw [← AlgHom.comp_assoc, hQuot]
      exact x.property⟩
  have hComm (x : P r hr z) :
      restrict z' (onBranch r hr x) = onBranch j hj (restrict z x) :=
    Subtype.ext (hShift j r hjr x.val)
  exact ⟨onBranch j hj, onBranch r hr, restrict z, restrict z',
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, hComm,
    fun T => cylinderDisagreements_equiv _ _ _ _ hComm T _⟩

end LocalDensityMass.BasedLattice
