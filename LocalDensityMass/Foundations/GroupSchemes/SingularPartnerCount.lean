import LocalDensityMass.Foundations.OrthogonalGroups.EvenPolarNondegeneracyBasic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Singular partners in the same quadratic space. The normalized polar pairing
is one. No hyperbolic basis, partner or counting certificate is supplied. -/
noncomputable section
namespace LocalDensityMass
universe u v
variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]

private theorem singular_self (Q : QuadraticForm k V) (v : V) (hq : Q v = 0) :
    Q.polarBilin v v = 0 := by
  change QuadraticMap.polar Q v v = 0
  rw [QuadraticMap.polar_self, hq, smul_zero]

private theorem singular_shift (Q : QuadraticForm k V) (v : V) (hq : Q v = 0)
    (w : V) (hw : Q.polarBilin v w = 1) (t : k) : Q (w + t • v) = Q w + t := by
  rw [QuadraticMap.map_add Q, Q.map_smul, hq, smul_zero, add_zero,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q w v]
  change Q w + t • Q.polarBilin v w = Q w + t
  rw [hw, smul_eq_mul, mul_one]

/-- A GIVEN nonzero singular vector has a singular partner with full
polar pairing one, over every field. No finiteness or splitness is assumed. -/
theorem nondegenerate_exists_singularPartner (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (v : V) (hv : v ≠ 0) (hq : Q v = 0) :
    ∃ w : V, Q w = 0 ∧ Q.polarBilin v w = 1 := by
  let f : Module.Dual k V := Q.polarBilin v
  have hf : f ≠ 0 := by
    intro h
    apply hv
    apply hB.1 v
    intro w
    exact congrArg (fun g : Module.Dual k V => g w) h
  obtain ⟨w, hw⟩ := LinearMap.surjective hf (1 : k)
  have hfv : f v = 0 := singular_self Q v hq
  refine ⟨w + (-Q w) • v, ?_, ?_⟩
  · rw [singular_shift Q v hq w hw, add_neg_cancel]
  · change f (w + (-Q w) • v) = 1
    rw [map_add, map_smul, hfv, smul_zero, add_zero, hw]

private def linearFibreEquivKer (f : Module.Dual k V) (w : V) (hw : f w = 1) :
    {z : V // f z = 1} ≃ f.ker where
  toFun z := ⟨z.val - w, by
    change f (z.val - w) = 0
    rw [map_sub, z.property, hw, sub_self]⟩
  invFun z := ⟨z.val + w, by rw [map_add, z.property, hw, zero_add]⟩
  left_inv z := by apply Subtype.ext; exact sub_add_cancel z.val w
  right_inv z := by apply Subtype.ext; exact add_sub_cancel_right z.val w

/-- ALL singular partners of a given nonzero singular vector. This works for
split or nonsplit Q over every finite field, including characteristic two. -/
theorem nondegenerate_singularPartner_card [Fintype k] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate)
    (v : V) (hv : v ≠ 0) (hq : Q v = 0) :
    Nat.card {w : V // Q w = 0 ∧ Q.polarBilin v w = 1} =
      Nat.card k ^ (Module.finrank k V - 2) := by
  classical
  let f : Module.Dual k V := Q.polarBilin v
  have hf : f ≠ 0 := by
    intro h
    apply hv
    apply hB.1 v
    intro w
    exact congrArg (fun g : Module.Dual k V => g w) h
  have hfv : f v = 0 := singular_self Q v hq
  obtain ⟨w0, hw0q, hw0⟩ := nondegenerate_exists_singularPartner Q hB v hv hq
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hker : Module.finrank k f.ker = Module.finrank k V - 1 := by omega
  have hpos : 0 < Module.finrank k f.ker :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, hfv⟩, fun h => hv (congrArg Subtype.val h)⟩
  have hd : 2 ≤ Module.finrank k V := by omega
  have hcard : Nat.card {w : V // f w = 1} = Nat.card k ^ (Module.finrank k V - 1) := by
    calc
      _ = Nat.card f.ker := Nat.card_congr (linearFibreEquivKer f w0 hw0)
      _ = Nat.card k ^ Module.finrank k f.ker := Module.natCard_eq_pow_finrank (K := k)
      _ = _ := by rw [hker]
  have hp (w : V) (hw : f w = 1) (t : k) : f (w + t • v) = 1 := by
    rw [map_add, map_smul, hfv, smul_zero, add_zero, hw]
  let S := {w : V // Q w = 0 ∧ Q.polarBilin v w = 1}
  let e : (S × k) ≃ {w : V // f w = 1} :=
    { toFun := fun z => ⟨z.1.val + z.2 • v, hp _ z.1.property.2 _⟩
      invFun := fun z =>
        (⟨z.val + (-Q z.val) • v,
          ⟨by rw [singular_shift Q v hq z.val z.property, add_neg_cancel],
           hp _ z.property _⟩⟩, Q z.val)
      left_inv := by
        rintro ⟨s,t⟩
        apply Prod.ext
        · apply Subtype.ext
          change (s.val + t • v) + (-Q (s.val + t • v)) • v = s.val
          rw [singular_shift Q v hq s.val s.property.2 t, s.property.1, zero_add]
          simp only [neg_smul, add_assoc, add_neg_cancel, add_zero]
        · change Q (s.val + t • v) = t
          rw [singular_shift Q v hq s.val s.property.2 t, s.property.1, zero_add]
      right_inv := by
        intro z
        apply Subtype.ext
        change (z.val + (-Q z.val) • v) + Q z.val • v = z.val
        simp only [neg_smul, add_assoc, neg_add_cancel, add_zero] }
  have hc : Nat.card S * Nat.card k = Nat.card k ^ (Module.finrank k V - 2) * Nat.card k := by
    calc
      _ = Nat.card (S × k) := (Nat.card_prod S k).symm
      _ = Nat.card {w : V // f w = 1} := Nat.card_congr e
      _ = Nat.card k ^ (Module.finrank k V - 1) := hcard
      _ = _ := by
        rw [← pow_succ]
        congr 1
        omega
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hc

namespace BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same even residual form: count every singular partner of the
nonzero singular vector, without supplying splitness or regularity. -/
theorem density_residualEven_singularPartner_card (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (v : L.Residual D i) (hv : v ≠ 0) (hq : L.residualQuadratic D i v = 0) :
    Nat.card {w : L.Residual D i // L.residualQuadratic D i w = 0 ∧
      letI := L.residualModule D i
      (L.residualQuadratic D i).polarBilin v w = 1} =
        Nat.card κ ^ (L.residualDimension D i - 2) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have he : Even (Module.finrank κ (L.Residual D i)) :=
    ⟨L.residualDimension D i / 2, by change L.residualDimension D i = _; omega⟩
  have hk : LinearMap.ker (L.residualQuadratic D i).polarBilin = ⊥ :=
    Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
      (L.residual_quadratic_radical_eq_bot D i) he
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB : (L.residualQuadratic D i).polarBilin.Nondegenerate :=
    hr.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  exact nondegenerate_singularPartner_card (L.residualQuadratic D i) hB v hv hq

end BasedLattice
end LocalDensityMass

namespace LocalDensityMass
universe u v
variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]

/-- The whole fibre at one of a nonzero functional over a finite field.
The affine translation is the existing private fibre-to-kernel equivalence. -/
theorem linearFunctional_fibre_one_card [Fintype k] [FiniteDimensional k V]
    (f : Module.Dual k V) (hf : f ≠ 0) :
    Nat.card {z : V // f z = 1} = Nat.card k ^ (Module.finrank k V - 1) := by
  obtain ⟨w, hw⟩ := LinearMap.surjective hf (1 : k)
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  calc
    _ = Nat.card f.ker := Nat.card_congr (linearFibreEquivKer f w hw)
    _ = Nat.card k ^ Module.finrank k f.ker := Module.natCard_eq_pow_finrank (K := k)
    _ = _ := by congr 1; omega
end LocalDensityMass
