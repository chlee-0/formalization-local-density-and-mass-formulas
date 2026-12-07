import LocalDensityMass.Invariants.SmoothStageCylinderUniformity
import LocalDensityMass.Invariants.EtaleFiniteResidueLift

/-! Finite parameter tuples on the finer fibres of a cylinder. -/

noncomputable section

open IsLocalRing
open LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

universe u

private theorem existsEquiv_of_surjective_sameFibres {X Y Z : Type*}
    (p : X → Y) (q : X → Z) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ E : Y ≃ Z, ∀ x, E (p x) = q x := by
  classical
  choose a ha using hp
  let E (y : Y) := q (a y)
  have hE (x : X) : E (p x) = q x := (h _ _).mp (ha (p x))
  have hbij : Function.Bijective E := by
    constructor
    · intro y z hyz
      exact (ha y).symm.trans (((h (a y) (a z)).mpr hyz).trans (ha z))
    · intro z
      obtain ⟨x, rfl⟩ := hq z
      exact ⟨p x, hE x⟩
  exact ⟨Equiv.ofBijective E hbij, hE⟩


variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- The same centered parametrization descends to the entire finite point fibre at each extra depth, compatibly with both reductions. -/
theorem density_smoothStageCylinderFiniteParameters
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (z : (L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer 1) :
    let B := (L.geometricDilatationStage D m).carrier
    let d := n * (n - 1) / 2
    let b := L.integralInvariantBasis D m hm
    let J (r : ℕ) := Ideal.span ({D.uniformizer ^ r} : Set A)
    let R := CongruenceRing D.uniformizer
    let red (r : ℕ) : A →ₐ[A] R r := Ideal.Quotient.mkₐ A (J r)
    let s := D.densityQuotientReductionLE
    let P := {x : B →ₐ[A] A // (red 1).comp x = z}
    let Pr (r : ℕ) (hr : 0 < r) := {w : B →ₐ[A] R r // (s 1 r hr).comp w = z}
    ∃ (f : B) (i : MvPolynomial (ULift.{u} (Fin d)) A →ₐ[A] Localization.Away f)
      (z' : Localization.Away f →ₐ[A] R 1),
      z f ≠ 0 ∧ z'.comp (Algebra.algHom A B (Localization.Away f)) = z ∧
      (letI : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) :=
        i.toAlgebra; Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) A)
          (Localization.Away f)) ∧
      (∃ (ea : ULift.{u} (Fin d) ≃ Fin d)
        (c : Module.Basis (ULift.{u} (Fin d)) (Localization.Away f) Ω[Localization.Away f⁄A]),
        (∀ j, c j = KaehlerDifferential.D A (Localization.Away f) (i (MvPolynomial.X j))) ∧
          IsUnit (((awayChart_cotangentBasis b f).reindex ea.symm).det c)) ∧
      let C := {v : ULift.{u} (Fin d) → A // ∀ j, red 1 (v j) = z' (i (MvPolynomial.X j))}
      let Cr (r : ℕ) (hr : 0 < r) :=
        {v : ULift.{u} (Fin d) → R r // ∀ j, s 1 r hr (v j) = z' (i (MvPolynomial.X j))}
      ∃ (e : P ≃ C) (er : ∀ r hr, Pr r hr ≃ Cr r hr),
        (∀ (x : P) (y : Localization.Away f →ₐ[A] A),
          y.comp (Algebra.algHom A B (Localization.Away f)) = x.val →
          ∀ j, (e x).val j = y (i (MvPolynomial.X j))) ∧
        (∀ r hr (w : Pr r hr) (y : Localization.Away f →ₐ[A] R r),
          y.comp (Algebra.algHom A B (Localization.Away f)) = w.val →
          ∀ j, (er r hr w).val j = y (i (MvPolynomial.X j))) ∧
        ∀ (r : ℕ) (hr : 0 < r) (w : Pr r hr),
          let Fibre := {x : P // (red r).comp x.val = w.val}
          let Fine (a : ℕ) := {y : B →ₐ[A] R (r + a) //
            (s r (r + a) (Nat.le_add_right r a)).comp y = w.val}
          let V := ULift.{u} (Fin d) → A
          ∀ x : Fibre, ∃ (N : V ≃ Fibre) (E : ∀ a, (ULift.{u} (Fin d) → R a) ≃ Fine a),
            N 0 = x ∧
            (∀ v j, (e (N v).val).val j = (e x.val).val j + D.uniformizer ^ r * v j) ∧
            (∀ a (v : V), (E a (fun j => red a (v j))).val = (red (r + a)).comp (N v).val.val) ∧
            ∀ (a t : ℕ) (h : a ≤ t) (v : ULift.{u} (Fin d) → R t),
              (s (r + a) (r + t) (Nat.add_le_add_left h r)).comp (E t v).val =
                (E a (fun j => s a t h (v j))).val := by
  intro B d b J R red s P Pr
  obtain ⟨f, i, z', hf, hz, he, hb, e, er, heval, hEval, center⟩ :=
    L.density_smoothStageCylinderUniformEquiv D m hm z
  refine ⟨f, i, z', hf, hz, he, hb, e, er, heval, hEval, ?_⟩
  intro r hr w Fibre Fine V x
  obtain ⟨U, hzero, hcoord, hshift⟩ := center r hr w x
  let : UniformSpace V := reductionUniformSpace
    (fun a : {k : ℕ // 0 < k} => fun v : V => fun j => red a.val (v j))
  let : UniformSpace Fibre := reductionUniformSpace
    (fun a : {k : ℕ // 0 < k} => fun y : Fibre => (red a.val).comp y.val.val)
  let N : V ≃ Fibre := U.toEquiv
  have hJ (k : ℕ) : J k = maximalIdeal A ^ k := by
    change Ideal.span ({D.uniformizer ^ k} : Set A) = maximalIdeal A ^ k
    rw [D.uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hcomp (j k : ℕ) (h : j ≤ k) (g : B →ₐ[A] A) :
      (s j k h).comp ((red k).comp g) = (red j).comp g :=
    AlgHom.ext fun _ => rfl
  let recv (a : ℕ) (y : Fibre) : Fine a :=
    ⟨(red (r + a)).comp y.val.val,
      (hcomp r (r + a) (Nat.le_add_right r a) y.val.val).trans y.property⟩
  have hrecv (a : ℕ) : Function.Surjective (recv a) := by
    intro y
    have ha : 0 < r + a := by omega
    have hJI : J (r + a) ≤ J 1 := by
      rw [hJ, hJ]
      exact Ideal.pow_le_pow_right ha
    have hFactor : (s 1 r hr).comp (s r (r + a) (Nat.le_add_right r a)) = s 1 (r + a) ha := by
      apply AlgHom.ext
      intro t
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective t
      rfl
    have hfirst : (s 1 (r + a) ha).comp y.val = z := by
      rw [← hFactor, AlgHom.comp_assoc, y.property]
      exact w.property
    obtain ⟨v, hv, hy⟩ := awayChart_liftFinitePoint f i he (J 1) (hJ 1) z z' hz
      (r + a) ha (J (r + a)) (hJ (r + a)) hJI y.val hfirst
    have hw : (red r).comp v = w.val :=
      ((hcomp r (r + a) (Nat.le_add_right r a) v).symm.trans
        (congrArg ((s r (r + a) (Nat.le_add_right r a)).comp) hy)).trans y.property
    exact ⟨⟨⟨v, hv⟩, hw⟩, Subtype.ext hy⟩
  let param (a : ℕ) (v : V) : ULift.{u} (Fin d) → R a := fun j => red a (v j)
  have hparam (a : ℕ) : Function.Surjective (param a) := by
    intro v
    choose t ht using fun j => Ideal.Quotient.mk_surjective (v j)
    exact ⟨t, funext ht⟩
  have descend (a : ℕ) : ∃ E : (ULift.{u} (Fin d) → R a) ≃ Fine a,
      ∀ v, E (param a v) = recv a (N v) := by
    apply existsEquiv_of_surjective_sameFibres (param a) (recv a ∘ N) (hparam a)
      ((hrecv a).comp N.surjective)
    intro v t
    rw [Subtype.ext_iff]
    exact funext_iff.trans (hshift a v t).symm
  choose E hE using descend
  have hEvalE (a : ℕ) (v : V) : (E a (param a v)).val = (red (r + a)).comp (N v).val.val :=
    congrArg Subtype.val (hE a v)
  refine ⟨N, E, hzero, hcoord, hEvalE, ?_⟩
  intro a t h v
  obtain ⟨u, rfl⟩ := hparam t v
  change (s (r + a) (r + t) (Nat.add_le_add_left h r)).comp (E t (param t u)).val =
    (E a (param a u)).val
  rw [hEvalE t u, hEvalE a u]
  exact hcomp _ _ _ _

end LocalDensityMass.BasedLattice
