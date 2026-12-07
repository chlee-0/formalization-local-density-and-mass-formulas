import LocalDensityMass.Invariants.EtaleResidueCylinders

/-! Integral centres for the finite points of a fixed étale residue chart. -/

noncomputable section

open IsLocalRing

namespace LocalDensityMass.Manuscript.Section07

universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- A finite point in a fixed formally étale chart lifts to an integral point
with the same first residue and the prescribed finite reduction. -/
theorem etaleChart_liftFinitePoint {ι T : Type u} [CommRing T] [Algebra A T]
    (I : Ideal A) [IsAdicComplete I A] (i : MvPolynomial ι A →ₐ[A] B)
    (he : letI : Algebra (MvPolynomial ι A) B := i.toAlgebra;
      Algebra.FormallyEtale (MvPolynomial ι A) B)
    (red : A →ₐ[A] T) (hs : Function.Surjective red)
    (q : T →ₐ[A] A ⧸ I ^ 1) (hq : IsNilpotent (RingHom.ker q.toRingHom))
    (hred : q.comp red = Ideal.Quotient.mkₐ A (I ^ 1))
    (z : B →ₐ[A] A ⧸ I ^ 1) (w : B →ₐ[A] T) (hw : q.comp w = z) :
    ∃ x : B →ₐ[A] A, (Ideal.Quotient.mkₐ A (I ^ 1)).comp x = z ∧ red.comp x = w := by
  choose v hv using fun j : ι => hs (w (i (MvPolynomial.X j)))
  have hres j : Ideal.Quotient.mk (I ^ 1) (v j) = z (i (MvPolynomial.X j)) := by
    calc
      _ = q (red (v j)) := (AlgHom.congr_fun hred (v j)).symm
      _ = q (w (i (MvPolynomial.X j))) := congrArg q (hv j)
      _ = _ := AlgHom.congr_fun hw _
  obtain ⟨x, hx, _⟩ := existsUnique_etaleCoordinateLift I i v z hres he
  have he' : letI : Algebra (MvPolynomial ι A) B := i.toAlgebra;
      Algebra.FormallyUnramified (MvPolynomial ι A) B := by
    let : Algebra (MvPolynomial ι A) B := i.toAlgebra
    let : Algebra.FormallyEtale (MvPolynomial ι A) B := he
    infer_instance
  have hxw : q.comp (red.comp x) = q.comp w := by
    rw [← AlgHom.comp_assoc, hred, hx.2, hw]
  refine ⟨x, hx.2, (etaleChart_nilpotentPoint_eq_iff i he' q hq (red.comp x) w hxw).mpr ?_⟩
  intro j
  exact (congrArg red (hx.1 j)).trans (hv j)

variable [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]

/-- In the same away chart, every point of a positive-depth quotient above the
specified residue has an integral centre. Both congruence ideals and the
reduction maps are retained. -/
theorem awayChart_liftFinitePoint {ι : Type u} (f : B)
    (i : MvPolynomial ι A →ₐ[A] Localization.Away f)
    (he : letI : Algebra (MvPolynomial ι A) (Localization.Away f) := i.toAlgebra;
      Algebra.FormallyEtale (MvPolynomial ι A) (Localization.Away f))
    (I : Ideal A) (hI : I = maximalIdeal A ^ 1)
    (z : B →ₐ[A] A ⧸ I) (z' : Localization.Away f →ₐ[A] A ⧸ I)
    (hz : z'.comp (Algebra.algHom A B (Localization.Away f)) = z)
    (r : ℕ) (hr : 0 < r) (J : Ideal A) (hJ : J = maximalIdeal A ^ r) (hJI : J ≤ I)
    (w : B →ₐ[A] A ⧸ J) (hw : (Ideal.Quotient.factorₐ A hJI).comp w = z) :
    ∃ x : B →ₐ[A] A, (Ideal.Quotient.mkₐ A I).comp x = z ∧
      (Ideal.Quotient.mkₐ A J).comp x = w := by
  subst I
  subst J
  let M := maximalIdeal A
  let red := Ideal.Quotient.mkₐ A (M ^ r)
  let first := Ideal.Quotient.mkₐ A (M ^ 1)
  let q : A ⧸ M ^ r →ₐ[A] A ⧸ M ^ 1 :=
    Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hr)
  let j := Algebra.algHom A B (Localization.Away f)
  let : (M ^ 1).IsMaximal := by rw [pow_one]; infer_instance
  let : Field (A ⧸ M ^ 1) := Ideal.Quotient.field _
  let : Nontrivial (A ⧸ M ^ r) := q.toRingHom.domain_nontrivial
  let : IsLocalRing (A ⧸ M ^ r) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hsurj : Function.Surjective q := by
    intro t
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  let : IsLocalHom q.toRingHom := IsLocalHom.of_surjective q.toRingHom hsurj
  let e := awayChart_residueFibreEquiv q f z'
  let w' := e.symm ⟨w, hw.trans hz.symm⟩
  have hwj : w'.val.comp j = w :=
    congrArg Subtype.val (e.apply_symm_apply ⟨w, hw.trans hz.symm⟩)
  have hnil : IsNilpotent (RingHom.ker q.toRingHom) := by
    refine ⟨r, ?_⟩
    change RingHom.ker (Ideal.Quotient.factor hJI) ^ r = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker,
      Ideal.mk_ker, pow_one]
  have hred : q.comp red = first := AlgHom.ext fun _ => rfl
  obtain ⟨y, hy, hyw⟩ := etaleChart_liftFinitePoint M i he red
    Ideal.Quotient.mk_surjective q hnil hred z' w'.val w'.property
  refine ⟨y.comp j, ?_, ?_⟩
  · change first.comp (y.comp j) = z
    rw [← AlgHom.comp_assoc, hy, hz]
  · change red.comp (y.comp j) = w
    rw [← AlgHom.comp_assoc, hyw, hwj]

end LocalDensityMass.Manuscript.Section07
