import LocalDensityMass.Invariants.EtaleResidueCylinders

/-! Coordinate evaluation on a fixed residue fibre over finite quotients. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section07

universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Evaluation of the chart coordinates is a bijection on the fibre
over a specified first residue point of a nilpotent receiving quotient. -/
def etaleChart_finiteResidueCoordinatesEquiv {ι T : Type u} [CommRing T] [Algebra A T]
    (I : Ideal A) [IsAdicComplete I A] (i : MvPolynomial ι A →ₐ[A] B)
    (he : letI : Algebra (MvPolynomial ι A) B := i.toAlgebra;
      Algebra.FormallyEtale (MvPolynomial ι A) B)
    (red : A →ₐ[A] T) (hs : Function.Surjective red)
    (q : T →ₐ[A] A ⧸ I ^ 1) (hq : IsNilpotent (RingHom.ker q.toRingHom))
    (hred : q.comp red = Ideal.Quotient.mkₐ A (I ^ 1))
    (z : B →ₐ[A] A ⧸ I ^ 1) :
    {w : B →ₐ[A] T // q.comp w = z} ≃
    {v : ι → T // ∀ j, q (v j) = z (i (MvPolynomial.X j))} := by
  let eval (w : {w : B →ₐ[A] T // q.comp w = z}) :
      {v : ι → T // ∀ j, q (v j) = z (i (MvPolynomial.X j))} :=
    ⟨fun j => w.val (i (MvPolynomial.X j)), fun j => AlgHom.congr_fun w.property _⟩
  refine Equiv.ofBijective eval ⟨?_, ?_⟩
  · intro x y hxy
    have he' : letI : Algebra (MvPolynomial ι A) B := i.toAlgebra;
        Algebra.FormallyUnramified (MvPolynomial ι A) B := by
      let : Algebra (MvPolynomial ι A) B := i.toAlgebra
      let : Algebra.FormallyEtale (MvPolynomial ι A) B := he
      infer_instance
    apply Subtype.ext
    apply (etaleChart_nilpotentPoint_eq_iff i he' q hq x.val y.val
      (x.property.trans y.property.symm)).mpr
    intro j
    exact congrFun (congrArg Subtype.val hxy) j
  · intro v
    choose a ha using fun j : ι => hs (v.val j)
    have hfirst j : Ideal.Quotient.mk (I ^ 1) (a j) = z (i (MvPolynomial.X j)) := by
      calc
        _ = q (red (a j)) := (AlgHom.congr_fun hred (a j)).symm
        _ = q (v.val j) := congrArg q (ha j)
        _ = _ := v.property j
    obtain ⟨x, hx, _⟩ := existsUnique_etaleCoordinateLift I i a z hfirst he
    have hxz : q.comp (red.comp x) = z := by
      rw [← AlgHom.comp_assoc, hred, hx.2]
    refine ⟨⟨red.comp x, hxz⟩, Subtype.ext (funext ?_)⟩
    intro j
    exact (congrArg red (hx.1 j)).trans (ha j)

/-- The same coordinate descriptions apply on the algebra. Each
coordinate is evaluated on the unique point of the chosen away chart. -/
theorem awayChart_finiteResidueCoordinates {ι T : Type u} [CommRing T] [Algebra A T]
    (I : Ideal A) [IsAdicComplete I A] (f : B)
    (i : MvPolynomial ι A →ₐ[A] Localization.Away f)
    (he : letI : Algebra (MvPolynomial ι A) (Localization.Away f) := i.toAlgebra;
      Algebra.FormallyEtale (MvPolynomial ι A) (Localization.Away f))
    (red : A →ₐ[A] T) (hs : Function.Surjective red)
    (q : T →ₐ[A] A ⧸ I ^ 1) [IsLocalHom q.toRingHom]
    (hq : IsNilpotent (RingHom.ker q.toRingHom))
    (hred : q.comp red = Ideal.Quotient.mkₐ A (I ^ 1))
    (z : B →ₐ[A] A ⧸ I ^ 1) (z' : Localization.Away f →ₐ[A] A ⧸ I ^ 1)
    (hz : z'.comp (Algebra.algHom A B (Localization.Away f)) = z) :
    ∃ (e : {w : B →ₐ[A] T // q.comp w = z} ≃
        {v : ι → T // ∀ j, q (v j) = z' (i (MvPolynomial.X j))}),
      ∀ (w : {w : B →ₐ[A] T // q.comp w = z}) (y : Localization.Away f →ₐ[A] T),
        y.comp (Algebra.algHom A B (Localization.Away f)) = w.val →
        ∀ j, (e w).val j = y (i (MvPolynomial.X j)) := by
  let j := Algebra.algHom A B (Localization.Away f)
  let a : {w : B →ₐ[A] T // q.comp w = z} ≃
      {w : B →ₐ[A] T // q.comp w = z'.comp j} :=
    Equiv.subtypeEquivRight (fun _ => by rw [hz])
  let b := awayChart_residueFibreEquiv q f z'
  let c := etaleChart_finiteResidueCoordinatesEquiv I i he red hs q hq hred z'
  refine ⟨(a.trans b.symm).trans c, ?_⟩
  intro w y hy k
  have hr : (b.symm (a w)).val.comp j = w.val :=
    congrArg Subtype.val (b.apply_symm_apply (a w))
  have h := awayChart_restrict_injective f (hr.trans hy.symm)
  change (b.symm (a w)).val (i (MvPolynomial.X k)) = _
  rw [h]

/-- The coordinate maps characterized by evaluation on the same away chart
commute with receiving-algebra maps over the fixed residue. -/
theorem awayChart_finiteCoordinates_natural {ι T U K : Type u}
    [CommRing T] [CommRing U] [CommRing K] [Algebra A T] [Algebra A U] [Algebra A K]
    (s : T →ₐ[A] U) (qT : T →ₐ[A] K) [IsLocalHom qT.toRingHom]
    (qU : U →ₐ[A] K) (hs : qU.comp s = qT)
    (f : B) (i : MvPolynomial ι A →ₐ[A] Localization.Away f)
    (z : B →ₐ[A] K) (z' : Localization.Away f →ₐ[A] K)
    (hz : z'.comp (Algebra.algHom A B (Localization.Away f)) = z)
    (eT : {w : B →ₐ[A] T // qT.comp w = z} → ι → T)
    (eU : {w : B →ₐ[A] U // qU.comp w = z} → ι → U)
    (hT : ∀ (w : {w : B →ₐ[A] T // qT.comp w = z}) (y : Localization.Away f →ₐ[A] T),
      y.comp (Algebra.algHom A B (Localization.Away f)) = w.val →
      ∀ j, eT w j = y (i (MvPolynomial.X j)))
    (hU : ∀ (w : {w : B →ₐ[A] U // qU.comp w = z}) (y : Localization.Away f →ₐ[A] U),
      y.comp (Algebra.algHom A B (Localization.Away f)) = w.val →
      ∀ j, eU w j = y (i (MvPolynomial.X j)))
    (w : {w : B →ₐ[A] T // qT.comp w = z}) :
    eU ⟨s.comp w.val, by rw [← AlgHom.comp_assoc, hs, w.property]⟩ =
      fun j => s (eT w j) := by
  let j := Algebra.algHom A B (Localization.Away f)
  let b := awayChart_residueFibreEquiv qT f z'
  let w' : {w : B →ₐ[A] T // qT.comp w = z'.comp j} := ⟨w.val, w.property.trans hz.symm⟩
  let y := (b.symm w').val
  have hy : y.comp j = w.val := congrArg Subtype.val (b.apply_symm_apply w')
  have hu : (s.comp y).comp j = s.comp w.val := by rw [AlgHom.comp_assoc, hy]
  funext k
  rw [hU _ (s.comp y) hu, hT w y hy]
  rfl

end LocalDensityMass.Manuscript.Section07
