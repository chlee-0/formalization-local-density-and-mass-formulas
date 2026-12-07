import LocalDensityMass.Invariants.SmoothEtaleResidueChart
import Mathlib.RingTheory.Unramified.LocalStructure

/-! A standard étale localization of the chosen chart on its whole residue fibre. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section07

universe u

variable {A B K : Type u} [CommRing A] [CommRing B] [Field K]
  [Algebra A B] [Algebra A K] [Algebra.FinitePresentation A B]

/-- Refine the given chart at the kernel of its full residue map. The standard
étale presentation uses the same polynomial algebra via the given map. The
further localization preserves the whole fibre over every local receiving map,
with coordinate evaluation given by literal restriction. -/
theorem exists_standardEtaleResidueRefinement {ι : Type u} [Finite ι]
    (i : MvPolynomial ι A →ₐ[A] B)
    (he : letI : Algebra (MvPolynomial ι A) B := i.toAlgebra
      Algebra.FormallyEtale (MvPolynomial ι A) B)
    (z : B →ₐ[A] K) :
    ∃ (f : B) (z' : Localization.Away f →ₐ[A] K),
      z f ≠ 0 ∧ z'.comp (Algebra.algHom A B (Localization.Away f)) = z ∧
      (letI : Algebra (MvPolynomial ι A) B := i.toAlgebra
       Algebra.IsStandardEtale (MvPolynomial ι A) (Localization.Away f)) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] (red : T →ₐ[A] K)
        [IsLocalHom red.toRingHom],
        ∃ e : {x : Localization.Away f →ₐ[A] T // red.comp x = z'} ≃
            {x : B →ₐ[A] T // red.comp x = z},
          ∀ x, (e x).val = x.val.comp (Algebra.algHom A B (Localization.Away f)) := by
  let P := MvPolynomial ι A
  let : Algebra P B := i.toAlgebra
  let : IsScalarTower A P B := IsScalarTower.of_algHom i
  let : Algebra.FormallyEtale P B := he
  let : Algebra.FinitePresentation P B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation A P B
  let : Algebra.Etale P B := {}
  let p := RingHom.ker z.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime z.toRingHom
  let : Algebra.IsEtaleAt P p := inferInstance
  obtain ⟨f, hf, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := P) p
  have hf' : z f ≠ 0 := hf
  let hu := isUnit_iff_ne_zero.mpr hf'
  let z' : Localization.Away f →ₐ[A] K := IsLocalization.Away.liftAlgHom f hu
  let j := Algebra.algHom A B (Localization.Away f)
  have hz : z'.comp j = z := by
    apply AlgHom.ext
    intro b
    exact IsLocalization.Away.lift_eq (S := Localization.Away f) f hu b
  refine ⟨f, z', hf', hz, hstd, ?_⟩
  intro T _ _ red _
  let e := awayChart_residueFibreEquiv red f z'
  let e' : {x : B →ₐ[A] T // red.comp x = z'.comp j} ≃
      {x : B →ₐ[A] T // red.comp x = z} :=
    Equiv.subtypeEquivRight (fun _ => by rw [hz])
  exact ⟨e.trans e', fun _ => rfl⟩

end LocalDensityMass.Manuscript.Section07
