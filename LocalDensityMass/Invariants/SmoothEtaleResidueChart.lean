import LocalDensityMass.Invariants.CompleteEtaleResidueLift
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Determinant

/-! Algebraic coordinates on a whole residue fibre of a smooth affine model. -/

noncomputable section

open IsLocalRing KaehlerDifferential
open scoped TensorProduct

namespace LocalDensityMass.Manuscript.Section07

universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Restriction from an away localization determines the whole algebra map. -/
theorem awayChart_restrict_injective {T : Type u} [CommRing T] [Algebra A T] (f : B) :
    Function.Injective (fun x : Localization.Away f →ₐ[A] T =>
      x.comp (Algebra.algHom A B (Localization.Away f))) :=
  fun _ _ h => IsLocalization.algHom_ext (Submonoid.powers f) h

/-- Restriction identifies the localized and fibres. A point reducing to
the prescribed residue sends the chart denominator to a unit. -/
def awayChart_residueFibreEquiv {T K : Type u} [CommRing T] [CommRing K]
    [Algebra A T] [Algebra A K] (red : T →ₐ[A] K) [IsLocalHom red.toRingHom]
    (f : B) (z : Localization.Away f →ₐ[A] K) :
    {x : Localization.Away f →ₐ[A] T // red.comp x = z} ≃
    {x : B →ₐ[A] T // red.comp x = z.comp (Algebra.algHom A B (Localization.Away f))} := by
  let j := Algebra.algHom A B (Localization.Away f)
  let restrict (x : {x : Localization.Away f →ₐ[A] T // red.comp x = z}) :
      {x : B →ₐ[A] T // red.comp x = z.comp j} :=
    ⟨x.val.comp j, by rw [← AlgHom.comp_assoc, x.property]⟩
  refine Equiv.ofBijective restrict ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (awayChart_restrict_injective f (congrArg Subtype.val h))
  · intro x
    have hu : IsUnit (x.val f) := by
      apply isUnit_of_map_unit red.toRingHom
      change IsUnit ((red.comp x.val) f)
      rw [x.property]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).map z
    let y : Localization.Away f →ₐ[A] T := IsLocalization.Away.liftAlgHom f hu
    have hy : y.comp j = x.val := by
      ext b
      exact IsLocalization.Away.lift_eq f hu b
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    apply awayChart_restrict_injective f
    change (red.comp y).comp j = z.comp j
    rw [AlgHom.comp_assoc, hy, x.property]

section Smooth

variable [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [Algebra.Smooth A B]

set_option maxHeartbeats 800000 in
/-- At the kernel of the given residue point, choose a polynomial chart of the
algebra. Its coordinates identify the full integral residue fibre with
the product of the prescribed coordinate residue classes. -/
theorem smoothEtaleResidueChart_exists
    (z : B →ₐ[A] A ⧸ maximalIdeal A ^ 1) :
    ∃ (f : B) (d : ℕ) (i : MvPolynomial (ULift.{u} (Fin d)) A →ₐ[A] Localization.Away f)
      (z' : Localization.Away f →ₐ[A] A ⧸ maximalIdeal A ^ 1),
      z f ≠ 0 ∧ z'.comp (Algebra.algHom A B (Localization.Away f)) = z ∧
      (letI : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) := i.toAlgebra;
        Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f)) ∧
      ∃ (e : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A (maximalIdeal A ^ 1)).comp x = z} ≃
          {v : ULift.{u} (Fin d) → A // ∀ j, Ideal.Quotient.mk (maximalIdeal A ^ 1) (v j) =
            z' (i (MvPolynomial.X j))}),
        ∀ (x : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A (maximalIdeal A ^ 1)).comp x = z})
          (y : Localization.Away f →ₐ[A] A),
          y.comp (Algebra.algHom A B (Localization.Away f)) = x.val →
          ∀ j, (e x).val j = y (i (MvPolynomial.X j)) := by
  let J := maximalIdeal A ^ 1
  have hJ : J = maximalIdeal A := pow_one _
  let : J.IsMaximal := hJ ▸ inferInstanceAs ((maximalIdeal A).IsMaximal)
  let : Field (A ⧸ J) := Ideal.Quotient.field J
  let p := RingHom.ker z.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime z.toRingHom
  obtain ⟨f, hf, hs⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth A p
  obtain ⟨d, φ, hφ, hEtale⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (f := algebraMap A (Localization.Away f))
    (RingHom.isStandardSmooth_algebraMap.mpr hs)
  let i₀ : MvPolynomial (Fin d) A →ₐ[A] Localization.Away f :=
    { φ with commutes' := fun a => RingHom.congr_fun hφ a }
  let ren : MvPolynomial (ULift.{u} (Fin d)) A ≃ₐ[A] MvPolynomial (Fin d) A :=
    MvPolynomial.renameEquiv A Equiv.ulift
  let i := i₀.comp ren.toAlgHom
  have hᵢ : i.toRingHom.Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective ren.bijective) hEtale
  have he : letI : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) := i.toAlgebra;
      Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) := by
    let : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) := i.toAlgebra
    let : Algebra.Etale (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) :=
      hᵢ.toAlgebra
    infer_instance
  have hf' : z f ≠ 0 := hf
  have hu : IsUnit (z f) := isUnit_iff_ne_zero.mpr hf'
  let z' : Localization.Away f →ₐ[A] A ⧸ J := IsLocalization.Away.liftAlgHom f hu
  let j := Algebra.algHom A B (Localization.Away f)
  have hz' : z'.comp j = z := by
    apply AlgHom.ext
    intro b
    exact IsLocalization.Away.lift_eq (S := Localization.Away f) f hu b
  let red := Ideal.Quotient.mkₐ A J
  let : IsLocalHom red.toRingHom := by
    constructor
    intro a ha
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hm
    have hzero : red a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.symm ▸ hm)
    exact ha.ne_zero hzero
  let e₁ := awayChart_residueFibreEquiv red f z'
  let e₂ := etaleResidueCoordinatesEquiv (maximalIdeal A) i z' he
  let e₀ : {x : B →ₐ[A] A // red.comp x = z} ≃
      {x : B →ₐ[A] A // red.comp x = z'.comp j} :=
    Equiv.subtypeEquivRight (fun _ => by rw [hz'])
  refine ⟨f, d, i, z', hf', hz', he, (e₀.trans e₁.symm).trans e₂, ?_⟩
  intro x y hy k
  have hy' : ((e₁.symm (e₀ x)).val).comp j = x.val :=
    congrArg Subtype.val (e₁.apply_symm_apply (e₀ x))
  have h : (e₁.symm (e₀ x)).val = y :=
    awayChart_restrict_injective f (hy'.trans hy.symm)
  change (e₁.symm (e₀ x)).val (i (MvPolynomial.X k)) = _
  rw [h]

end Smooth

/-- The basis on the localization is the scalar extension of the given
cotangent basis, carried through the canonical comparison for localization. -/
def awayChart_cotangentBasis {r : ℕ} (b : Module.Basis (Fin r) B Ω[B⁄A]) (f : B) :
    Module.Basis (Fin r) (Localization.Away f) Ω[Localization.Away f⁄A] := by
  let : Algebra.FormallyEtale B (Localization.Away f) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f)
  exact (b.baseChange (Localization.Away f)).map
    (tensorKaehlerEquivOfFormallyEtale A B (Localization.Away f))

/-- The coordinate differentials form a basis on the chart. Its index
type has the same cardinality as the given cotangent frame. The
determinant from that frame to the coordinate frame is a unit on the chart. -/
theorem awayChart_cotangentComparison {d r : ℕ} (b : Module.Basis (Fin r) B Ω[B⁄A])
    (f : B) [Nontrivial (Localization.Away f)]
    (i : MvPolynomial (ULift.{u} (Fin d)) A →ₐ[A] Localization.Away f)
    (he : letI : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) :=
      i.toAlgebra; Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f)) :
    d = r ∧
      ∃ (e : ULift.{u} (Fin d) ≃ Fin r)
        (c : Module.Basis (ULift.{u} (Fin d)) (Localization.Away f) Ω[Localization.Away f⁄A]),
        (∀ j, c j = D A (Localization.Away f) (i (MvPolynomial.X j))) ∧
        IsUnit (((awayChart_cotangentBasis b f).reindex e.symm).det c) := by
  let P := MvPolynomial (ULift.{u} (Fin d)) A
  let C := Localization.Away f
  let : Algebra P C := i.toAlgebra
  let : IsScalarTower A P C := IsScalarTower.of_algHom i
  let : Algebra.FormallyEtale P C := he
  let E := tensorKaehlerEquivOfFormallyEtale A P C
  let c := ((mvPolynomialBasis A (ULift.{u} (Fin d))).baseChange C).map E
  let b' := awayChart_cotangentBasis b f
  let e := c.indexEquiv b'
  have hd : d = r := by
    simpa only [Fintype.card_ulift, Fintype.card_fin] using Fintype.card_congr e
  refine ⟨hd, e, c, ?_, (b'.reindex e.symm).isUnit_det c⟩
  intro j
  change E (((mvPolynomialBasis A (ULift.{u} (Fin d))).baseChange C) j) = _
  rw [Module.Basis.baseChange_apply, mvPolynomialBasis_apply]
  apply E.symm.injective
  rw [E.symm_apply_apply]
  exact (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap A P C (MvPolynomial.X j)).symm

/-- An integral residue fibre for any presentation of the first residue ideal
has coordinates indexed by the rank of the given frame. The coordinate basis has unit determinant relative to that frame on the chart. -/
theorem smoothEtaleResidueChart_of_basis
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [Algebra.Smooth A B]
    {r : ℕ} (b : Module.Basis (Fin r) B Ω[B⁄A])
    (I : Ideal A) (hI : I = maximalIdeal A ^ 1) (z : B →ₐ[A] A ⧸ I) :
    ∃ (f : B) (i : MvPolynomial (ULift.{u} (Fin r)) A →ₐ[A] Localization.Away f)
      (z' : Localization.Away f →ₐ[A] A ⧸ I),
      z f ≠ 0 ∧ z'.comp (Algebra.algHom A B (Localization.Away f)) = z ∧
      (letI : Algebra (MvPolynomial (ULift.{u} (Fin r)) A) (Localization.Away f) :=
        i.toAlgebra; Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin r)) A)
          (Localization.Away f)) ∧
      (∃ (e : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z} ≃
          {v : ULift.{u} (Fin r) → A // ∀ j, Ideal.Quotient.mk I (v j) =
            z' (i (MvPolynomial.X j))}),
        ∀ (x : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z})
          (y : Localization.Away f →ₐ[A] A),
          y.comp (Algebra.algHom A B (Localization.Away f)) = x.val →
          ∀ j, (e x).val j = y (i (MvPolynomial.X j))) ∧
      ∃ (e : ULift.{u} (Fin r) ≃ Fin r)
        (c : Module.Basis (ULift.{u} (Fin r)) (Localization.Away f) Ω[Localization.Away f⁄A]),
        (∀ j, c j = D A (Localization.Away f) (i (MvPolynomial.X j))) ∧
        IsUnit (((awayChart_cotangentBasis b f).reindex e.symm).det c) := by
  subst I
  obtain ⟨f, d, i, z', hf, hz', he, hcoord⟩ := smoothEtaleResidueChart_exists z
  let : (maximalIdeal A ^ 1).IsMaximal := by rw [pow_one]; infer_instance
  let : Field (A ⧸ maximalIdeal A ^ 1) := Ideal.Quotient.field _
  let : Nontrivial (Localization.Away f) := z'.toRingHom.domain_nontrivial
  obtain ⟨hd, hb⟩ := awayChart_cotangentComparison b f i he
  subst d
  exact ⟨f, i, z', hf, hz', he, hcoord, hb⟩

end LocalDensityMass.Manuscript.Section07
