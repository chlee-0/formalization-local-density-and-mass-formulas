import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ConjugationCentralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability

/-! # Torus centralizers as dynamic Levi subgroups (background for Milne 17.61(a))

Let `R` be a commutative ring, `H` a commutative Hopf algebra over `R`, `X` a commutative group,
`π : H →ₐc[R] R[X]` a bialgebra map (a homomorphism `D(X) → G`; no injectivity or surjectivity is
used) and `ψ : X →* Multiplicative ℤ` (a cocharacter `𝔾ₘ → D(X)`). The composite
`cocharacterOf π ψ : H →ₐc[R] R[T;T⁻¹]` is the cocharacter `λ` of `G` through `D(X)`.

* `leviDefiningHopfIdeal_le_centralizerHopfIdeal` (unconditional): the whole centralizer
 `C_G(D(X))` lies in the whole dynamic Levi subgroup `Z_G(λ)` of TauCeti. Contravariantly, the
 Levi Hopf ideal lies in the centralizer Hopf ideal.
* `centralizerHopfIdeal_eq_leviDefiningHopfIdeal` (CONDITIONAL intermediate): the two whole Hopf
 ideals are equal, given a generating set `S` of `H` (`Algebra.adjoin R S = ⊤`) of weight
 vectors of the conjugation action (`conjugationCoaction π s = single (w s) s`) such that
 `ψ (w s) ≠ 1` whenever `w s ≠ 1`. This is the statement `C_G(T) = Z_G(λ)` for a generic
 cocharacter `λ`.

Both statements are tested by points over every commutative `R`-algebra (reduced or not), through
the coefficient-ideal criterion `coefficientIdeal_conjugationCoaction_le_ker_iff` and
TauCeti's `quotientPointsSubgroup_leviDefiningHopfIdeal`. The comparison is the algebra map
`laurentCollapse : A[X] → A[T;T⁻¹]`, `single χ a ↦ a T^ψ(χ)`: it sends the universal point of
`D(X)` to TauCeti's generic point `λ(T)` and constants to constants.

No field, finite-type, smoothness, reducedness, reductivity or characteristic hypothesis is
used.
-/

open MonoidAlgebra WithConv TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u v

section Collapse

variable {R X : Type*} [CommRing R] [CommGroup X]

variable (R) in
/-- The collapse `A[X] → A[T;T⁻¹]` along `ψ : X →* ℤ`: `single χ a ↦ a • T^{ψ χ}`. -/
noncomputable def laurentCollapse (ψ : X →* Multiplicative ℤ) (A : Type*) [CommRing A]
    [Algebra R A] : MonoidAlgebra A X →ₐ[R] LaurentPolynomial A :=
  (MonoidAlgebra.lift A (LaurentPolynomial A) X
    ((AddMonoidAlgebra.of A ℤ).comp ψ)).restrictScalars R

theorem laurentCollapse_single (ψ : X →* Multiplicative ℤ) {A : Type*} [CommRing A]
    [Algebra R A] (χ : X) (a : A) :
    laurentCollapse R ψ A (single χ a) = a • LaurentPolynomial.T (ψ χ).toAdd := by
  rw [laurentCollapse, AlgHom.restrictScalars_apply, MonoidAlgebra.lift_single, MonoidHom.comp_apply,
    AddMonoidAlgebra.of_apply]
  rfl

/-- The collapse sends constants to constants. -/
theorem laurentCollapse_comp_constPoint (ψ : X →* Multiplicative ℤ) (A : Type*) [CommRing A]
    [Algebra R A] :
    (laurentCollapse R ψ A).comp (constPoint R X A) =
      IsScalarTower.toAlgHom R A (LaurentPolynomial A) := by
  refine AlgHom.ext fun a => ?_
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', laurentCollapse,
    AlgHom.restrictScalars_apply]
  exact AlgHom.commutes (MonoidAlgebra.lift A (LaurentPolynomial A) X
    ((AddMonoidAlgebra.of A ℤ).comp ψ)) a

/-- A Laurent monomial of nonzero degree is not a constant unless its coefficient is zero. -/
theorem eq_zero_of_smul_T_eq {A : Type*} [CommRing A] {n : ℤ} (hn : n ≠ 0) {a : A}
    (h : a • LaurentPolynomial.T n = a • (LaurentPolynomial.T 0 : LaurentPolynomial A)) :
    a = 0 := by
  have := congrArg (fun p : LaurentPolynomial A => p.coeff n) h
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  rw [this]
  simp [Ne.symm hn]

/-- **Generator test.** Two algebra maps into `A[X]` that agree after the collapse agree, if on
a generating set they are `single (w s) (g s)` and `single 1 (g s)` and `ψ` does not kill the
nontrivial weights `w s`. -/
theorem eq_of_laurentCollapse_comp_eq {H A : Type*} [CommRing H] [Algebra R H] [CommRing A]
    [Algebra R A] (ψ : X →* Multiplicative ℤ) (F₁ F₂ : H →ₐ[R] MonoidAlgebra A X)
    (h : (laurentCollapse R ψ A).comp F₁ = (laurentCollapse R ψ A).comp F₂)
    (S : Set H) (hS : Algebra.adjoin R S = ⊤) (w : H → X) (g : H → A)
    (hF₁ : ∀ s ∈ S, F₁ s = single (w s) (g s)) (hF₂ : ∀ s ∈ S, F₂ s = single 1 (g s))
    (hψ : ∀ s ∈ S, w s ≠ 1 → ψ (w s) ≠ 1) : F₁ = F₂ := by
  refine AlgHom.ext_of_adjoin_eq_top hS fun s hs => ?_
  by_cases hw : w s = 1
  · rw [hF₁ s hs, hF₂ s hs, hw]
  · have hs' := congrArg (fun F : H →ₐ[R] LaurentPolynomial A => F s) h
    simp only [AlgHom.comp_apply, hF₁ s hs, hF₂ s hs, laurentCollapse_single, map_one,
      toAdd_one] at hs'
    have hn : (ψ (w s)).toAdd ≠ 0 := fun e =>
      hψ s hs hw (by rw [← ofAdd_toAdd (ψ (w s)), e, ofAdd_zero])
    have h0 : g s = 0 := eq_zero_of_smul_T_eq hn hs'
    rw [hF₁ s hs, hF₂ s hs, h0, single_zero, single_zero]

/-- `mapAlgHom` on a single. -/
theorem mapAlgHom_single' {H A : Type*} [CommRing H] [Algebra R H] [CommRing A] [Algebra R A]
    (g : H →ₐ[R] A) (χ : X) (h : H) :
    MonoidAlgebra.mapAlgHom X g (single χ h) = single χ (g h) := by
  apply MonoidAlgebra.coeff_injective
  ext ψ
  simp [MonoidAlgebra.coeff_single]

end Collapse

section Cocharacter

variable {R : Type u} {H : Type v} {X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X]

/-- **The cocharacter of `G` through `D(X)`** attached to `ψ : X →* ℤ`. -/
noncomputable def cocharacterOf (π : H →ₐc[R] MonoidAlgebra R X) (ψ : X →* Multiplicative ℤ) :
    H →ₐc[R] LaurentPolynomial R :=
  (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm.toBialgHom.comp
    ((MonoidAlgebra.mapDomainBialgHom R ψ).comp π)

/-- On `R[X]`, evaluating the cocharacter at the generic unit is the collapse of the universal
point of `D(X)`. -/
theorem laurentEval_comp_eq_laurentCollapse_comp (ψ : X →* Multiplicative ℤ) (A : Type*)
    [CommRing A] [Algebra R A] :
    (laurentEval (R := R) (LaurentPolynomial.genericUnit A)).comp
        (((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm :
            MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] LaurentPolynomial R).comp
          (MonoidAlgebra.mapDomainBialgHom R ψ : MonoidAlgebra R X →ₐ[R] _)) =
      (laurentCollapse R ψ A).comp (charPoint R X A) := by
  classical
  apply MonoidAlgebra.algHom_ext
  · intro m
    have he : ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm :
        MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] LaurentPolynomial R)
          (MonoidAlgebra.single (ψ m) (1 : R)) = LaurentPolynomial.T (ψ m).toAdd := by
      change (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm
          (MonoidAlgebra.single (ψ m) (1 : R)) = LaurentPolynomial.T (ψ m).toAdd
      have h1 : AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
          (LaurentPolynomial.T (ψ m).toAdd) = MonoidAlgebra.single (ψ m) (1 : R) := by
        rw [LaurentPolynomial.T, AddMonoidAlgebra.toMultiplicativeBialgEquiv_single, ofAdd_toAdd]
      rw [← h1]
      exact (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm_apply_apply _
    have hm : (MonoidAlgebra.mapDomainBialgHom R ψ : MonoidAlgebra R X →ₐ[R] _)
        (MonoidAlgebra.single m (1 : R)) = MonoidAlgebra.single (ψ m) (1 : R) :=
      MonoidAlgebra.mapDomainBialgHom_single ψ m (1 : R)
    simp only [AlgHom.comp_apply]
    rw [hm, he, laurentEval_T, LaurentPolynomial.genericUnit_zpow_val, charPoint_single,
      map_one, laurentCollapse_single, one_smul]
  · exact Subsingleton.elim _ _

/-- **The generic point of the cocharacter** is the collapse of the universal point of `D(X)`,
over every value algebra. -/
theorem genericPoint_cocharacterOf (π : H →ₐc[R] MonoidAlgebra R X)
    (ψ : X →* Multiplicative ℤ) (A : Type*) [CommRing A] [Algebra R A] :
    Cocharacter.genericPoint A (cocharacterOf π ψ) =
      toConv ((laurentCollapse R ψ A).comp
        ((charPoint R X A).comp (π : H →ₐ[R] MonoidAlgebra R X))) := by
  rw [Cocharacter.genericPoint_eq_pointsHom, Cocharacter.pointsHom_apply,
    BialgHom.mapDomain_apply, ofConv_toConv]
  refine congrArg toConv (AlgHom.ext fun h => ?_)
  exact congrArg (fun f : MonoidAlgebra R X →ₐ[R] LaurentPolynomial A => f (π h))
    (laurentEval_comp_eq_laurentCollapse_comp ψ A)

/-- Constant points are the collapse of constant points. -/
theorem constPoint_eq_laurentCollapse (ψ : X →* Multiplicative ℤ) {A : Type*} [CommRing A]
    [Algebra R A] (g : H →ₐ[R] A) :
    Cocharacter.constPoint A (toConv g) =
      toConv ((laurentCollapse R ψ A).comp ((constPoint R X A).comp g)) := by
  rw [Cocharacter.constPoint_apply, ofConv_toConv, ← AlgHom.comp_assoc,
    laurentCollapse_comp_constPoint]

variable (π : H →ₐc[R] MonoidAlgebra R X) (ψ : X →* Multiplicative ℤ)

/-- **Points: `C_G(D(X)) ⊆ Z_G(λ)`.** A point commuting with the universal point of `D(X)` lies in
the dynamic Levi subgroup, over every value algebra. -/
theorem mem_levi_of_commute {A : Type*} [CommRing A] [Algebra R A] (g : H →ₐ[R] A)
    (hc : Commute (toConv ((charPoint R X A).comp (π : H →ₐ[R] MonoidAlgebra R X)))
      (toConv ((constPoint R X A).comp g))) :
    toConv g ∈ Cocharacter.levi A (cocharacterOf π ψ) := by
  have hc' := hc.map (postComp (H := H) (laurentCollapse R ψ A))
  simp only [postComp_apply] at hc'
  rw [Cocharacter.mem_levi_iff, Cocharacter.conjugate_apply, genericPoint_cocharacterOf,
    constPoint_eq_laurentCollapse ψ g, hc'.eq, mul_inv_cancel_right]

/-- **Points: `Z_G(λ) ⊆ C_G(D(X))` for a generic `λ`** (conditional on the generating set). -/
theorem commute_of_mem_levi {A : Type*} [CommRing A] [Algebra R A] (g : H →ₐ[R] A)
    (hg : toConv g ∈ Cocharacter.levi A (cocharacterOf π ψ))
    (S : Set H) (hS : Algebra.adjoin R S = ⊤) (w : H → X)
    (hw : ∀ s ∈ S, conjugationCoaction π s = single (w s) s)
    (hψ : ∀ s ∈ S, w s ≠ 1 → ψ (w s) ≠ 1) :
    Commute (toConv ((charPoint R X A).comp (π : H →ₐ[R] MonoidAlgebra R X)))
      (toConv ((constPoint R X A).comp g)) := by
  classical
  rw [← mapAlgHom_comp_eq_iff_commute π g]
  -- the defining relation of the conjugation action, evaluated at `g`
  have hrel : toConv ((MonoidAlgebra.mapAlgHom X g).comp (conjugationCoaction π)) *
        toConv ((charPoint R X A).comp (π : H →ₐ[R] MonoidAlgebra R X)) =
      toConv ((charPoint R X A).comp (π : H →ₐ[R] MonoidAlgebra R X)) *
        toConv ((constPoint R X A).comp g) := by
    have key := postComp_relation π (MonoidAlgebra.mapAlgHom X g)
    rw [← AlgHom.comp_assoc, mapAlgHom_comp_charPoint, mapAlgHom_comp_constPoint] at key
    exact key
  -- push it to `A[T;T⁻¹]`, where it becomes conjugation by the generic point
  have hrel' := congrArg (postComp (H := H) (laurentCollapse R ψ A)) hrel
  simp only [map_mul, postComp_apply] at hrel'
  rw [← genericPoint_cocharacterOf π ψ A, ← constPoint_eq_laurentCollapse ψ g] at hrel'
  have hlevi := Cocharacter.mem_levi_iff.mp hg
  rw [Cocharacter.conjugate_apply, mul_inv_eq_iff_eq_mul] at hlevi
  rw [hlevi] at hrel'
  have hΦ : (laurentCollapse R ψ A).comp
        ((MonoidAlgebra.mapAlgHom X g).comp (conjugationCoaction π)) =
      (laurentCollapse R ψ A).comp ((constPoint R X A).comp g) := by
    have := mul_right_cancel hrel'
    rw [constPoint_eq_laurentCollapse ψ g] at this
    exact congrArg ofConv this
  have hF := eq_of_laurentCollapse_comp_eq ψ _ _ hΦ S hS w g
    (fun s hs => by rw [AlgHom.comp_apply, hw s hs, mapAlgHom_single'])
    (fun s hs => by rw [AlgHom.comp_apply, constPoint_apply]) hψ
  intro h
  have := congrArg (fun F : H →ₐ[R] MonoidAlgebra A X => F h) hF
  simpa only [AlgHom.comp_apply, constPoint_apply] using this

/-- **`C_G(D(X)) ⊆ Z_G(λ)`** as whole closed subgroup schemes. -/
theorem leviDefiningHopfIdeal_le_centralizerHopfIdeal :
    Cocharacter.leviDefiningHopfIdeal (cocharacterOf π ψ) ≤ BialgHom.centralizerHopfIdeal π := by
  classical
  let I := BialgHom.centralizerHopfIdeal π
  let A : CommAlgCat.{v} R := CommAlgCat.of R (H ⧸ I.toIdeal)
  let q : H →ₐ[R] A := Ideal.Quotient.mkₐ R I.toIdeal
  have hq : (BialgHom.centralizerHopfIdeal π).toIdeal ≤ RingHom.ker q :=
    (Ideal.Quotient.mkₐ_ker R I.toIdeal).ge
  have hc := (coefficientIdeal_conjugationCoaction_le_ker_iff π q).mp
    ((coefficientIdeal_le_ker_iff_centralizerHopfIdeal_le_ker π q).mpr hq)
  have hlevi := mem_levi_of_commute π ψ q hc
  have hmem : toConv q ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
      (Cocharacter.leviDefiningHopfIdeal (cocharacterOf π ψ)) A := by
    rw [Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal]
    exact hlevi
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hmem
  intro x hx
  exact TauCeti.HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hmem x hx))

/-- **`C_G(D(X)) = Z_G(λ)` for a generic cocharacter**, as whole
Hopf ideals, given a generating set of weight vectors on whose nontrivial weights `ψ` is
nontrivial. -/
theorem centralizerHopfIdeal_eq_leviDefiningHopfIdeal
    (S : Set H) (hS : Algebra.adjoin R S = ⊤) (w : H → X)
    (hw : ∀ s ∈ S, conjugationCoaction π s = single (w s) s)
    (hψ : ∀ s ∈ S, w s ≠ 1 → ψ (w s) ≠ 1) :
    BialgHom.centralizerHopfIdeal π = Cocharacter.leviDefiningHopfIdeal (cocharacterOf π ψ) := by
  classical
  refine le_antisymm ?_ (leviDefiningHopfIdeal_le_centralizerHopfIdeal π ψ)
  let J := Cocharacter.leviDefiningHopfIdeal (cocharacterOf π ψ)
  let A : CommAlgCat.{v} R := CommAlgCat.of R (H ⧸ J.toIdeal)
  let q : H →ₐ[R] A := Ideal.Quotient.mkₐ R J.toIdeal
  have hmem : toConv q ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
      J A := by
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (TauCeti.HopfIdeal.mem_toIdeal.mpr hx)
  have hlevi : toConv q ∈ Cocharacter.levi A (cocharacterOf π ψ) := by
    rw [← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal]
    exact hmem
  have hc := commute_of_mem_levi π ψ q hlevi S hS w hw hψ
  have hq := (coefficientIdeal_le_ker_iff_centralizerHopfIdeal_le_ker π q).mp
    ((coefficientIdeal_conjugationCoaction_le_ker_iff π q).mpr hc)
  intro x hx
  have hx0 : x ∈ RingHom.ker q := hq (TauCeti.HopfIdeal.mem_toIdeal.mpr hx)
  rw [RingHom.mem_ker] at hx0
  exact TauCeti.HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx0)

end Cocharacter

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
