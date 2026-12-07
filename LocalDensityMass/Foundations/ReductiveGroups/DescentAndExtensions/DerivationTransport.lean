import LocalDensityMass.Foundations.Smoothness.LocalCotangentCriterion
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Derivation transport for the big cell (background for Milne 17.61(a))

* `quotientDerivation`: a derivation zero on an ideal `I` descends to `H ⧸ I`.
* `tensorDerivation`: derivations `D₁` of `A₁` and `D₂` of `A₂` give the derivation
  `a ⊗ b ↦ b • D₁ a + a • D₂ b` of `A₁ ⊗[R] A₂`.
* `exists_derivation_extend_of_formallyEtale`: derivations extend along formally étale maps
  (for example localizations).
* `exists_derivation_comp_bigCellComul`: for a commutative `R`-bialgebra `H`, ideals `I₁, I₂`
  inside the kernel of the counit, `μ* = (mk₁ ⊗ mk₂) ∘ Δ`, and derivations `D₁, D₂` along the
  counit zero on `I₁, I₂`, some derivation `D'` along `ε ⊗ ε` satisfies `D' ∘ μ* = D₁ + D₂`.
* `formallySmooth_localization_of_derivation_lift`: the cotangent criterion at the local ring
  of `B` at the kernel of a `K`-point `e`, from the derivation lifting property at `e`.
-/

open TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section Quotient

variable {R H L : Type*} [CommRing R] [CommRing H] [CommRing L] [Algebra R H] [Algebra R L]
  [Algebra H L] (I : Ideal H) [Algebra (H ⧸ I) L]

/-- A derivation zero on the ideal `I` descends to `H ⧸ I`, when the `H ⧸ I`-action on `L`
is induced from the `H`-action. -/
noncomputable def quotientDerivation (D : Derivation R H L) (hD : ∀ x ∈ I, D x = 0)
    (hq : ∀ x : H, algebraMap (H ⧸ I) L (Ideal.Quotient.mk I x) = algebraMap H L x) :
    Derivation R (H ⧸ I) L :=
  Derivation.mk'
    ((Submodule.liftQ (I.restrictScalars R) D.toLinearMap fun x hx => hD x hx) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv R I).symm.toLinearMap)
    (by
      intro a b
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul]
      change D (x * y) = _ • D y + _ • D x
      rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        Algebra.smul_def, hq, hq])

theorem quotientDerivation_mk (D : Derivation R H L) (hD : ∀ x ∈ I, D x = 0)
    (hq : ∀ x : H, algebraMap (H ⧸ I) L (Ideal.Quotient.mk I x) = algebraMap H L x) (x : H) :
    quotientDerivation I D hD hq (Ideal.Quotient.mk I x) = D x :=
  rfl

end Quotient

section Tensor

variable {R A₁ A₂ L : Type*} [CommRing R] [CommRing A₁] [CommRing A₂] [CommRing L]
  [Algebra R A₁] [Algebra R A₂] [Algebra R L] [Algebra A₁ L] [Algebra A₂ L]
  [IsScalarTower R A₁ L] [IsScalarTower R A₂ L]

/-- The bilinear form of the product rule on `A₁ ⊗[R] A₂`. -/
noncomputable def tensorDerivationLinear (D₁ : Derivation R A₁ L) (D₂ : Derivation R A₂ L) :
    A₁ ⊗[R] A₂ →ₗ[R] L :=
  TensorProduct.lift
    (LinearMap.mk₂ R (fun a b => algebraMap A₂ L b * D₁ a + algebraMap A₁ L a * D₂ b)
      (fun a a' b => by simp only [map_add]; ring)
      (fun r a b => by
        rw [D₁.map_smul]
        simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
        ring)
      (fun a b b' => by simp only [map_add]; ring)
      (fun r a b => by
        rw [D₂.map_smul]
        simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
        ring))

theorem tensorDerivationLinear_tmul (D₁ : Derivation R A₁ L) (D₂ : Derivation R A₂ L)
    (a : A₁) (b : A₂) :
    tensorDerivationLinear D₁ D₂ (a ⊗ₜ b) = algebraMap A₂ L b * D₁ a + algebraMap A₁ L a * D₂ b :=
  rfl

/-- **Product rule on a tensor product.** Derivations `D₁ : A₁ → L` and `D₂ : A₂ → L` give the
derivation `a ⊗ b ↦ b • D₁ a + a • D₂ b` of `A₁ ⊗[R] A₂`, for any `A₁ ⊗[R] A₂`-algebra structure
on `L` restricting to the given ones. -/
noncomputable def tensorDerivation [Algebra (A₁ ⊗[R] A₂) L] (D₁ : Derivation R A₁ L) (D₂ : Derivation R A₂ L)
    (h : ∀ (a : A₁) (b : A₂),
      algebraMap (A₁ ⊗[R] A₂) L (a ⊗ₜ b) = algebraMap A₁ L a * algebraMap A₂ L b) :
    Derivation R (A₁ ⊗[R] A₂) L :=
  Derivation.mk' (tensorDerivationLinear D₁ D₂) (by
    intro x y
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', add_smul, smul_add]; abel
    | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', smul_add, add_smul]; abel
      | tmul a' b' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, tensorDerivationLinear_tmul,
          tensorDerivationLinear_tmul, tensorDerivationLinear_tmul, Algebra.smul_def,
          Algebra.smul_def, h, h, Derivation.leibniz, Derivation.leibniz, Algebra.smul_def,
          Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
        ring)

theorem tensorDerivation_tmul [Algebra (A₁ ⊗[R] A₂) L] (D₁ : Derivation R A₁ L) (D₂ : Derivation R A₂ L)
    (h : ∀ (a : A₁) (b : A₂),
      algebraMap (A₁ ⊗[R] A₂) L (a ⊗ₜ b) = algebraMap A₁ L a * algebraMap A₂ L b)
    (a : A₁) (b : A₂) :
    tensorDerivation D₁ D₂ h (a ⊗ₜ b) = algebraMap A₂ L b * D₁ a + algebraMap A₁ L a * D₂ b :=
  rfl

end Tensor

section Etale

variable {R B S L : Type*} [CommRing R] [CommRing B] [CommRing S] [CommRing L]
  [Algebra R B] [Algebra R S] [Algebra B S] [IsScalarTower R B S] [Algebra.FormallyEtale B S]
  [Algebra R L] [Algebra B L] [Algebra S L] [IsScalarTower R B L] [IsScalarTower R S L]
  [IsScalarTower B S L]

/-- **Derivations extend along formally étale maps** (for example localizations), through
`S ⊗[B] Ω[B⁄R] ≃ Ω[S⁄R]`. -/
theorem exists_derivation_extend_of_formallyEtale (D : Derivation R B L) :
    ∃ D' : Derivation R S L, ∀ b : B, D' (algebraMap B S b) = D b := by
  let g : S ⊗[B] Ω[B⁄R] →ₗ[S] L := LinearMap.liftBaseChange S D.liftKaehlerDifferential
  let ℓ : Ω[S⁄R] →ₗ[S] L :=
    g ∘ₗ (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B S).symm.toLinearMap
  refine ⟨ℓ.compDer (KaehlerDifferential.D R S), fun b => ?_⟩
  change ℓ (KaehlerDifferential.D R S (algebraMap B S b)) = D b
  simp only [ℓ, g, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]

end Etale

section Bialgebra

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]

/-- The counit of `H ⧸ I` for an ideal `I` inside the kernel of the counit. -/
noncomputable def quotientCounit (I : Ideal H) (hI : ∀ x ∈ I, Coalgebra.counit (R := R) x = 0) :
    H ⧸ I →ₐ[R] R :=
  Ideal.Quotient.liftₐ I (Bialgebra.counitAlgHom R H) hI

theorem quotientCounit_mk (I : Ideal H) (hI : ∀ x ∈ I, Coalgebra.counit (R := R) x = 0)
    (x : H) : quotientCounit I hI (Ideal.Quotient.mk I x) = Coalgebra.counit (R := R) x :=
  rfl

/-- The comorphism `μ* = (mk₁ ⊗ mk₂) ∘ Δ` of multiplication `V(I₁) × V(I₂) → G`. -/
noncomputable def bigCellComul (I₁ I₂ : Ideal H) : H →ₐ[R] (H ⧸ I₁) ⊗[R] (H ⧸ I₂) :=
  (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I₁) (Ideal.Quotient.mkₐ R I₂)).comp
    (Bialgebra.comulAlgHom R H)

theorem bigCellComul_apply (I₁ I₂ : Ideal H) (x : H) :
    bigCellComul I₁ I₂ x = Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I₁)
      (Ideal.Quotient.mkₐ R I₂) (Coalgebra.comul (R := R) x) :=
  rfl

/-- The point `ε ⊗ ε` of `(H ⧸ I₁) ⊗[R] (H ⧸ I₂)` (the identity of `V(I₁) × V(I₂)`). -/
noncomputable def bigCellCounit (I₁ I₂ : Ideal H)
    (h₁ : ∀ x ∈ I₁, Coalgebra.counit (R := R) x = 0)
    (h₂ : ∀ x ∈ I₂, Coalgebra.counit (R := R) x = 0) : (H ⧸ I₁) ⊗[R] (H ⧸ I₂) →ₐ[R] R :=
  Algebra.TensorProduct.productMap (quotientCounit I₁ h₁) (quotientCounit I₂ h₂)

theorem bigCellCounit_comp_bigCellComul (I₁ I₂ : Ideal H)
    (h₁ : ∀ x ∈ I₁, Coalgebra.counit (R := R) x = 0)
    (h₂ : ∀ x ∈ I₂, Coalgebra.counit (R := R) x = 0) :
    (bigCellCounit I₁ I₂ h₁ h₂).comp (bigCellComul I₁ I₂) = Bialgebra.counitAlgHom R H := by
  apply AlgHom.toLinearMap_injective
  have key : (bigCellCounit I₁ I₂ h₁ h₂).toLinearMap ∘ₗ
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I₁) (Ideal.Quotient.mkₐ R I₂)).toLinearMap
      = LinearMap.mul' R R ∘ₗ TensorProduct.map Coalgebra.counit Coalgebra.counit := by
    apply TensorProduct.ext'
    intro x y
    simp [bigCellCounit, quotientCounit_mk]
  ext x
  change (bigCellCounit I₁ I₂ h₁ h₂).toLinearMap ((Algebra.TensorProduct.map
    (Ideal.Quotient.mkₐ R I₁) (Ideal.Quotient.mkₐ R I₂)).toLinearMap (Coalgebra.comul x)) = _
  rw [← LinearMap.comp_apply, key]
  simp [← LinearMap.rTensor_comp_lTensor, Coalgebra.lTensor_counit_comul]

variable {L : Type*} [CommRing L] [Algebra R L]

private theorem rid_map_counit_comul (D₁ : H →ₗ[R] L) (x : H) :
    TensorProduct.rid R L (TensorProduct.map D₁ (Coalgebra.counit (R := R) (A := H))
      (Coalgebra.comul (R := R) x)) = D₁ x := by
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
  simp

private theorem lid_map_counit_comul (D₂ : H →ₗ[R] L) (x : H) :
    TensorProduct.lid R L (TensorProduct.map (Coalgebra.counit (R := R) (A := H)) D₂
      (Coalgebra.comul (R := R) x)) = D₂ x := by
  rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

variable [Algebra H L]

/-- **Derivation lifting through `μ*`.** For ideals `I₁, I₂` inside the kernel of the counit
and derivations `D₁, D₂` along the counit zero on `I₁, I₂`, there is a derivation `D'` of
`(H ⧸ I₁) ⊗[R] (H ⧸ I₂)` along `ε ⊗ ε` with `D' ∘ μ* = D₁ + D₂`. -/
theorem exists_derivation_comp_bigCellComul (I₁ I₂ : Ideal H)
    (h₁ : ∀ x ∈ I₁, Coalgebra.counit (R := R) x = 0)
    (h₂ : ∀ x ∈ I₂, Coalgebra.counit (R := R) x = 0)
    [Algebra ((H ⧸ I₁) ⊗[R] (H ⧸ I₂)) L]
    (hB : ∀ y, algebraMap ((H ⧸ I₁) ⊗[R] (H ⧸ I₂)) L y =
      algebraMap R L (bigCellCounit I₁ I₂ h₁ h₂ y))
    (hL : ∀ x : H, algebraMap H L x = algebraMap R L (Coalgebra.counit (R := R) x))
    (D₁ D₂ : Derivation R H L) (hD₁ : ∀ x ∈ I₁, D₁ x = 0) (hD₂ : ∀ x ∈ I₂, D₂ x = 0) :
    ∃ D' : Derivation R ((H ⧸ I₁) ⊗[R] (H ⧸ I₂)) L,
      ∀ x : H, D' (bigCellComul I₁ I₂ x) = D₁ x + D₂ x := by
  let : Algebra (H ⧸ I₁) L := ((algebraMap R L).comp (quotientCounit I₁ h₁).toRingHom).toAlgebra
  let : Algebra (H ⧸ I₂) L := ((algebraMap R L).comp (quotientCounit I₂ h₂).toRingHom).toAlgebra
  have : IsScalarTower R (H ⧸ I₁) L := .of_algebraMap_eq fun r => by
    change _ = algebraMap R L (quotientCounit I₁ h₁ (algebraMap R _ r))
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have : IsScalarTower R (H ⧸ I₂) L := .of_algebraMap_eq fun r => by
    change _ = algebraMap R L (quotientCounit I₂ h₂ (algebraMap R _ r))
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  let E₁ := quotientDerivation I₁ D₁ hD₁ fun x => (hL x).symm
  let E₂ := quotientDerivation I₂ D₂ hD₂ fun x => (hL x).symm
  have hT : ∀ (a : H ⧸ I₁) (b : H ⧸ I₂), algebraMap ((H ⧸ I₁) ⊗[R] (H ⧸ I₂)) L (a ⊗ₜ b) =
      algebraMap (H ⧸ I₁) L a * algebraMap (H ⧸ I₂) L b := by
    intro a b
    rw [hB, bigCellCounit, Algebra.TensorProduct.productMap_apply_tmul, map_mul]
    rfl
  refine ⟨tensorDerivation E₁ E₂ hT, fun x => ?_⟩
  have key : tensorDerivationLinear E₁ E₂ ∘ₗ (Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ R I₁) (Ideal.Quotient.mkₐ R I₂)).toLinearMap =
      (TensorProduct.rid R L).toLinearMap ∘ₗ
          TensorProduct.map D₁.toLinearMap (Coalgebra.counit (R := R) (A := H)) +
        (TensorProduct.lid R L).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.counit (R := R) (A := H)) D₂.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk, tensorDerivationLinear_tmul,
      LinearMap.add_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      TensorProduct.rid_tmul, TensorProduct.lid_tmul, Derivation.coeFn_coe, Algebra.smul_def]
    rfl
  change tensorDerivationLinear E₁ E₂ ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I₁)
    (Ideal.Quotient.mkₐ R I₂)).toLinearMap (Coalgebra.comul (R := R) x)) = _
  rw [← LinearMap.comp_apply, key, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, rid_map_counit_comul,
    lid_map_counit_comul]
  rfl

end Bialgebra

section LocalSmoothness

attribute [local instance] RingHom.ker_isPrime

variable {K A B S : Type*} [Field K] [CommRing A] [CommRing B] [CommRing S]
  [Algebra K A] [Algebra K B] [Algebra K S] [Algebra B S] [IsScalarTower K B S]

/-- **Smoothness at a rational point from derivation lifting.**
Let `f : A → B` be a map of formally smooth, essentially finite type `K`-algebras, `e` a
`K`-point of `B`, and `S` the local ring of `B` at `ker e`. If every `K`-derivation `A → K` along
`e ∘ f` lifts through `f` to a derivation `B → K` along `e`, then `S` is formally smooth over `A`
(through `A → B → S`). -/
theorem formallySmooth_localization_of_derivation_lift
    [Algebra.FormallySmooth K A] [Algebra.EssFiniteType K A]
    [Algebra.FormallySmooth K B] [Algebra.EssFiniteType K B]
    (f : A →ₐ[K] B) (e : B →ₐ[K] K) [IsLocalization.AtPrime S (RingHom.ker e)]
    (hlift : letI : Algebra A K := ((e : B →+* K).comp (f : A →+* B)).toAlgebra
      letI : Algebra B K := (e : B →+* K).toAlgebra
      ∀ D : Derivation K A K, ∃ D' : Derivation K B K, ∀ a : A, D' (f a) = D a) :
    letI : Algebra A S := ((algebraMap B S).comp (f : A →+* B)).toAlgebra
    Algebra.FormallySmooth A S := by
  let : Algebra A B := (f : A →+* B).toAlgebra
  let : Algebra A S := ((algebraMap B S).comp (f : A →+* B)).toAlgebra
  let : Algebra A K := ((e : B →+* K).comp (f : A →+* B)).toAlgebra
  let : Algebra B K := (e : B →+* K).toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq fun k => (f.commutes k).symm
  have : IsScalarTower A B S := .of_algebraMap_eq fun _ => rfl
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S (RingHom.ker e)
  have : IsScalarTower K A S := .of_algebraMap_eq fun k => by
    rw [IsScalarTower.algebraMap_apply K B S, IsScalarTower.algebraMap_apply K A B,
      ← IsScalarTower.algebraMap_apply A B S]
  have : Algebra.FormallyEtale B S :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := S) (RingHom.ker e).primeCompl
  have : Algebra.FormallySmooth B S :=
    Algebra.FormallySmooth.of_isLocalization (Rₘ := S) (RingHom.ker e).primeCompl
  have : Algebra.EssFiniteType B S :=
    Algebra.EssFiniteType.of_isLocalization S (RingHom.ker e).primeCompl
  have : Algebra.FormallySmooth K S := Algebra.FormallySmooth.comp K B S
  have : Algebra.EssFiniteType K S := Algebra.EssFiniteType.comp K B S
  have hunit : ∀ y : (RingHom.ker e).primeCompl, IsUnit ((e : B →+* K) y) := fun y =>
    isUnit_iff_ne_zero.mpr fun h => y.2 (RingHom.mem_ker.mpr h)
  let g : S →+* K := IsLocalization.lift (M := (RingHom.ker e).primeCompl) hunit
  let : Algebra S K := g.toAlgebra
  have hg : ∀ b : B, g (algebraMap B S b) = e b := IsLocalization.lift_eq hunit
  have : IsScalarTower B S K := .of_algebraMap_eq fun b => (hg b).symm
  have : IsScalarTower K B K := .of_algebraMap_eq fun k => (e.commutes k).symm
  have : IsScalarTower K S K := .of_algebraMap_eq fun k => by
    change k = g (algebraMap K S k)
    rw [IsScalarTower.algebraMap_apply K B S, hg]
    exact (e.commutes k).symm
  have : IsScalarTower A S K := .of_algebraMap_eq fun a => by
    change e (f a) = g (algebraMap B S (f a))
    rw [hg]
  have : IsScalarTower K A K := .of_algebraMap_eq fun k => by
    change k = e (f (algebraMap K A k))
    rw [f.commutes, e.commutes]
    rfl
  have hsurj : Function.Surjective (algebraMap S K) := fun k =>
    ⟨algebraMap K S k, (IsScalarTower.algebraMap_apply K S K k).symm⟩
  have hL : IsLocalRing.maximalIdeal S ≤ RingHom.ker (algebraMap S K) :=
    (IsLocalRing.ker_eq_maximalIdeal _ hsurj).ge
  refine LocalDensityMass.Foundations.Smoothness.formallySmooth_of_injective_field (R := K) K hL
    (LocalDensityMass.Foundations.Smoothness.injective_lTensor_of_derivation_lift fun D => ?_)
  obtain ⟨D', hD'⟩ := hlift D
  obtain ⟨D'', hD''⟩ := exists_derivation_extend_of_formallyEtale (S := S) D'
  exact ⟨D'', fun a => (hD'' (f a)).trans (hD' a)⟩

end LocalSmoothness

section BigCellLocal

attribute [local instance] RingHom.ker_isPrime

universe u

variable {K : Type u} {H : Type*} [Field K] [CommRing H] [Bialgebra K H]

/-- **Local formal smoothness of `V(I₁) × V(I₂) → G` at the identity, given a tangent splitting.**
For a commutative `K`-bialgebra `H` (`K` a field) and ideals `I₁, I₂` inside the kernel of the
counit, assume `hsplit`: every derivation along the counit is `D₁ + D₂` with `D₁` zero on `I₁` and
`D₂` zero on `I₂`. If `H`, `H ⧸ I₁` and `H ⧸ I₂` are formally smooth and `H` is essentially of
finite type over `K`, then the local ring `S` of `(H ⧸ I₁) ⊗[K] (H ⧸ I₂)` at the kernel of
`ε ⊗ ε` is formally smooth over `H` through `μ* = (mk₁ ⊗ mk₂) ∘ Δ`. -/
theorem formallySmooth_bigCell_localization (I₁ I₂ : Ideal H)
    (h₁ : ∀ x ∈ I₁, Coalgebra.counit (R := K) x = 0)
    (h₂ : ∀ x ∈ I₂, Coalgebra.counit (R := K) x = 0)
    (hsplit : ∀ (L : Type u) [CommRing L] [Algebra K L] [Algebra H L],
      (∀ x : H, algebraMap H L x = algebraMap K L (Coalgebra.counit (R := K) x)) →
      ∀ D : Derivation K H L, ∃ D₁ D₂ : Derivation K H L, D = D₁ + D₂ ∧
        (∀ x ∈ I₁, D₁ x = 0) ∧ (∀ x ∈ I₂, D₂ x = 0))
    [Algebra.FormallySmooth K H] [Algebra.EssFiniteType K H]
    [Algebra.FormallySmooth K (H ⧸ I₁)] [Algebra.FormallySmooth K (H ⧸ I₂)]
    (S : Type*) [CommRing S] [Algebra ((H ⧸ I₁) ⊗[K] (H ⧸ I₂)) S] [Algebra K S]
    [IsScalarTower K ((H ⧸ I₁) ⊗[K] (H ⧸ I₂)) S]
    [IsLocalization.AtPrime S (RingHom.ker (bigCellCounit I₁ I₂ h₁ h₂))] :
    letI : Algebra H S := ((algebraMap ((H ⧸ I₁) ⊗[K] (H ⧸ I₂)) S).comp
      (bigCellComul (R := K) I₁ I₂ : H →+* (H ⧸ I₁) ⊗[K] (H ⧸ I₂))).toAlgebra
    Algebra.FormallySmooth H S := by
  have : Algebra.FormallySmooth K ((H ⧸ I₁) ⊗[K] (H ⧸ I₂)) :=
    Algebra.FormallySmooth.comp K (H ⧸ I₁) ((H ⧸ I₁) ⊗[K] (H ⧸ I₂))
  have : Algebra.EssFiniteType K ((H ⧸ I₁) ⊗[K] (H ⧸ I₂)) :=
    Algebra.EssFiniteType.comp K (H ⧸ I₁) ((H ⧸ I₁) ⊗[K] (H ⧸ I₂))
  apply formallySmooth_localization_of_derivation_lift (K := K) (S := S)
    (bigCellComul (R := K) I₁ I₂) (bigCellCounit I₁ I₂ h₁ h₂)
  intro D
  let : Algebra H K := ((bigCellCounit I₁ I₂ h₁ h₂ : _ →+* K).comp
    (bigCellComul (R := K) I₁ I₂ : H →+* (H ⧸ I₁) ⊗[K] (H ⧸ I₂))).toAlgebra
  let : Algebra ((H ⧸ I₁) ⊗[K] (H ⧸ I₂)) K := (bigCellCounit I₁ I₂ h₁ h₂ : _ →+* K).toAlgebra
  have hL : ∀ x : H, ((bigCellCounit I₁ I₂ h₁ h₂ : _ →+* K).comp
      (bigCellComul (R := K) I₁ I₂ : H →+* (H ⧸ I₁) ⊗[K] (H ⧸ I₂))) x =
      algebraMap K K (Coalgebra.counit (R := K) x) := fun x =>
    congrArg (fun φ : H →ₐ[K] K => φ x) (bigCellCounit_comp_bigCellComul I₁ I₂ h₁ h₂)
  obtain ⟨D₁, D₂, hD, hD₁, hD₂⟩ := hsplit K hL D
  obtain ⟨D', hD'⟩ := exists_derivation_comp_bigCellComul I₁ I₂ h₁ h₂ (fun _ => rfl) hL
    D₁ D₂ hD₁ hD₂
  exact ⟨D', fun x => by rw [hD', hD, Derivation.add_apply]⟩

/-- `formallySmooth_bigCell_localization` for `S = Localization.AtPrime (ker (ε ⊗ ε))`. -/
theorem formallySmooth_bigCell_localizationAtPrime (I₁ I₂ : Ideal H)
    (h₁ : ∀ x ∈ I₁, Coalgebra.counit (R := K) x = 0)
    (h₂ : ∀ x ∈ I₂, Coalgebra.counit (R := K) x = 0)
    (hsplit : ∀ (L : Type u) [CommRing L] [Algebra K L] [Algebra H L],
      (∀ x : H, algebraMap H L x = algebraMap K L (Coalgebra.counit (R := K) x)) →
      ∀ D : Derivation K H L, ∃ D₁ D₂ : Derivation K H L, D = D₁ + D₂ ∧
        (∀ x ∈ I₁, D₁ x = 0) ∧ (∀ x ∈ I₂, D₂ x = 0))
    [Algebra.FormallySmooth K H] [Algebra.EssFiniteType K H]
    [Algebra.FormallySmooth K (H ⧸ I₁)] [Algebra.FormallySmooth K (H ⧸ I₂)] :
    letI : Algebra H (Localization.AtPrime (RingHom.ker (bigCellCounit I₁ I₂ h₁ h₂))) :=
      ((algebraMap ((H ⧸ I₁) ⊗[K] (H ⧸ I₂))
        (Localization.AtPrime (RingHom.ker (bigCellCounit I₁ I₂ h₁ h₂)))).comp
        (bigCellComul (R := K) I₁ I₂ : H →+* (H ⧸ I₁) ⊗[K] (H ⧸ I₂))).toAlgebra
    Algebra.FormallySmooth H (Localization.AtPrime (RingHom.ker (bigCellCounit I₁ I₂ h₁ h₂))) :=
  formallySmooth_bigCell_localization I₁ I₂ h₁ h₂ hsplit _

end BigCellLocal


end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
