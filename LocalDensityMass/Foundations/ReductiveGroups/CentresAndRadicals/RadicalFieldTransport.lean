import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.StableIdealDescent
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Isomorphism

/-! # The unipotent radical is transported by field isomorphisms

For a finite-type commutative Hopf algebra `H` over a field `k` and a `k`-algebra isomorphism
`e : K ≃ₐ[k] K'` of fields, `e ⊗ id` maps the whole defining ideal of the unipotent radical of
`K ⊗[k] H` into that of `K' ⊗[k] H` (`algEquiv_map_mem_unipotentRadical`). Proof: `e` makes `K'`
a `K`-algebra; TauCeti's tower isomorphism `K' ⊗[K] (K ⊗[k] H) ≅ K' ⊗[k] H`, isomorphism
invariance of the radical and the base-change inclusion `R(K' ⊗[K] -) ≤ K' ⊗[K] R(-)` give one
inclusion through the explicit scalar collapse `K' ⊗[K] M → M`, `s ⊗ m ↦ e⁻¹ s • m`; applying it
to `e⁻¹` gives the other direction.

Consequences: the radical ideal is stable under every `σ ⊗ id` (`unipotentRadical_stable`), and for algebraically closed `k → K` it is the extension of its
contraction to `H` (`unipotentRadical_descends`). No claim is made that the
contraction is a radical candidate over `k` or about reductivity ascent. -/

open CategoryTheory TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.RadicalFieldTransport

universe u

noncomputable section

variable {k : Type u} [Field k]

/-- One inclusion: an element of the radical after base change to `K'` is sent by `e⁻¹ ⊗ id`
into the radical after base change to `K`. -/
theorem symm_map_mem_unipotentRadical (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')
    (w : K' ⊗[k] (H : Type u))
    (hw : w ∈ FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.baseChange (K := K') H)) :
    Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : (H : Type u) ≃ₐ[k] H) w ∈
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) := by
  classical
  letI : Algebra K K' := (e : K →+* K').toAlgebra
  haveI : IsScalarTower k K K' := IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  let HK := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  let RK := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal HK
  let T := FiniteTypeCommHopfAlgCat.baseChange (K := K') HK
  let τ : T ≅ FiniteTypeCommHopfAlgCat.baseChange (K := K') H :=
    ObjectProperty.isoMk _ (TauCeti.CommHopfAlgCat.baseChangeTowerIso k K' H.obj)
  -- the `K`-linear scalar collapse `K' → K` through `e⁻¹`
  let eK : K' →ₗ[K] K :=
    { toFun := fun s => e.symm s
      map_add' := fun s t => map_add e.symm s t
      map_smul' := fun a s => by
        change e.symm (e a * s) = a * e.symm s
        rw [map_mul, AlgEquiv.symm_apply_apply] }
  have heK : ∀ s : K', eK s = e.symm s := fun _ => rfl
  -- step 1: the tower preimage of `w` lies in the radical of `T`
  let z : T := FiniteTypeCommHopfAlgCat.toBialgHom τ.inv w
  have hzw : FiniteTypeCommHopfAlgCat.toBialgHom τ.hom z = w := by
    have h := congrArg (fun φ => FiniteTypeCommHopfAlgCat.toBialgHom φ w) τ.inv_hom_id
    simpa only [FiniteTypeCommHopfAlgCat.toBialgHom_comp, FiniteTypeCommHopfAlgCat.toBialgHom_id,
      BialgHom.comp_apply, BialgHom.id_apply] using h
  have hzT : z ∈ FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal T := by
    rw [← FiniteTypeCommHopfAlgCat.comapOfSurjective_unipotentRadicalDefiningIdeal τ]
    exact HopfIdeal.mem_comapOfSurjective.mpr (by rw [hzw]; exact hw)
  -- step 2: hence in the base change of the radical of `HK`
  have hzB := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_baseChange_le
    (K := K') HK hzT
  rw [TauCeti.CommHopfAlgCat.mem_baseChangeHopfIdeal_iff] at hzB
  -- step 3: collapse `K' ⊗[K] -` with `e⁻¹`
  let ψ : ∀ (M : Type u) [AddCommGroup M] [Module K M], K' ⊗[K] M →ₗ[K] M :=
    fun M _ _ => (TensorProduct.lid K M).toLinearMap ∘ₗ LinearMap.rTensor M eK
  have hψ : ∀ (M : Type u) [AddCommGroup M] [Module K M] (s : K') (m : M),
      ψ M (s ⊗ₜ[K] m) = e.symm s • m := fun M _ _ s m => by
    simp only [ψ, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, heK]
  have hnat : ∀ y : K' ⊗[K] (HK : Type u),
      ψ ((HK : Type u) ⧸ RK.toIdeal)
          ((TauCeti.CommHopfAlgCat.baseChangeMap (K := K')
            (_root_.CommHopfAlgCat.mkQuotient HK.obj RK)).hom y) =
        Ideal.Quotient.mkₐ K RK.toIdeal (ψ (HK : Type u) y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s x =>
      rw [TauCeti.CommHopfAlgCat.baseChangeMap_apply_tmul, _root_.CommHopfAlgCat.mkQuotient_apply]
      exact (hψ _ s _).trans ((map_smul (Ideal.Quotient.mkₐ K RK.toIdeal) (e.symm s) x).symm.trans
        (congrArg (Ideal.Quotient.mkₐ K RK.toIdeal) (hψ _ s x).symm))
    | add a b ha hb => simp only [map_add, ha, hb]
  have hψz : ψ (HK : Type u) z ∈ RK := by
    have h0 : Ideal.Quotient.mkₐ K RK.toIdeal (ψ (HK : Type u) z) = 0 := by
      rw [← hnat]
      exact (congrArg (ψ ((HK : Type u) ⧸ RK.toIdeal)) hzB).trans (map_zero _)
    refine HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    rw [← Ideal.Quotient.mkₐ_eq_mk K]
    exact h0
  -- step 4: identify the collapsed preimage with `e⁻¹ ⊗ id`
  have hcomp : ∀ v : K' ⊗[k] (H : Type u),
      ψ (HK : Type u) (FiniteTypeCommHopfAlgCat.toBialgHom τ.inv v) =
        Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : (H : Type u) ≃ₐ[k] H) v := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s h =>
      have hinv : FiniteTypeCommHopfAlgCat.toBialgHom τ.inv (s ⊗ₜ[k] h) =
          s ⊗ₜ[K] ((1 : K) ⊗ₜ[k] h) :=
        TauCeti.CommHopfAlgCat.baseChangeTowerIso_inv_apply k K' H.obj s h
      rw [hinv]
      refine (hψ (HK : Type u) s ((1 : K) ⊗ₜ[k] h)).trans ?_
      show e.symm s • ((1 : K) ⊗ₜ[k] h : K ⊗[k] (H : Type u)) = _
      rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [← hcomp]
  exact hψz

/-- The map `e ⊗ id` maps the radical after base change to `K` into the radical after base change
to `K'`, for every `k`-algebra isomorphism of fields `e : K ≃ₐ[k] K'`. -/
theorem algEquiv_map_mem_unipotentRadical (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')
    (x : K ⊗[k] (H : Type u))
    (hx : x ∈ FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)) :
    Algebra.TensorProduct.congr e (AlgEquiv.refl : (H : Type u) ≃ₐ[k] H) x ∈
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := K') H) :=
  symm_map_mem_unipotentRadical H e.symm x hx

/-- The radical ideal of `K ⊗[k] H` is stable under `σ ⊗ id` for every `k`-automorphism `σ` of
`K`. -/
theorem unipotentRadical_stable (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    {K : Type u} [Field K] [Algebra k K] (σ : K ≃ₐ[k] K) (z : K ⊗[k] (H : Type u))
    (hz : z ∈ (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)).toIdeal) :
    StableIdealDescent.tensorCoefficients (R := (H : Type u)) σ z ∈
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)).toIdeal :=
  HopfIdeal.mem_toIdeal.mpr
    (algEquiv_map_mem_unipotentRadical H σ z (HopfIdeal.mem_toIdeal.mp hz))

/-- For algebraically closed `k → K`, the whole radical ideal of `K ⊗[k] H` is the
extension of its contraction to `H`. -/
theorem unipotentRadical_descends [IsAlgClosed k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] :
    (((FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)).toIdeal).comap
      (Algebra.TensorProduct.includeRight :
        (H : Type u) →ₐ[k] K ⊗[k] (H : Type u)).toRingHom).map
      (Algebra.TensorProduct.includeRight :
        (H : Type u) →ₐ[k] K ⊗[k] (H : Type u)).toRingHom =
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)).toIdeal :=
  StableIdealDescent.ideal_map_comap_of_isAlgClosed (R := (H : Type u)) _
    (fun σ z hz => unipotentRadical_stable H σ z hz)

end

end LocalDensityMass.Foundations.ReductiveGroups.RadicalFieldTransport
