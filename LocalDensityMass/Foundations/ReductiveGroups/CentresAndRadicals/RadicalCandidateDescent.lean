import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.RadicalFieldTransport
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.NormalDescent
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.SmoothUnipotentDescent
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The radical over `K` is the base change of a candidate

For algebraically closed fields `k → K` and a finite-type commutative Hopf algebra `H` over `k`:
* `exists_candidate_baseChange_eq`: the whole defining ideal of the unipotent radical of
 `K ⊗[k] H` is the base change of a unipotent-radical candidate `J0` of `H`. `J0` is TauCeti's
 `Module.Basis.coefficientHopfIdeal` of that radical. The equality uses
 `unipotentRadical_descends` and the coefficient lemma `coeff_mem_of_mem_map`; the candidate
 properties descend by faithfully flat descent of normality, TauCeti `of_baseChange` (geometric
 connectedness) and smooth unipotence descent (smooth unipotence).
* `unipotentRadical_baseChange_eq_augmentation`: if the radical of `H` is trivial then so is
 the radical of `K ⊗[k] H`.
-/

open CategoryTheory TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.RadicalCandidateDescent

universe u

noncomputable section

/-- Coefficients, in a basis of `K`, of an element of the extension of an ideal `I` of `A`
along `includeRight` lie in `I`. -/
theorem coeff_mem_of_mem_map {k K A κ : Type*} [DecidableEq κ] [Field k] [CommRing K] [Algebra k K]
    [CommRing A] [Algebra k A] (b : Module.Basis κ k K) (I : Ideal A) (z : K ⊗[k] A)
    (hz : z ∈ I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom)
    (j : κ) : TensorProduct.equivFinsuppOfBasisLeft b z j ∈ I := by
  classical
  let q := Ideal.Quotient.mkₐ k I
  let φ : K ⊗[k] A →ₐ[k] K ⊗[k] (A ⧸ I) := Algebra.TensorProduct.map (AlgHom.id k K) q
  have hker : I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom ≤
      RingHom.ker φ.toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change φ ((1 : K) ⊗ₜ[k] x) = 0
    rw [Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.tmul_zero]
  have hφ : φ z = 0 := RingHom.mem_ker.mp (hker hz)
  have hnat : ∀ y : K ⊗[k] A,
      TensorProduct.equivFinsuppOfBasisLeft b (φ y) j =
        q (TensorProduct.equivFinsuppOfBasisLeft b y j) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s a =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    | add y y' hy hy' => simp only [map_add, Finsupp.add_apply, hy, hy']
  have h0 : q (TensorProduct.equivFinsuppOfBasisLeft b z j) = 0 := by
    rw [← hnat, hφ, map_zero, Finsupp.zero_apply]
  rw [Ideal.Quotient.mkₐ_eq_mk] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

variable {k : Type u} [Field k]

/-- The radical over an algebraically closed `K` is the base change of a
unipotent-radical candidate of `H` (whole ideals). -/
theorem exists_candidate_baseChange_eq [IsAlgClosed k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] :
    ∃ J0 : HopfIdeal k H, HopfIdeal.IsUnipotentRadicalCandidate H J0 ∧
      TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := K) J0 =
        FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
          (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) := by
  classical
  let b := Module.Free.chooseBasis k K
  let RK := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
    (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
  let J0 : HopfIdeal k H := b.coefficientHopfIdeal RK
  have hle1 : RK ≤ TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := K) J0 :=
    (b.coefficientHopfIdeal_le_iff_le_baseChangeHopfIdeal RK J0).mp le_rfl
  have hdesc := RadicalFieldTransport.unipotentRadical_descends (k := k) H (K := K)
  have hle2 : TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := K) J0 ≤ RK := by
    rw [← HopfIdeal.toIdeal_le_toIdeal, TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_toIdeal]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    refine (b.coefficientHopfIdeal_toIdeal_le_iff RK _).mpr fun z hz j => ?_
    have hz' : z ∈ (RK.toIdeal.comap
        (Algebra.TensorProduct.includeRight :
          (H : Type u) →ₐ[k] K ⊗[k] (H : Type u)).toRingHom).map
        (Algebra.TensorProduct.includeRight :
          (H : Type u) →ₐ[k] K ⊗[k] (H : Type u)).toRingHom :=
      (congrArg (z ∈ ·) hdesc).mpr (HopfIdeal.mem_toIdeal.mpr hz)
    have h := coeff_mem_of_mem_map b (RK.toIdeal.comap
        (Algebra.TensorProduct.includeRight :
          (H : Type u) →ₐ[k] K ⊗[k] (H : Type u)).toRingHom) z hz' j
    exact Ideal.mem_comap.mpr (Ideal.mem_comap.mp h)
  have heq : TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := K) J0 = RK :=
    le_antisymm hle2 hle1
  have hRK : HopfIdeal.IsUnipotentRadicalCandidate
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) RK :=
    FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal _
  have hbc : HopfIdeal.IsUnipotentRadicalCandidate
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
      (TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := K) J0) := by
    rw [heq]
    exact hRK
  have hnormal : J0.IsNormal :=
    NormalDescent.isNormal_of_isNormal_baseChangeHopfIdeal (K := K) hbc.isNormal
  have hconn : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H J0).obj :=
    geometricallyConnectedCommHopfAlgProperty.of_baseChange k K _
      ((geometricallyConnectedCommHopfAlgProperty K).prop_of_iso
        (TauCeti.CommHopfAlgCat.quotientBaseChangeIso (K := K) J0) hbc.geometricallyConnected)
  have hsuK : smoothUnipotentCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) (FiniteTypeCommHopfAlgCat.quotient H J0)) :=
    (smoothUnipotentCommHopfAlgProperty K).prop_of_iso
      (ObjectProperty.isoMk (finiteTypeCommHopfAlgProperty K)
        (TauCeti.CommHopfAlgCat.quotientBaseChangeIso (K := K) J0)) hbc.smoothUnipotent
  have hsu : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J0) :=
    SmoothUnipotentDescent.smoothUnipotent_of_baseChange (K := K) _ hsuK
  exact ⟨J0, HopfIdeal.IsUnipotentRadicalCandidate.mk hnormal hconn hsu, heq⟩

/-- Triviality of the unipotent radical ascends between algebraically closed fields. -/
theorem unipotentRadical_baseChange_eq_augmentation [IsAlgClosed k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (hH : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H =
      HopfIdeal.augmentation k H) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) =
      HopfIdeal.augmentation K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) := by
  obtain ⟨J0, hJ0, heq⟩ := exists_candidate_baseChange_eq (k := k) H (K := K)
  have hle : HopfIdeal.augmentation k H ≤ J0 := by
    rw [← hH]
    exact FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_le H J0 hJ0
  have hJ0aug : J0 = HopfIdeal.augmentation k H :=
    le_antisymm (HopfIdeal.le_augmentation _ _ J0) hle
  rw [← heq, hJ0aug]
  exact TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_augmentation

end

end LocalDensityMass.Foundations.ReductiveGroups.RadicalCandidateDescent
