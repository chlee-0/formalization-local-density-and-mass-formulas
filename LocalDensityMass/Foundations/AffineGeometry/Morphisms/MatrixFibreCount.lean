import LocalDensityMass.Foundations.GroupSchemes.ReceivingCapture
import LocalDensityMass.Geometry.Kernel.SchemeKernel.MatrixKernel
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance matrixFibreEndAddGroup : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance matrixFibreFormsAddGroup : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

private def choMatrixFibreCorrection (r : ℕ) (hr : 0<r)
    (u : L.stableTensorUnits D (CongruenceRing D.uniformizer r))
    (z : LinearMap.ker (L.stableTensorMatrix D (CongruenceRing D.uniformizer r)))
    (hz : letI : Algebra A κ := D.reduction.toAlgebra
      ScalarExtension.map (D.densityResidueReduction r hr) z.val=0) :
    L.stableTensorUnits D (CongruenceRing D.uniformizer r) :=
  (L.residueUnit_add_isUnit D r hr u z.val hz).unit

private theorem choMatrixFibreCorrection_val (r : ℕ) (hr : 0<r)
    (u : L.stableTensorUnits D (CongruenceRing D.uniformizer r))
    (z : LinearMap.ker (L.stableTensorMatrix D (CongruenceRing D.uniformizer r)))
    (hz : letI : Algebra A κ := D.reduction.toAlgebra
      ScalarExtension.map (D.densityResidueReduction r hr) z.val=0) :
    (choMatrixFibreCorrection L D r hr u z hz).val =
      L.unitMonoidPoint D _ (u.val.val.snd+z.val) :=
  IsUnit.unit_spec _

private theorem choMatrixFibrePoint_cancel (r : ℕ)
    (u v : L.stableTensorUnits D (CongruenceRing D.uniformizer r)) :
    L.unitMonoidPoint D (CongruenceRing D.uniformizer r)
      (u.val.val.snd+(v.val.val.snd-u.val.val.snd :
        CongruenceRing D.uniformizer r ⊗[A] L.stableEnd D))=v.val :=
  (congrArg (L.unitMonoidPoint D (CongruenceRing D.uniformizer r))
    (add_sub_cancel u.val.val.snd v.val.val.snd)).trans
      ((L.unitMonoidPointEquiv D (CongruenceRing D.uniformizer r)).apply_symm_apply v.val)

private def choMatrixFibreEquiv (r : ℕ) (hr : 0<r)
    (u : L.stableTensorUnits D (CongruenceRing D.uniformizer r))
    (hz : letI : Algebra A κ := D.reduction.toAlgebra
      ∀ z : LinearMap.ker (L.stableTensorMatrix D (CongruenceRing D.uniformizer r)),
        ScalarExtension.map (D.densityResidueReduction r hr) z.val=0) :
    LinearMap.ker (L.stableTensorMatrix D (CongruenceRing D.uniformizer r)) ≃
      {v : L.stableTensorUnits D (CongruenceRing D.uniformizer r) |
        L.unitMonoidMatrix D _ v.val=L.unitMonoidMatrix D _ u.val} where
  toFun z := ⟨choMatrixFibreCorrection L D r hr u z (hz z),by
    change L.unitMonoidMatrix D (CongruenceRing D.uniformizer r)
      (choMatrixFibreCorrection L D r hr u z (hz z)).val = _
    rw [choMatrixFibreCorrection_val,L.unitMonoidMatrix_coordinates D (CongruenceRing D.uniformizer r)]
    change 1+L.stableTensorMatrix D (CongruenceRing D.uniformizer r) (u.val.val.snd+z.val)=_
    rw [map_add,show L.stableTensorMatrix D (CongruenceRing D.uniformizer r) z.val=0 from z.property,add_zero]
    exact (L.unitMonoidMatrix_coordinates D (CongruenceRing D.uniformizer r) u.val).symm⟩
  invFun v := ⟨(v.val.val.val.snd-u.val.val.snd : CongruenceRing D.uniformizer r ⊗[A] L.stableEnd D),by
    change L.stableTensorMatrix D (CongruenceRing D.uniformizer r) (v.val.val.val.snd-u.val.val.snd)=0
    rw [map_sub]
    apply sub_eq_zero.mpr
    have he : 1+L.stableTensorMatrix D (CongruenceRing D.uniformizer r) v.val.val.val.snd =
        1+L.stableTensorMatrix D (CongruenceRing D.uniformizer r) u.val.val.snd :=
      (L.unitMonoidMatrix_coordinates D (CongruenceRing D.uniformizer r) v.val.val).symm.trans
        ((show L.unitMonoidMatrix D (CongruenceRing D.uniformizer r) v.val.val =
          L.unitMonoidMatrix D (CongruenceRing D.uniformizer r) u.val from v.property).trans
            (L.unitMonoidMatrix_coordinates D (CongruenceRing D.uniformizer r) u.val))
    exact add_left_cancel he⟩
  left_inv z := by
    apply Subtype.ext
    change (choMatrixFibreCorrection L D r hr u z (hz z)).val.val.snd-u.val.val.snd=z.val
    rw [choMatrixFibreCorrection_val L D r hr u]
    exact add_sub_cancel_left u.val.val.snd z.val
  right_inv v := by
    apply Subtype.ext
    apply Units.ext
    rw [choMatrixFibreCorrection_val L D r hr u]
    exact choMatrixFibrePoint_cancel L D r u v.val

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- The matrix fibre cardinality is the whole Mat/T index. -/
theorem matrixUnitFibre_card_eventually :
    ∀ᶠ r : ℕ in Filter.atTop, ∀ g : CongruenceSolutions D L r,
      Nat.card {v : L.stableTensorUnits D (CongruenceRing D.uniformizer r) |
        L.unitMonoidMatrix D _ v.val=g.val} =
      Nat.card ((Matrix (Fin n) (Fin n) A) ⧸
        LinearMap.range (L.smoothStageMatrixMap (L.stabilizationIndex D))) := by
  filter_upwards [L.receivingUnit_capture_eventually D,
    L.stableTensorMatrixKernel_eventually D] with r hc hk
  obtain ⟨hr,he,hcard,hzero⟩ := hk
  intro g
  obtain ⟨u,hu⟩ := hc g
  have h := (Nat.card_congr (choMatrixFibreEquiv L D r hr u hzero).symm).trans hcard
  simpa only [hu] using h

-- Finiteness is constructed from the full monoid chart,never from matrix injection.
private theorem choFiniteCount_units_finite (r : ℕ) :
    Finite (L.stableTensorUnits D (CongruenceRing D.uniformizer r)) := by
  let Rr := CongruenceRing D.uniformizer r
  letI : Finite Rr := D.quotient_finite r
  letI : Finite (L.unitMonoid D Rr) :=
    Finite.of_equiv (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A)) → Rr)
      (L.unitCoordinatesEquiv D Rr)
  exact Finite.of_injective
    (fun v : L.stableTensorUnits D Rr => v.val) Units.val_injective

/-- The same set of formal units satisfying the receiving Gram equation has
both its matrix-fibre count and its whole-Htilde rho-fibre count. -/
theorem density_Count_finite_identity_eventually :
    ∀ᶠ r : ℕ in Filter.atTop,
      congruenceCount D L r *
        Nat.card ((Matrix (Fin n) (Fin n) A) ⧸
          LinearMap.range (L.smoothStageMatrixMap (L.stabilizationIndex D))) =
      Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) *
        Nat.card ((VolumeMatrices.symmetricLattice A n) ⧸
          LinearMap.range (L.stableFormsMatrixMap D)) := by
  filter_upwards [L.matrixUnitFibre_card_eventually D,
    L.stableFormsTensorMatrixKernel_eventually D,
    L.density_MatrixKernelTarget_card_eventually D] with r hmat hkernel hrho
  obtain ⟨hr,he,hkcard,hzero⟩ := hkernel
  let Rr := CongruenceRing D.uniformizer r
  let U := L.stableTensorUnits D Rr
  let fm : U → Matrix (Fin n) (Fin n) Rr := fun u => L.unitMonoidMatrix D Rr u.val
  let fr : U → Rr ⊗[A] L.stableForms D :=
    fun u => L.stableTensorRhoDifference D Rr u.val.val.snd
  let P : U → Prop := fun u =>
    (fm u).transpose*L.gram.map (Ideal.Quotient.mk _)*fm u=L.gram.map (Ideal.Quotient.mk _)
  let S := Subtype P
  let KH := LinearMap.ker (L.stableFormsTensorMatrix D Rr)
  letI : Finite Rr := D.quotient_finite r
  letI : Finite U := choFiniteCount_units_finite L D r
  letI : Finite (Rr ⊗[A] L.stableForms D) :=
    Finite.of_equiv
      (Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n)) → Rr)
      (L.stableFormsTensorBasis D Rr).equivFun.toEquiv.symm
  letI : Fintype KH := Fintype.ofFinite KH
  letI : Fintype (CongruenceSolutions D L r) := Fintype.ofFinite _
  have hP (u : U) : P u ↔ fr u ∈ KH := by
    change (fm u).transpose*L.gram.map (algebraMap A Rr)*fm u=L.gram.map (algebraMap A Rr) ↔
      L.stableFormsTensorMatrix D Rr (L.stableTensorRhoDifference D Rr u.val.val.snd)=0
    rw [L.stableTensorRhoDifference_matrix D Rr]
    dsimp only [fm]
    rw [L.unitMonoidMatrix_coordinates D Rr]
    exact sub_eq_zero.symm
  let em : (Σ g : CongruenceSolutions D L r, {u : U // fm u=g.val}) ≃ S :=
    Equiv.sigmaSubtypeFiberEquivSubtype fm (fun _ => Iff.rfl)
  let er : (Σ t : KH, {u : U // fr u=t.val}) ≃ S :=
    Equiv.sigmaSubtypeFiberEquivSubtype fr hP
  have hm : Nat.card S =
      congruenceCount D L r * Nat.card ((Matrix (Fin n) (Fin n) A) ⧸
        LinearMap.range (L.smoothStageMatrixMap (L.stabilizationIndex D))) := by
    rw [Nat.card_congr em.symm,Nat.card_sigma]
    have hmc (g : CongruenceSolutions D L r) : Nat.card {u : U // fm u=g.val} =
        Nat.card ((Matrix (Fin n) (Fin n) A) ⧸
          LinearMap.range (L.smoothStageMatrixMap (L.stabilizationIndex D))) := hmat g
    simp_rw [hmc]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      congruenceCount,Nat.card_eq_fintype_card,Nat.cast_id]
  have hh : Nat.card S = Nat.card KH *
      Nat.card (L.wholeRhoFibreRing D →ₐ[A] Rr) := by
    rw [Nat.card_congr er.symm,Nat.card_sigma]
    have hrc (t : KH) : Nat.card {u : U // fr u=t.val} =
        Nat.card (L.wholeRhoFibreRing D →ₐ[A] Rr) := hrho t
    simp_rw [hrc]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
  rw [hkcard] at hh
  exact hm.symm.trans (hh.trans (mul_comm _ _))
end LocalDensityMass.BasedLattice
