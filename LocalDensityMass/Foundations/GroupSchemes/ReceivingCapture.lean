import LocalDensityMass.Foundations.FiniteGroups.FiniteCapture
import LocalDensityMass.Foundations.FlatDescent.StableTensorLower
import LocalDensityMass.Foundations.GroupSchemes.ResidueUnit
import LocalDensityMass.Foundations.GroupSchemes.WholeRhoModelIso

noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance receivingCaptureEndAddGroup : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance receivingCaptureStageAddGroup (m : ℕ) : AddCommGroup (L.smoothStage m) :=
  Module.addCommMonoidToAddCommGroup A

-- The lower scalar supplies an integral depth into pi*T. Only the unit is inverted.
private theorem choReceivingCapture_depth :
    ∃ s : ℕ, 0<s ∧ ∃ h : Matrix (Fin n) (Fin n) A →ₗ[A]
      L.smoothStage (L.stabilizationIndex D),
      ∀ M, L.smoothStageMatrixMap (L.stabilizationIndex D)
        (D.uniformizer • h M) = D.uniformizer^s • M := by
  let c : A := (2:A)*L.gram.det
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) L.initialEnd_gramBound.1
  obtain ⟨s,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc D.uniformizer_irreducible
  let h : Matrix (Fin n) (Fin n) A →ₗ[A]
      L.smoothStage (L.stabilizationIndex D) :=
    (↑u⁻¹ : A) • L.smoothStageMatrixLower (L.stabilizationIndex D)
  refine ⟨s+1,Nat.zero_lt_succ s,h,fun M => ?_⟩
  change L.smoothStageMatrixMap (L.stabilizationIndex D)
    (D.uniformizer • ((↑u⁻¹ : A) • L.smoothStageMatrixLower
      (L.stabilizationIndex D) M)) = _
  rw [map_smul,map_smul,L.smoothStageMatrixLower_matrix,smul_smul,smul_smul]
  have he : D.uniformizer*((↑u⁻¹:A)*c) = D.uniformizer^(s+1) := by
    rw [hu]
    calc
      D.uniformizer*((↑u⁻¹:A)*((u:A)*D.uniformizer^s)) = D.uniformizer*D.uniformizer^s := by
        rw [← mul_assoc (↑u⁻¹:A),Units.inv_mul,one_mul]
      _ = D.uniformizer^(s+1) := by rw [pow_succ];ring
  simpa only [c,mul_assoc] using congrArg (fun a : A => a • M) he

-- The congruence ideal gives an integral full matrix difference. No receiver division.
private theorem choReceivingCapture_difference (r s : ℕ) (hs : s≤r)
    (g : Matrix (Fin n) (Fin n) (CongruenceRing D.uniformizer r))
    (a : Matrix (Fin n) (Fin n) A)
    (ha : a.map (algebraMap A (CongruenceRing D.uniformizer s)) =
      g.map (Ideal.Quotient.factorₐ A
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow D.uniformizer hs)))) :
    ∃ M : Matrix (Fin n) (Fin n) A,
      g-a.map (algebraMap A (CongruenceRing D.uniformizer r)) =
        (D.uniformizer^s • M).map (algebraMap A (CongruenceRing D.uniformizer r)) := by
  choose b hb using fun i j => Ideal.Quotient.mk_surjective (g i j)
  have hd (i j : Fin n) : D.uniformizer^s ∣ b i j-a i j := by
    have he := congrArg (fun N : Matrix (Fin n) (Fin n) (CongruenceRing D.uniformizer s) => N i j) ha
    change Ideal.Quotient.mk (Ideal.span {D.uniformizer^s}) (a i j) =
      (Ideal.Quotient.factorₐ A
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow D.uniformizer hs))) (g i j) at he
    rw [← hb i j] at he
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he.symm)
  choose m hm using hd
  let M : Matrix (Fin n) (Fin n) A := m
  refine ⟨M,?_⟩
  ext i j
  change g i j-Ideal.Quotient.mk (Ideal.span {D.uniformizer^r}) (a i j) =
    Ideal.Quotient.mk (Ideal.span {D.uniformizer^r}) (D.uniformizer^s*M i j)
  rw [← hb i j,← map_sub]
  exact congrArg (Ideal.Quotient.mk (Ideal.span {D.uniformizer^r})) (hm i j)

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Every sufficiently deep Gram matrix is the matrix of a formal unit over THAT same quotient. No integral lift of this finite solution is asserted. -/
theorem receivingUnit_capture_eventually :
    ∀ᶠ r : ℕ in Filter.atTop, ∀ g : CongruenceSolutions D L r,
      ∃ u : L.stableTensorUnits D (CongruenceRing D.uniformizer r),
        L.unitMonoidMatrix D _ u.val = g.val := by
  obtain ⟨s,hs,h,hh⟩ := choReceivingCapture_depth L D
  filter_upwards [L.integralUnit_fixedLevel_capture D s] with r hc
  obtain ⟨hsr,hc⟩ := hc
  have hr : 0<r := lt_of_lt_of_le hs hsr
  intro g
  obtain ⟨uA,huA⟩ := hc g
  obtain ⟨M,hM⟩ := choReceivingCapture_difference D r s hsr g.val
    (L.unitMonoidMatrix D A uA.val) huA
  let Rr := CongruenceRing D.uniformizer r
  let q : A →ₐ[A] Rr := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer^r})
  let u : L.stableTensorUnits D Rr := L.stableTensorUnitScalarMap D q uA
  let Z : Rr ⊗[A] L.stableEnd D := 1 ⊗ₜ[A] (D.uniformizer • h M)
  have hu : L.unitMonoidMatrix D Rr u.val =
      (L.unitMonoidMatrix D A uA.val).map q :=
    L.unitMonoidMatrix_natural D q uA.val
  have hZ : L.stableTensorMatrix D Rr Z = g.val-L.unitMonoidMatrix D Rr u.val := by
    rw [hu]
    calc
      _ = (L.smoothStageMatrixMap (L.stabilizationIndex D)
          (D.uniformizer • h M)).map (algebraMap A Rr) := by
        change L.stableTensorMatrix D Rr
          (1 ⊗ₜ[A] (D.uniformizer • h M : L.smoothStage (L.stabilizationIndex D))) =
            (D.uniformizer • h M : L.smoothStage (L.stabilizationIndex D)).val.val.map
              (algebraMap A Rr)
        simpa only [one_smul] using L.stableTensorMatrix_tmul D Rr 1 (D.uniformizer • h M)
      _ = (D.uniformizer^s • M).map (algebraMap A Rr) :=
        congrArg (fun N : Matrix (Fin n) (Fin n) A => N.map (algebraMap A Rr)) (hh M)
      _ = _ := hM.symm
  have hZzero : letI : Algebra A κ := D.reduction.toAlgebra
      ScalarExtension.map (D.densityResidueReduction r hr) Z=0 := by
    letI : Algebra A κ := D.reduction.toAlgebra
    change ScalarExtension.map (D.densityResidueReduction r hr)
      ((1:Rr) ⊗ₜ[A] (D.uniformizer • h M : L.smoothStage (L.stabilizationIndex D)))=0
    rw [ScalarExtension.map_tmul,map_one]
    change (1:κ) ⊗ₜ[A] (D.uniformizer • h M)=0
    rw [TensorProduct.tmul_smul]
    change (D.reduction D.uniformizer * (1:κ)) ⊗ₜ[A] h M=0
    rw [D.reduction_uniformizer,zero_mul,TensorProduct.zero_tmul]
  obtain ⟨v,hv⟩ := L.residueUnit_add_isUnit D r hr u Z hZzero
  refine ⟨v,?_⟩
  rw [hv,L.unitMonoidMatrix_coordinates D Rr]
  change 1+L.stableTensorMatrix D Rr (u.val.val.snd+Z)=g.val
  rw [map_add]
  calc
    _ = (1+L.stableTensorMatrix D Rr u.val.val.snd)+
        L.stableTensorMatrix D Rr Z := by abel
    _ = L.unitMonoidMatrix D Rr u.val+L.stableTensorMatrix D Rr Z := by
      rw [L.unitMonoidMatrix_coordinates D Rr]
    _ = g.val := by rw [hZ];abel
end LocalDensityMass.BasedLattice
