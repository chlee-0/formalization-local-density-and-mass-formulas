import LocalDensityMass.Foundations.LatticeTheory.InitialNormFrame
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Exterior value comparison for the initial norm matrix. -/
noncomputable section
open scoped BigOperators Matrix TensorProduct
namespace LocalDensityMass.BasedLattice
private theorem originalPairProduct {R : Type*} [CommMonoid R] {n : ℕ} (a : Fin n → R) :
    (∏ s : Set.powersetCard (Fin n) 2, ∏ i ∈ (s : Finset (Fin n)), a i) =
      (∏ i, a i)^(n-1) := by
  classical
  let t := (Finset.univ : Finset (Fin n)).powersetCard 2
  let e : Set.powersetCard (Fin n) 2 ≃ ↥t :=
    { toFun := fun s => ⟨s.1,Finset.mem_powersetCard_univ.mpr s.2⟩
      invFun := fun s => ⟨s.1,Finset.mem_powersetCard_univ.mp s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : (∏ s : Set.powersetCard (Fin n) 2, ∏ i ∈ (s : Finset (Fin n)),a i) =
      ∏ s ∈ t, ∏ i ∈ s,a i :=
    (Fintype.prod_equiv e
      (fun s : Set.powersetCard (Fin n) 2 => ∏ i ∈ (s : Finset (Fin n)),a i)
      (fun s : ↥t => ∏ i ∈ s.1,a i) (fun _ => rfl)).trans
        (Finset.prod_coe_sort t (fun s : Finset (Fin n) => ∏ i ∈ s,a i))
  rw [he]
  calc
    (∏ s ∈ t, ∏ i ∈ s, a i) = ∏ s ∈ t, ∏ i : Fin n, if i ∈ s then a i else 1 := by
      apply Finset.prod_congr rfl
      intro s hs
      rw [← Finset.prod_filter]
      simp
    _ = ∏ i : Fin n, ∏ s ∈ t, if i ∈ s then a i else 1 := Finset.prod_comm
    _ = ∏ i : Fin n, (a i)^(n-1) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [← Finset.prod_filter,Finset.prod_const]
      have hc : (t.filter (fun s => i ∈ s)).card=n-1 := by
        have h := Finset.card_filter_powersetCard_subset {i}
          (Finset.univ : Finset (Fin n)) 2 (Finset.subset_univ _) (by simp)
        simpa only [t,Finset.singleton_subset_iff,Finset.card_singleton,
          Finset.card_univ,Fintype.card_fin,Nat.reduceSub,Nat.choose_one_right] using h
      rw [hc]
    _ = (∏ i, a i)^(n-1) := Finset.prod_pow _ _ _

private theorem originalDiagonalExteriorDet {F : Type*} [Field F] {n : ℕ} (a : Fin n → F) :
    LinearMap.det (exteriorPower.map 2 (Matrix.diagonal a).toLin') = (∏ i,a i)^(n-1) := by
  classical
  let b := Pi.basisFun F (Fin n)
  let be := b.exteriorPower 2
  have hd : ∀ i,(Matrix.diagonal a).toLin' (b i)=a i • b i := by
    intro i
    change (Matrix.diagonal a)*ᵥ (b i)=a i • b i
    simpa only [b,Pi.basisFun_apply] using
      (Matrix.diagonal_mulVec_single a i 1).trans (Pi.single_smul' i (a i) 1)
  have hm : LinearMap.toMatrix be be (exteriorPower.map 2 (Matrix.diagonal a).toLin') =
      Matrix.diagonal (fun s : Set.powersetCard (Fin n) 2 => ∏ i ∈ (s : Finset (Fin n)),a i) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hj : exteriorPower.map 2 (Matrix.diagonal a).toLin' (be j) =
        (∏ i ∈ (j : Finset (Fin n)),a i) • be j :=
      b.map_exteriorPower_of_apply _ a hd 2 j
    rw [hj,map_smul,Finsupp.smul_apply,Module.Basis.repr_self,Finsupp.single_apply]
    simp only [smul_eq_mul,Matrix.diagonal_apply]
    by_cases h : j=i
    · subst j
      simp
    · have hi : i≠j := Ne.symm h
      simp [h,hi]
  rw [← LinearMap.det_toMatrix be,hm,Matrix.det_diagonal,originalPairProduct]

private theorem originalExteriorDet_mul {F : Type*} [Field F] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) F) :
    LinearMap.det (exteriorPower.map 2 (M*N).toLin') =
      LinearMap.det (exteriorPower.map 2 M.toLin') *
      LinearMap.det (exteriorPower.map 2 N.toLin') := by
  rw [Matrix.toLin'_mul,exteriorPower.map_comp,LinearMap.det_comp]

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

private theorem originalExteriorIntegralEquiv_value
    (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) :
    DVR.value D.uniformizer D.uniformizer_irreducible
      (LinearMap.det (exteriorPower.map 2
        ((LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
          e.toLinearMap).map (algebraMap A F)).toLin'))=0 := by
  let bA := (Pi.basisFun A (Fin n)).exteriorPower 2
  let bF := (Pi.basisFun F (Fin n)).exteriorPower 2
  let C := LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n)) e.toLinearMap
  have hC : C.toLin'=e.toLinearMap := by
    simp only [C,LinearMap.toMatrix_eq_toMatrix',Matrix.toLin'_toMatrix']
  let extEquiv : (⋀[A]^2 (Fin n → A)) ≃ₗ[A] (⋀[A]^2 (Fin n → A)) :=
    LinearEquiv.ofLinearMap (exteriorPower.map 2 e.toLinearMap)
      (exteriorPower.map 2 e.symm.toLinearMap)
      (re₁₂:=RingHomInvPair.ids) (re₂₁:=RingHomInvPair.ids)
      (by rw [← exteriorPower.map_comp];simp)
      (by rw [← exteriorPower.map_comp];simp)
  let B := LinearMap.toMatrix bA bA (exteriorPower.map 2 e.toLinearMap)
  have hunit : IsUnit B.det := by
    exact extEquiv.isUnit_det bA bA
  have hmat : B.map (algebraMap A F) =
      LinearMap.toMatrix bF bF (exteriorPower.map 2 (C.map (algebraMap A F)).toLin') := by
    simpa only [RingHom.mapMatrix_apply,hC] using
      (RingHom.map_toMatrix_exteriorPower (algebraMap A F) 2 C)
  have hdet : LinearMap.det (exteriorPower.map 2 (C.map (algebraMap A F)).toLin') =
      algebraMap A F B.det := by
    rw [← LinearMap.det_toMatrix bF,← hmat]
    simpa only [RingHom.mapMatrix_apply] using ((algebraMap A F).map_det B).symm
  change DVR.value D.uniformizer D.uniformizer_irreducible
    (LinearMap.det (exteriorPower.map 2 (C.map (algebraMap A F)).toLin'))=0
  rw [hdet]
  obtain ⟨u,hu⟩ := hunit
  rw [← hu]
  simpa using (DVR.value_unit_mul_pow (F:=F) D.uniformizer D.uniformizer_irreducible u 0)

private theorem originalIntegralEquiv_value (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) :
    DVR.value D.uniformizer D.uniformizer_irreducible
      (((LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
        e.toLinearMap).map (algebraMap A F)).det)=0 := by
  have hunit := e.isUnit_det (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
  obtain ⟨u,hu⟩ := hunit
  have hd := ((algebraMap A F).map_det
    (LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n)) e.toLinearMap)).symm
  simp only [RingHom.mapMatrix_apply] at hd
  rw [hd,← hu]
  simpa using DVR.value_unit_mul_pow (F:=F) D.uniformizer D.uniformizer_irreducible u 0

private theorem initialNormMatrix_injective :
    Function.Injective (L.initialNormInclusionMatrix D).mulVecLin := by
  let C := L.initialNormInclusionMatrix D
  let φ := algebraMap A F
  have hd : (C.map φ).det = φ C.det := by
    simpa only [RingHom.mapMatrix_apply] using (φ.map_det C).symm
  have hdet : (C.map φ).det ≠ 0 := by
    rw [hd]
    simpa only [map_zero] using
      (IsFractionRing.injective A F).ne (L.initialNormInclusionMatrix_det_ne_zero D)
  have hunit : IsUnit (C.map φ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hf := Matrix.mulVec_injective_of_isUnit hunit
  intro x y hxy
  have hF : (C.map φ) *ᵥ (φ ∘ x) = (C.map φ) *ᵥ (φ ∘ y) := by
    funext i
    rw [← RingHom.map_mulVec,← RingHom.map_mulVec]
    exact congrArg φ (congrFun hxy i)
  have h := hf hF
  funext i
  exact IsFractionRing.injective A F (congrFun h i)

private theorem initialNormMatrix_smith_bases :
    ∃ (bdom bcod : Module.Basis (Fin n) A (Fin n → A)) (a : Fin n → A),
      (∀ i, (L.initialNormInclusionMatrix D).mulVecLin (bdom i) = a i • bcod i) ∧ ∀ i, a i ≠ 0 := by
  let f := (L.initialNormInclusionMatrix D).mulVecLin
  have hf : Function.Injective f := L.initialNormMatrix_injective D
  have hr : Module.finrank A (LinearMap.range f) = Module.finrank A (Fin n → A) :=
    LinearMap.finrank_range_of_inj hf
  obtain ⟨bcod,a,bN,ha⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    (N:=LinearMap.range f) (Pi.basisFun A (Fin n)) hr
  let e := LinearEquiv.ofInjective f hf
  let bdom := bN.map e.symm
  have he (i : Fin n) : f (bdom i) = (bN i : Fin n → A) := by
    change (e (e.symm (bN i)) : Fin n → A) = _
    rw [e.apply_symm_apply]
  refine ⟨bdom,bcod,a,fun i => (he i).trans (ha i),?_⟩
  intro i hi
  have hz : (bN i : Fin n → A)=0 := by rw [ha i,hi,zero_smul]
  exact bN.ne_zero i (Subtype.ext hz)

private theorem initialNormMatrix_smith_exterior_unit_changes :
    ∃ (bdom bcod : Module.Basis (Fin n) A (Fin n → A)) (a : Fin n → A),
      (∀ i, (L.initialNormInclusionMatrix D).mulVecLin (bdom i)=a i • bcod i) ∧
      (∀ i,a i ≠ 0) ∧
      DVR.value D.uniformizer D.uniformizer_irreducible
        (LinearMap.det (exteriorPower.map 2
          ((LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
            bdom.equivFun.symm.toLinearMap).map (algebraMap A F)).toLin'))=0 ∧
      DVR.value D.uniformizer D.uniformizer_irreducible
        (LinearMap.det (exteriorPower.map 2
          ((LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
            bcod.equivFun.symm.toLinearMap).map (algebraMap A F)).toLin'))=0 := by
  obtain ⟨bdom,bcod,a,ha,hne⟩ := L.initialNormMatrix_smith_bases D
  exact ⟨bdom,bcod,a,ha,hne,
    originalExteriorIntegralEquiv_value D bdom.equivFun.symm,
    originalExteriorIntegralEquiv_value D bcod.equivFun.symm⟩

theorem initialNorm_exterior_det_value :
    DVR.value D.uniformizer D.uniformizer_irreducible
      (LinearMap.det (exteriorPower.map 2 ((L.initialNormInclusionMatrix D).map (algebraMap A F)).toLin')) =
      (n-1) • DVR.value D.uniformizer D.uniformizer_irreducible
        ((L.initialNormInclusionMatrix D).map (algebraMap A F)).det := by
  classical
  obtain ⟨bd,bc,a,ha,hne,hPd,hQd⟩ := L.initialNormMatrix_smith_exterior_unit_changes D
  let b := Pi.basisFun A (Fin n)
  let P := LinearMap.toMatrix b b bd.equivFun.symm.toLinearMap
  let Q := LinearMap.toMatrix b b bc.equivFun.symm.toLinearMap
  have hcol (bb : Module.Basis (Fin n) A (Fin n → A)) (i j : Fin n) :
      LinearMap.toMatrix b b bb.equivFun.symm.toLinearMap i j=bb j i := by
    rw [LinearMap.toMatrix_eq_toMatrix',LinearMap.toMatrix'_apply]
    change bb.equivFun.symm (Pi.single j 1) i=bb j i
    have hj : bb.equivFun (bb j)=Pi.single j 1 := by
      ext k
      rw [bb.equivFun_self]
      by_cases h : j=k
      · subst k
        simp
      · have hk : k≠j := Ne.symm h
        simp [Pi.single_apply,h,hk]
    rw [← hj,bb.equivFun.symm_apply_apply]
  have hP (i j) : P i j=bd j i := hcol bd i j
  have hQ (i j) : Q i j=bc j i := hcol bc i j
  have hfac : (L.initialNormInclusionMatrix D)*P=Q*Matrix.diagonal a := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (∑ k,(L.initialNormInclusionMatrix D) i k*P k j)=Q i j*a j
    simpa only [hP,hQ,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun (ha j) i
  let φ := algebraMap A F
  let G := (L.initialNormInclusionMatrix D).map φ
  let PF := P.map φ
  let QF := Q.map φ
  let aF := fun i => φ (a i)
  have hfacF : G*PF=QF*Matrix.diagonal aF := by
    have h := congrArg (RingHom.mapMatrix φ) hfac
    simpa only [map_mul,RingHom.mapMatrix_apply,Matrix.diagonal_map (map_zero φ)] using h
  have hP0 : DVR.value D.uniformizer D.uniformizer_irreducible PF.det=0 :=
    originalIntegralEquiv_value D bd.equivFun.symm
  have hQ0 : DVR.value D.uniformizer D.uniformizer_irreducible QF.det=0 :=
    originalIntegralEquiv_value D bc.equivFun.symm
  have hv : DVR.value D.uniformizer D.uniformizer_irreducible G.det =
      DVR.value D.uniformizer D.uniformizer_irreducible (∏ i,aF i) := by
    have h := congrArg (DVR.value D.uniformizer D.uniformizer_irreducible)
      (congrArg Matrix.det hfacF)
    simpa only [Matrix.det_mul,Matrix.det_diagonal,DVR.value_mul,hP0,hQ0,
      add_zero,zero_add] using h
  have he := congrArg (DVR.value D.uniformizer D.uniformizer_irreducible)
    (congrArg (fun M : Matrix (Fin n) (Fin n) F =>
      LinearMap.det (exteriorPower.map 2 M.toLin')) hfacF)
  rw [originalExteriorDet_mul,originalExteriorDet_mul,
    originalDiagonalExteriorDet,DVR.value_mul,DVR.value_mul] at he
  change DVR.value D.uniformizer D.uniformizer_irreducible
    (LinearMap.det (exteriorPower.map 2 PF.toLin'))=0 at hPd
  change DVR.value D.uniformizer D.uniformizer_irreducible
    (LinearMap.det (exteriorPower.map 2 QF.toLin'))=0 at hQd
  rw [hPd,hQd,add_zero,zero_add] at he
  change _ = (n-1) • DVR.value D.uniformizer D.uniformizer_irreducible G.det
  calc
    _ = _ := he
    _ = (n-1) • DVR.value D.uniformizer D.uniformizer_irreducible (∏ i,aF i) :=
      (DVR.additiveValuation D.uniformizer D.uniformizer_irreducible).map_pow _ _
    _ = _ := congrArg (fun x => (n-1) • x) hv.symm

/-- Finite signed value of the exterior-square of the same B0 inclusion matrix.
Its identification with the J0 basis/frame remains a separate application. -/
theorem initialNorm_exterior_signed_value :
    DVR.value D.uniformizer D.uniformizer_irreducible
      (LinearMap.det (exteriorPower.map 2
        ((L.initialNormInclusionMatrix D).map (algebraMap A F)).toLin')) =
      (n-1) • (((L.normCongruenceIndex D 0).toNat : ℤ) : WithTop ℤ) := by
  rw [L.initialNorm_exterior_det_value D,L.initialNormInclusionMatrix_signed_value D]

end LocalDensityMass.BasedLattice
