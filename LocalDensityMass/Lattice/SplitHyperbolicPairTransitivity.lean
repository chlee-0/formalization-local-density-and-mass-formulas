import LocalDensityMass.Lattice.HyperbolicComplementSplit
import LocalDensityMass.Lattice.IsSplitHyperbolicIsometry
import TauCeti.LinearAlgebra.QuadraticForm.Prod

/-! Transport of two given singular normalized pairs by the full quadratic group. Both plane and complement maps preserve the entire Q.
All bases, complementary isometries and rank equalities are derived internally. -/
noncomputable section
open Module Submodule
universe u
namespace LocalDensityMass
variable {k V : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]

private theorem singularPlane_isometry (Q : QuadraticForm k V)
    (e f e' f' : V) (he : Q e = 0) (hf : Q f = 0)
    (hef : Q.polarBilin e f = 1) (he' : Q e' = 0) (hf' : Q f' = 0)
    (hef' : Q.polarBilin e' f' = 1) :
    let P := span k ({e,f} : Set V)
    let P' := span k ({e',f'} : Set V)
    ∃ A : (Q.restrict P).IsometryEquiv (Q.restrict P'),
      (A ⟨e,subset_span (by simp)⟩ : V) = e' ∧
      (A ⟨f,subset_span (by simp)⟩ : V) = f' := by
  classical
  let P := span k ({e,f} : Set V)
  let P' := span k ({e',f'} : Set V)
  obtain ⟨b,hbe,hbf⟩ := Quadratic.exists_hyperbolic_plane_basis Q e f hef
  obtain ⟨b',hbe',hbf'⟩ := Quadratic.exists_hyperbolic_plane_basis Q e' f' hef'
  let L : P ≃ₗ[k] P' := b.equivFun.trans b'.equivFun.symm
  have hLb (i : Fin 2) : L (b i) = b' i := by
    apply b'.equivFun.injective
    change b'.equivFun (b'.equivFun.symm (b.equivFun (b i))) = b'.equivFun (b' i)
    rw [LinearEquiv.apply_symm_apply]
    simp only [Basis.equivFun_apply,Basis.repr_self]
  have heP : (⟨e,subset_span (by simp)⟩ : P) = b 0 := Subtype.ext hbe.symm
  have hfP : (⟨f,subset_span (by simp)⟩ : P) = b 1 := Subtype.ext hbf.symm
  have hLe : (L ⟨e,subset_span (by simp)⟩ : V) = e' := by
    rw [heP,hLb]
    exact hbe'
  have hLf : (L ⟨f,subset_span (by simp)⟩ : V) = f' := by
    rw [hfP,hLb]
    exact hbf'
  have hQ (p : P) : Q (L p : V) = Q (p : V) := by
    obtain ⟨a,b,hp⟩ := mem_span_pair.mp p.property
    have hpP : p = a • (⟨e,subset_span (by simp)⟩ : P) +
        b • (⟨f,subset_span (by simp)⟩ : P) := Subtype.ext hp.symm
    have hLp : (L p : V) = a • e' + b • f' := by
      rw [hpP,map_add,map_smul,map_smul]
      change a • (L ⟨e,subset_span (by simp)⟩ : V) +
        b • (L ⟨f,subset_span (by simp)⟩ : V) = _
      rw [hLe,hLf]
    calc
      Q (L p : V) = Q (a • e' + b • f') := congrArg Q hLp
      _ = a*b := Quadratic.hyperbolic_pair_quadratic Q e' f' he' hf' hef' a b
      _ = Q (p : V) := by
        rw [← hp]
        exact (Quadratic.hyperbolic_pair_quadratic Q e f he hf hef a b).symm
  exact ⟨{toLinearEquiv := L, map_app' := hQ},hLe,hLf⟩

/-- TWO GIVEN singular normalized pairs are related by a member of the
full O(Q), over any characteristic-two field. The zero complement is
included. No pair existence is asserted in the zero-dimensional ambient space. -/
theorem isSplit_exists_orthogonal_map_singularPair [FiniteDimensional k V]
    (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate)
    (r : ℕ) (hdim : finrank k V = 2*r)
    (hsplit : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q)
    (e f e' f' : V) (he : Q e = 0) (hf : Q f = 0)
    (hef : Q.polarBilin e f = 1) (he' : Q e' = 0) (hf' : Q f' = 0)
    (hef' : Q.polarBilin e' f' = 1) :
    ∃ g : Quadratic.orthogonalGroup Q, g.val e = e' ∧ g.val f = f' := by
  classical
  let P := span k ({e,f} : Set V)
  let P' := span k ({e',f'} : Set V)
  let C := LinearMap.BilinForm.orthogonal Q.polarBilin P
  let C' := LinearMap.BilinForm.orthogonal Q.polarBilin P'
  have hPC := (Quadratic.hyperbolic_pair_complement Q hB e f hef).1
  have hPC' := (Quadratic.hyperbolic_pair_complement Q hB e' f' hef').1
  obtain ⟨_,_,hCN,hCd⟩ := Quadratic.nondegenerate_polarPair_stabilizer_equiv Q hB e f hef
  obtain ⟨_,_,hCN',hCd'⟩ := Quadratic.nondegenerate_polarPair_stabilizer_equiv Q hB e' f' hef'
  change finrank k C + 2 = finrank k V at hCd
  change finrank k C' + 2 = finrank k V at hCd'
  have hpos : 1 ≤ r := by omega
  have hdC : finrank k C = 2*(r-1) := by omega
  have hdC' : finrank k C' = 2*(r-1) := by omega
  have hsC : ClassicalCriteria.FiniteQuadraticOrders.IsSplit (Q.comp C.subtype) :=
    (isSplit_iff_hyperbolicComplement Q hB r hdim e f he hf hef).mp hsplit
  have hsC' : ClassicalCriteria.FiniteQuadraticOrders.IsSplit (Q.comp C'.subtype) :=
    (isSplit_iff_hyperbolicComplement Q hB r hdim e' f' he' hf' hef').mp hsplit
  obtain ⟨I⟩ := isSplit_hyperbolicIsometry (Q.comp C.subtype) (r-1) hCN hdC hsC
  obtain ⟨I'⟩ := isSplit_hyperbolicIsometry (Q.comp C'.subtype) (r-1) hCN' hdC' hsC'
  let J := I.symm.trans I'
  obtain ⟨A,hAe,hAf⟩ := singularPlane_isometry Q e f e' f' he hf hef he' hf' hef'
  let D := QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q P hPC
  let D' := QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q P' hPC'
  let E := D.symm.trans ((A.prod J).trans D')
  have happ (p : P) (c : C) : E ((p:V)+(c:V)) = (A p:V)+(J c:V) := by
    change D' ((A.prod J) (D.symm (D (p,c)))) = _
    rw [QuadraticMap.IsometryEquiv.symm_apply_apply]
    rfl
  refine ⟨⟨E.toLinearEquiv,E.map_app⟩,?_,?_⟩
  · change E e = e'
    have hE : E e = (A ⟨e,subset_span (by simp)⟩ : V) := by
      simpa only [ZeroMemClass.coe_zero,map_zero,add_zero] using
        happ ⟨e,subset_span (by simp)⟩ 0
    exact hE.trans hAe
  · change E f = f'
    have hF : E f = (A ⟨f,subset_span (by simp)⟩ : V) := by
      simpa only [ZeroMemClass.coe_zero,map_zero,add_zero] using
        happ ⟨f,subset_span (by simp)⟩ 0
    exact hF.trans hAf

end LocalDensityMass
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same even residual full group transports both members of
two GIVEN singular normalized pairs. Full polar and half-dimension are derived
internally, with splitness retained and no caller certificate. -/
theorem density_residualEven_orthogonal_map_singularPair (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (hsplit : letI := L.residualModule D i
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i))
    (e f e' f' : L.Residual D i)
    (he : letI := L.residualModule D i; L.residualQuadratic D i e = 0)
    (hf : letI := L.residualModule D i; L.residualQuadratic D i f = 0)
    (hef : letI := L.residualModule D i; (L.residualQuadratic D i).polarBilin e f = 1)
    (he' : letI := L.residualModule D i; L.residualQuadratic D i e' = 0)
    (hf' : letI := L.residualModule D i; L.residualQuadratic D i f' = 0)
    (hef' : letI := L.residualModule D i; (L.residualQuadratic D i).polarBilin e' f' = 1) :
    ∃ g : L.residualOrthogonalGroup D i, g.val e = e' ∧ g.val f = f' := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hd : finrank κ (L.Residual D i) = 2*(L.residualDimension D i / 2) := by
    change L.residualDimension D i = 2*(L.residualDimension D i / 2)
    omega
  have hp : Even (finrank κ (L.Residual D i)) :=
    ⟨L.residualDimension D i / 2, by omega⟩
  have hk : LinearMap.ker (L.residualQuadratic D i).polarBilin = ⊥ :=
    Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
      (L.residual_quadratic_radical_eq_bot D i) hp
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB : (L.residualQuadratic D i).polarBilin.Nondegenerate :=
    hr.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  exact isSplit_exists_orthogonal_map_singularPair (L.residualQuadratic D i) hB _ hd
    hsplit e f e' f' he hf hef he' hf' hef'

end LocalDensityMass.BasedLattice
