import LocalDensityMass.Foundations.GroupSchemes.IsSplitContainingSingular
import LocalDensityMass.Foundations.OrthogonalGroups.PolarPairStabilizer

/-! Splitness passes in both directions across the polar
complement of a specified singular normalized plane. All subspaces are in the
carriers; neither a Witt extension nor transitivity is assumed. -/
noncomputable section
open Module Submodule
namespace LocalDensityMass
universe u
variable {k V : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- The same quadratic form is split exactly when its hyperbolic-plane polar complement is split. The zero complement is included. -/
theorem isSplit_iff_hyperbolicComplement (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ) (hdim : finrank k V = 2 * r)
    (e f : V) (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1) :
    let C := LinearMap.BilinForm.orthogonal Q.polarBilin (span k ({e,f} : Set V))
    ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q ↔
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit (Q.comp C.subtype) := by
  classical
  let P := span k ({e,f} : Set V)
  let C := LinearMap.BilinForm.orthogonal Q.polarBilin P
  change ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q ↔
    ClassicalCriteria.FiniteQuadraticOrders.IsSplit (Q.comp C.subtype)
  obtain ⟨_,_,_,hC⟩ := Quadratic.nondegenerate_polarPair_stabilizer_equiv Q hB e f hef
  change finrank k C + 2 = finrank k V at hC
  have hpos : 1 ≤ r := by omega
  have hCd : finrank k C = 2 * (r - 1) := by omega
  have hfe : Q.polarBilin f e = 1 := (QuadraticMap.polar_comm Q f e).trans hef
  have hem : e ∈ P := subset_span (by simp)
  have hfm : f ∈ P := subset_span (by simp)
  constructor
  · intro hs
    obtain ⟨S,hSd,hSQ,heS⟩ :=
      isSplit_exists_singularHalfspace_containing Q r hB hdim hs e he
    let l : S →ₗ[k] k := (Q.polarBilin f).comp S.subtype
    have hl : l ≠ 0 := by
      intro hz
      have h := LinearMap.congr_fun hz ⟨e,heS⟩
      change Q.polarBilin f e = 0 at h
      exact one_ne_zero (hfe.symm.trans h)
    have hkd := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    have hkerC : ∀ x : l.ker, (x.val : V) ∈ C := by
      intro x
      have hex : Q.polarBilin e (x.val : V) = 0 := by
        change Q (e + (x.val : V)) - Q e - Q (x.val : V) = 0
        rw [hSQ ⟨e + (x.val : V), S.add_mem heS x.val.property⟩, he, hSQ x.val]
        ring
      have hfx : Q.polarBilin f (x.val : V) = 0 := by
        have hx := x.property
        change l x.val = 0 at hx
        exact hx
      change ∀ p ∈ P, Q.polarBilin p (x.val : V) = 0
      intro p hp
      obtain ⟨a,b,hp⟩ := mem_span_pair.mp hp
      rw [← hp]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hex, hfx, smul_zero, zero_add]
    let m : l.ker →ₗ[k] V := S.subtype.comp l.ker.subtype
    let j : l.ker →ₗ[k] C := m.codRestrict C hkerC
    have hj : Function.Injective j := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : C => (z : V)) h
    have hjd := LinearMap.finrank_range_of_inj hj
    refine ⟨j.range, ?_, ?_⟩
    · omega
    · rintro ⟨c,hc⟩
      obtain ⟨x,rfl⟩ := hc
      change Q (x.val : V) = 0
      exact hSQ x.val
  · rintro ⟨T,hTd,hT⟩
    have hTr : finrank k T = r - 1 := by simpa [hCd] using hTd
    let A : Submodule k V := T.map C.subtype
    have hAC : A ≤ C := by
      rintro x ⟨c,_,rfl⟩
      exact c.property
    have heA : e ∉ A := by
      intro h
      have hz : Q.polarBilin f e = 0 := (hAC h) f hfm
      exact one_ne_zero (hfe.symm.trans hz)
    have hAd : finrank k A = finrank k T :=
      Submodule.finrank_map_subtype_eq C T
    have hSd := Submodule.finrank_sup_span_singleton heA
    refine ⟨A ⊔ span k ({e} : Set V), ?_, ?_⟩
    · omega
    · intro s
      obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp s.property
      obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hb
      obtain ⟨w,hw,hwa⟩ := Submodule.mem_map.mp ha
      have hqw : Q (w : V) = 0 := hT ⟨w,hw⟩
      have hpol : QuadraticMap.polar Q (w : V) e = 0 :=
        (QuadraticMap.polar_comm Q (w : V) e).trans (w.property e hem)
      change Q (s : V) = 0
      rw [← hab, ← hwa, ← ht]
      change Q ((w : V) + t • e) = 0
      rw [QuadraticMap.map_add Q, Q.map_smul, hqw, he, smul_zero,
        zero_add, zero_add, QuadraticMap.polar_smul_right, hpol, smul_zero]

end LocalDensityMass

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Splitness of the same even residual form is equivalent to splitness on the true polar complement of its singular normalized pair. -/
theorem density_residualEven_isSplit_iff_hyperbolicComplement (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0) (e f : L.Residual D i)
    (he : letI := L.residualModule D i; L.residualQuadratic D i e = 0)
    (hf : letI := L.residualModule D i; L.residualQuadratic D i f = 0)
    (hef : letI := L.residualModule D i; (L.residualQuadratic D i).polarBilin e f = 1) :
    letI := L.residualModule D i
    let C := LinearMap.BilinForm.orthogonal (L.residualQuadratic D i).polarBilin
      (span κ ({e,f} : Set (L.Residual D i)))
    ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i) ↔
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit ((L.residualQuadratic D i).comp C.subtype) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hd : finrank κ (L.Residual D i) = 2 * (L.residualDimension D i / 2) := by
    change L.residualDimension D i = 2 * (L.residualDimension D i / 2)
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
  exact isSplit_iff_hyperbolicComplement (L.residualQuadratic D i) hB _ hd e f he hf hef

end LocalDensityMass.BasedLattice
