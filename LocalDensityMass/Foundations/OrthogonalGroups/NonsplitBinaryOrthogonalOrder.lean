import LocalDensityMass.Foundations.OrthogonalGroups.NonsplitBinaryNormOrbit
import LocalDensityMass.Foundations.OrthogonalGroups.GeometricRegularOrthogonal

/-! The norm-one vector stabilizer of a binary characteristic-two Q.
This closes the nonsplit binary full-group base. All-r order assembly is separate. -/
noncomputable section
open Module Submodule
universe u
namespace LocalDensityMass.Quadratic
variable {k V : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- A partner witnesses that the Q-symmetry is nontrivial.
Every element of the norm-one vector stabilizer is identity or that
symmetry. No finite-field, splitness, chosen basis or partner premise. -/
theorem normOne_binary_stabilizer_dichotomy (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (hdim : finrank k V = 2)
    (e : V) (he : Q e = 1) :
    let s := quadraticSymmetry Q e (by rw [he]; exact one_ne_zero)
    ∃ f : V, Q.polarBilin e f = 1 ∧ s.val f = f + e ∧
      ∀ g : MulAction.stabilizer (orthogonalGroup Q) e, g.val = 1 ∨ g.val = s := by
  classical
  let s := quadraticSymmetry Q e (by rw [he]; exact one_ne_zero)
  have he0 : e ≠ 0 := by
    intro h
    have hq := he
    rw [h,Q.map_zero] at hq
    exact zero_ne_one hq
  obtain ⟨w,hw,_⟩ := exists_common_pairing Q.polarBilin hB e e he0 he0
  let f : V := (Q.polarBilin e w)⁻¹ • w
  have hef : Q.polarBilin e f = 1 := by
    dsimp [f]
    rw [map_smul]
    exact inv_mul_cancel₀ hw
  have hraw : QuadraticMap.polar Q e f = 1 := hef
  have hfe : QuadraticMap.polar Q f e = 1 := (QuadraticMap.polar_comm Q f e).trans hraw
  obtain ⟨b,_,_⟩ := exists_hyperbolic_plane_basis Q e f hraw
  have hPdim : finrank k (span k ({e,f} : Set V)) = 2 := by
    simpa using Module.finrank_eq_card_basis b
  have hP : span k ({e,f} : Set V) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hPdim.trans hdim.symm)
  have hext (g h : orthogonalGroup Q) (hge : g.val e = h.val e)
      (hgf : g.val f = h.val f) : g = h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨a,c,hx⟩ := mem_span_pair.mp (show x ∈ span k ({e,f} : Set V) by rw [hP]; trivial)
    calc
      g.val x = a • g.val e + c • g.val f := by rw [← hx,map_add,g.val.map_smul a e,g.val.map_smul c f]
      _ = a • h.val e + c • h.val f := by rw [hge,hgf]
      _ = h.val x := by rw [← hx,map_add,h.val.map_smul a e,h.val.map_smul c f]
  have hse : s.val e = e := by
    simp only [s,quadraticSymmetry_apply,symmetry_polar_self,zero_div,zero_smul,add_zero]
  have hsf : s.val f = f + e := by
    simp only [s,quadraticSymmetry_apply,hfe,he,div_self one_ne_zero,one_smul]
  refine ⟨f,hef,hsf,?_⟩
  intro g
  have hg : g.val.val e = e := MulAction.mem_stabilizer_iff.mp g.property
  obtain ⟨a,c,hab⟩ := mem_span_pair.mp
    (show g.val.val f ∈ span k ({e,f} : Set V) by rw [hP]; trivial)
  have hp := (orthogonalIsometry g.val).polar_apply e f
  change QuadraticMap.polar Q (g.val.val e) (g.val.val f) = QuadraticMap.polar Q e f at hp
  rw [hg,hraw,← hab,QuadraticMap.polar_add_right,QuadraticMap.polar_smul_right,
    QuadraticMap.polar_smul_right,symmetry_polar_self,smul_zero,zero_add,hraw,
    smul_eq_mul,mul_one] at hp
  have hc : c = 1 := hp
  have hgf : g.val.val f = a • e + f := by simpa [hc] using hab.symm
  have hq := g.val.property f
  rw [hgf,QuadraticMap.map_add Q,Q.map_smul a e,he,QuadraticMap.polar_smul_left,hraw] at hq
  simp only [smul_eq_mul,mul_one] at hq
  have ha : a * (a + 1) = 0 := by linear_combination hq
  rcases mul_eq_zero.mp ha with ha | ha
  · left
    exact hext g.val 1 hg (by simpa [ha] using hgf)
  · right
    have ha1 : a = 1 := CharTwo.add_eq_zero.mp ha
    apply hext g.val s (hg.trans hse.symm)
    rw [hgf,ha1,one_smul,hsf,add_comm]

/-- Full-O vector stabilizer has exactly two elements, even
for infinite fields and without a split/nonsplit hypothesis. -/
theorem normOne_binary_stabilizer_card (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (hdim : finrank k V = 2)
    (e : V) (he : Q e = 1) :
    Nat.card (MulAction.stabilizer (orthogonalGroup Q) e) = 2 := by
  classical
  let s := quadraticSymmetry Q e (by rw [he]; exact one_ne_zero)
  obtain ⟨f,hef,hsf,hall⟩ := normOne_binary_stabilizer_dichotomy Q hB hdim e he
  have hse : s.val e = e := by
    simp only [s,quadraticSymmetry_apply,symmetry_polar_self,zero_div,zero_smul,add_zero]
  let t : MulAction.stabilizer (orthogonalGroup Q) e :=
    ⟨s,MulAction.mem_stabilizer_iff.mpr hse⟩
  have he0 : e ≠ 0 := by
    intro h
    have hq := he
    rw [h,Q.map_zero] at hq
    exact zero_ne_one hq
  have ht : t ≠ 1 := by
    intro h
    have hh := congrArg (fun g : MulAction.stabilizer (orthogonalGroup Q) e => g.val.val f) h
    change s.val f = f at hh
    rw [hsf] at hh
    exact he0 (add_left_cancel (by simpa using hh : f + e = f + 0))
  refine Nat.card_eq_two_iff.mpr ⟨1,t,Ne.symm ht,Set.eq_univ_of_forall ?_⟩
  intro g
  rcases hall g with h | h
  · have hg : g = 1 := Subtype.ext h
    simp [hg]
  · have hg : g = t := Subtype.ext h
    simp [hg]

end LocalDensityMass.Quadratic
namespace LocalDensityMass
variable {k V : Type u} [Field k] [Fintype k] [CharP k 2]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Full nonsplit binary O(Q) has order 2(q+1), including F2.
The norm-one vector, orbit and stabilizer are all supplied internally. -/
theorem nonsplit_binary_orthogonal_card (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (hdim : finrank k V = 2)
    (hns : ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    Nat.card (Quadratic.orthogonalGroup Q) = 2 * (Nat.card k + 1) := by
  obtain ⟨e,he,hcard⟩ := exists_nonsplit_binary_norm_stabilizer_recurrence Q hB hdim hns
  rw [hcard,Quadratic.normOne_binary_stabilizer_card Q hB hdim e he,Nat.mul_comm]

end LocalDensityMass
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same nonsplit binary residual full group has order 2(q+1),
with residual full-polar nondegeneracy derived internally. -/
theorem density_residualNonsplitBinary_card (i : ℕ)
    (hdim : L.residualDimension D i = 2)
    (hns : letI := L.residualModule D i
      ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    Nat.card (L.residualOrthogonalGroup D i) = 2 * (Nat.card κ + 1) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hp : Even (finrank κ (L.Residual D i)) := ⟨1,by change L.residualDimension D i = _; omega⟩
  have hk := Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
    (L.residual_quadratic_radical_eq_bot D i) hp
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB := hr.nondegenerate_iff_separatingLeft.mpr
    (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  exact nonsplit_binary_orthogonal_card (L.residualQuadratic D i) hB hdim hns

end LocalDensityMass.BasedLattice
