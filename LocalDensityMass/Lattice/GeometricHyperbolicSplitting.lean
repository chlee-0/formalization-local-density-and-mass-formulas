import LocalDensityMass.Foundations.OrthogonalGroups.EvenOrthogonalNormalFixedSpace
import LocalDensityMass.Geometry.Residual.SymplecticGeneration

/-! Hyperbolic planes for regular geometric characteristic-two forms.
The quadratic form, both coordinate directions and the entire polar
complement are retained. This is a split-form construction step, not yet the
existence of a regular point in the residual identity group. -/
noncomputable section
open Module Submodule Polynomial
namespace LocalDensityMass.Quadratic
universe u
variable {K V : Type u} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V)

/-- A nonzero isotropic vector, constructed from a root of the
quadratic polynomial on a polar pair. No split basis is supplied. -/
theorem exists_nonzero_isotropic [IsAlgClosed K] (hN : Q.polarBilin.Nondegenerate)
    (x : V) (hx : x ≠ 0) : ∃ e : V, e ≠ 0 ∧ Q e = 0 := by
  by_cases hqx : Q x = 0
  · exact ⟨x,hx,hqx⟩
  obtain ⟨w,hw⟩ : ∃ w, QuadraticMap.polar Q x w ≠ 0 := by
    by_contra h; push_neg at h; exact hx (hN.1 x h)
  let p : K[X] := C (Q x) * X^2 + C (QuadraticMap.polar Q w x) * X + C (Q w)
  have hcoeff : p.coeff 2 = Q x := by simp [p]
  have hdeg : p.degree ≠ 0 := by
    intro hd
    have hc : p.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [hd]; decide)
    exact hqx (hcoeff.symm.trans hc)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hdeg
  have hroot : Q x * t^2 + QuadraticMap.polar Q w x * t + Q w = 0 := by
    simpa [p,Polynomial.IsRoot] using ht
  refine ⟨w+t•x,?_,?_⟩
  · intro he
    have hp := congrArg (Q.polarBilin x) he
    have hxx := polar_isAlt Q x
    have hp' : Q.polarBilin x w + t • Q.polarBilin x x = 0 := by
      simpa only [map_add,map_smul,map_zero] using hp
    rw [hxx,smul_zero,add_zero] at hp'
    exact hw hp'
  · rw [QuadraticMap.map_add Q,Q.map_smul,QuadraticMap.polar_smul_right]
    simp only [smul_eq_mul]
    linear_combination hroot

/-- Both isotropic directions and the normalized pairing are constructed in
THE same vector space, over any algebraically closed characteristic-two field. -/
theorem exists_hyperbolic_pair [IsAlgClosed K] (hN : Q.polarBilin.Nondegenerate)
    (x : V) (hx : x ≠ 0) :
    ∃ e f : V, Q e = 0 ∧ Q f = 0 ∧ QuadraticMap.polar Q e f = 1 := by
  obtain ⟨e,he,hqe⟩ := exists_nonzero_isotropic Q hN x hx
  obtain ⟨w,hw⟩ : ∃ w, QuadraticMap.polar Q e w ≠ 0 := by
    by_contra h; push_neg at h; exact he (hN.1 e h)
  let z := (QuadraticMap.polar Q e w)⁻¹ • w
  have hez : QuadraticMap.polar Q e z = 1 := by
    simp [z,QuadraticMap.polar_smul_right,smul_eq_mul,inv_mul_cancel₀ hw]
  generalize hz : z = z' at hez ⊢
  refine ⟨e,z'-(Q z')•e,hqe,?_,?_⟩
  · rw [sub_eq_add_neg,QuadraticMap.map_add Q,Q.map_neg,Q.map_smul,hqe,
      smul_zero,add_zero,QuadraticMap.polar_neg_right,QuadraticMap.polar_smul_right,
      QuadraticMap.polar_comm Q z' e,hez,smul_eq_mul,mul_one,add_neg_cancel]
  · rw [sub_eq_add_neg,QuadraticMap.polar_add_right,QuadraticMap.polar_neg_right,
      QuadraticMap.polar_smul_right,symmetry_polar_self,smul_zero,neg_zero,add_zero,hez]

omit [CharP K 2] in
/-- The entire two-coordinate quadratic formula, not merely basis values. -/
theorem hyperbolic_pair_quadratic (e f : V) (he : Q e = 0) (hf : Q f = 0)
    (hef : QuadraticMap.polar Q e f = 1) (a b : K) :
    Q (a•e+b•f) = a*b := by
  rw [QuadraticMap.map_add Q,Q.map_smul,Q.map_smul,he,hf,smul_zero,smul_zero,
    zero_add,zero_add,QuadraticMap.polar_smul_left,QuadraticMap.polar_smul_right,hef]
  simp [smul_eq_mul]

/-- The true polar complement is nondegenerate and has strictly smaller rank.
The zero-dimensional case is deliberately left to the separate empty split. -/
theorem hyperbolic_pair_complement [FiniteDimensional K V]
    (hN : Q.polarBilin.Nondegenerate) (e f : V)
    (hef : QuadraticMap.polar Q e f = 1) :
    let P := span K ({e,f} : Set V)
    IsCompl P (LinearMap.BilinForm.orthogonal Q.polarBilin P) ∧
      (LinearMap.BilinForm.restrict Q.polarBilin (LinearMap.BilinForm.orthogonal Q.polarBilin P)).Nondegenerate ∧
      finrank K (LinearMap.BilinForm.orthogonal Q.polarBilin P) < finrank K V :=
  symplecticPair_complement Q.polarBilin (polar_isAlt Q) hN e f hef

/-- Every vector has hyperbolic and complementary coordinates,
with its entire quadratic value equal to the hyperbolic product plus the
restricted quadratic value. -/
theorem hyperbolic_pair_coordinates [FiniteDimensional K V]
    (hN : Q.polarBilin.Nondegenerate) (e f : V)
    (he : Q e = 0) (hf : Q f = 0) (hef : QuadraticMap.polar Q e f = 1)
    (x : V) :
    let P := span K ({e,f} : Set V)
    ∃ (a b : K) (c : LinearMap.BilinForm.orthogonal Q.polarBilin P),
      x = a•e+b•f+(c:V) ∧ Q x = a*b+Q (c:V) := by
  let P := span K ({e,f} : Set V)
  let C := LinearMap.BilinForm.orthogonal Q.polarBilin P
  have hPC := (hyperbolic_pair_complement Q hN e f hef).1
  obtain ⟨⟨p,c⟩,rfl⟩ := (P.prodEquivOfIsCompl C hPC).surjective x
  obtain ⟨a,b,hp⟩ := mem_span_pair.mp p.property
  refine ⟨a,b,c,?_,?_⟩
  · change (p:V)+(c:V) = _
    rw [hp]
  · change Q ((p:V)+(c:V)) = _
    have hpol : QuadraticMap.polar Q (p:V) (c:V) = 0 := c.property p p.property
    rw [QuadraticMap.map_add Q,hpol,add_zero,← hp,
      hyperbolic_pair_quadratic Q e f he hf hef]

/-- A hyperbolic direction with an arbitrary nonzero coefficient gives an
symmetry, whose two actions are computed in the carrier. -/
theorem hyperbolic_pair_symmetry (e f : V) (he : Q e = 0) (hf : Q f = 0)
    (hef : QuadraticMap.polar Q e f = 1) (t : K) (ht : t ≠ 0) :
    let hq : Q (e+t•f) ≠ 0 := by
      have h := hyperbolic_pair_quadratic Q e f he hf hef 1 t
      have hq : Q (e+t•f) = t := by simpa only [one_smul,one_mul] using h
      exact hq.symm ▸ ht
    (quadraticSymmetry Q (e+t•f) hq).val e = t•f ∧
      (quadraticSymmetry Q (e+t•f) hq).val f = t⁻¹•e := by
  have hq : Q (e+t•f) = t := by
    simpa only [one_smul,one_mul] using hyperbolic_pair_quadratic Q e f he hf hef 1 t
  have hfe : QuadraticMap.polar Q f e = 1 := (QuadraticMap.polar_comm Q f e).trans hef
  have htwo : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  constructor
  · rw [quadraticSymmetry_apply,hq,QuadraticMap.polar_add_right,
      symmetry_polar_self,QuadraticMap.polar_smul_right,hef,smul_eq_mul,mul_one,
      zero_add,div_self ht,one_smul]
    have hee : e+e = 0 := by rw [← two_smul K e,htwo,zero_smul]
    simp only [← add_assoc,hee,zero_add]
  · rw [quadraticSymmetry_apply,hq,QuadraticMap.polar_add_right,hfe,
      QuadraticMap.polar_smul_right,symmetry_polar_self,smul_zero,add_zero,
      one_div,smul_add,smul_smul,inv_mul_cancel₀ ht,one_smul]
    have hff : f+f = 0 := by rw [← two_smul K f,htwo,zero_smul]
    simp only [add_left_comm f,hff,add_zero]

/-- A reciprocal diagonal action is a product of two quadratic symmetries. It fixes the entire common polar perpendicular. -/
theorem exists_hyperbolic_diagonal (e f : V) (he : Q e = 0) (hf : Q f = 0)
    (hef : QuadraticMap.polar Q e f = 1) (t : K) (ht : t ≠ 0) :
    ∃ g : orthogonalGroup Q, g ∈ quadraticEvenSymmetrySubgroup Q ∧
      g.val e = t•e ∧ g.val f = t⁻¹•f ∧
      ∀ c : V, QuadraticMap.polar Q c e = 0 → QuadraticMap.polar Q c f = 0 → g.val c = c := by
  have hq (s : K) : Q (e+s•f) = s := by
    simpa only [one_smul,one_mul] using hyperbolic_pair_quadratic Q e f he hf hef 1 s
  let a := quadraticSymmetry Q (e+(1:K)•f) ((hq 1).symm ▸ one_ne_zero)
  let b := quadraticSymmetry Q (e+t•f) ((hq t).symm ▸ ht)
  have ha := hyperbolic_pair_symmetry Q e f he hf hef 1 one_ne_zero
  have hae : a.val e = f := ha.1.trans (one_smul K f)
  have haf : a.val f = e := ha.2.trans (by rw [inv_one,one_smul])
  have hb := hyperbolic_pair_symmetry Q e f he hf hef t ht
  refine ⟨a*b,quadraticSymmetry_pair_mem Q _ _ _ _,?_,?_,?_⟩
  · change a.val (b.val e) = _
    rw [hb.1,map_smul,haf]
  · change a.val (b.val f) = _
    rw [hb.2,map_smul,hae]
  · intro c hce hcf
    have hfix (s : K) (hs : Q (e+s•f) ≠ 0) :
        (quadraticSymmetry Q (e+s•f) hs).val c = c := by
      rw [quadraticSymmetry_apply,QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_right,hce,hcf,smul_zero,add_zero,zero_div,zero_smul,add_zero]
    change a.val (b.val c) = c
    rw [hfix t _,hfix 1 _]

end LocalDensityMass.Quadratic
