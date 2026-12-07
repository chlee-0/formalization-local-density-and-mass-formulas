import LocalDensityMass.Geometry.Residual.ResidualIsotropy
import LocalDensityMass.Foundations.LocalFields.AdicRealization
import LocalDensityMass.Foundations.LatticeTheory.NormGeneratorPlane
import LocalDensityMass.Lattice.HyperbolicRemoval

/-! Hyperbolic vectors constructed from nonradical residual isotropy and a
Henselian integer ring. The finite-extension realization derives Henselianity.
-/
noncomputable section
namespace LocalDensityMass
open Polynomial

/-- A quadratic with unit linear coefficient and deeper constant has a deeper
root over a Henselian local ring, without requiring its leading coefficient to
be a unit. A monic auxiliary polynomial avoids division by that coefficient. -/
theorem henselian_quadratic_root {A : Type*} [CommRing A] [IsDomain A]
    [HenselianLocalRing A] (a b c : A) (hb : IsUnit b)
    (hc : c ∈ IsLocalRing.maximalIdeal A) :
    ∃ t : A, t ∈ IsLocalRing.maximalIdeal A ∧ c+b*t+a*t^2=0 := by
  let p : A[X] := X^2+(C b*X+C (a*c))
  have hm : p.Monic := by
    apply monic_X_pow_add
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt (degree_C_mul_X_le b) (by norm_num)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  have hc0 : p.eval 0 ∈ IsLocalRing.maximalIdeal A := by
    simpa [p] using (IsLocalRing.maximalIdeal A).mul_mem_left a hc
  have hd : IsUnit (p.derivative.eval 0) := by
    simpa [p,derivative_add,derivative_mul,derivative_pow] using hb
  obtain ⟨z,hz,hzm⟩ := HenselianLocalRing.is_henselian p hm 0 hc0 hd
  have hz0 : z^2+b*z+a*c=0 := by simpa [p,Polynomial.IsRoot,add_assoc] using hz
  have hzmem : z ∈ IsLocalRing.maximalIdeal A := by simpa using hzm
  have hbu : IsUnit (b+z) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro h
    apply IsLocalRing.notMem_maximalIdeal.mpr hb
    simpa using (IsLocalRing.maximalIdeal A).sub_mem h hzmem
  obtain ⟨u,hu⟩ := hbu
  let t : A := -c*(↑u⁻¹ : A)
  have ht : (b+z)*t = -c := by
    rw [← hu]
    dsimp [t]
    calc (u : A)*(-c*(↑u⁻¹ : A)) = -c*((u : A)*(↑u⁻¹ : A)) := by ring
         _ = -c := by rw [Units.mul_inv,mul_one]
  have hzt : a*t=z := by
    apply mul_right_cancel₀ (show b+z ≠ 0 by rw [← hu]; exact u.ne_zero)
    calc
      a*t*(b+z) = a*((b+z)*t) := by ring
      _ = -a*c := by rw [ht]; ring
      _ = z*(b+z) := by linear_combination -hz0
  refine ⟨t,(IsLocalRing.maximalIdeal A).mul_mem_right _ ((IsLocalRing.maximalIdeal A).neg_mem hc),?_⟩
  calc
    c+b*t+a*t^2 = c+(b+a*t)*t := by ring
    _ = c+(b+z)*t := by rw [hzt]
    _ = 0 := by rw [ht]; ring

namespace BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- H integral hyperbolic vectors, without a coordinate or inverse certificate. -/
structure HyperbolicPair where
  first : Fin n → A
  second : Fin n → A
  first_norm : L.Q first = 0
  second_norm : L.Q second = 0
  pairing_one : L.h first second = 1

/-- Hensel applied to Q/2 on B_0 constructs an integral hyperbolic pair. -/
private theorem hyperbolicPair_of_residualIsotropicPair [HenselianLocalRing A]
    (h : ∃ v w : L.normLattice D.uniformizer 0,
      D.uniformizer ∣ L.integralQValue D.uniformizer 0 v ∧ IsUnit (L.h v w)) :
    Nonempty L.HyperbolicPair := by
  obtain ⟨v,w,hv,hw⟩ := h
  let q := L.integralQuadratic D.uniformizer 0 D.uniformizer_irreducible.ne_zero
  have hp : ∀ x y : L.normLattice D.uniformizer 0,
      QuadraticMap.polar q x y = L.h x y := by
    intro x y
    simpa [q] using L.integralQuadratic_polar_spec D.uniformizer 0 D.uniformizer_irreducible.ne_zero x y
  have hc : q v ∈ IsLocalRing.maximalIdeal A := by
    rw [D.uniformizer_irreducible.maximalIdeal_eq,Ideal.mem_span_singleton]
    exact hv
  obtain ⟨t,ht,hroot⟩ := henselian_quadratic_root (q w) (L.h v w) (q v) hw hc
  let x : L.normLattice D.uniformizer 0 := v+t • w
  have hqx : q x = 0 := by
    dsimp [x]
    rw [QuadraticMap.map_add q,q.map_smul,q.polar_smul_right,hp]
    change q v+(t*t)*q w+t*L.h v w=0
    linear_combination hroot
  have hcross : IsUnit (L.h x w) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    have hm : t*L.h w w ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.maximalIdeal A).mul_mem_right _ ht
    intro h
    apply IsLocalRing.notMem_maximalIdeal.mpr hw
    have he : L.h x w = L.h v w+t*L.h w w := by simp [x]
    rw [he] at h
    simpa using (IsLocalRing.maximalIdeal A).sub_mem h hm
  obtain ⟨u,hu⟩ := hcross
  let y : L.normLattice D.uniformizer 0 := (↑u⁻¹ : A) • w
  have hxy : L.h x y=1 := by
    simp only [y,Submodule.coe_smul,map_smul,smul_eq_mul,← hu]
    exact Units.inv_mul u
  let z : L.normLattice D.uniformizer 0 := y-(q y) • x
  have hqz : q z=0 := by
    dsimp [z]
    rw [sub_eq_add_neg,QuadraticMap.map_add q,q.map_neg,q.map_smul (q y) x,
      q.polar_neg_right,q.polar_smul_right,hp,L.h_symmetric.eq y x,hxy,hqx]
    simp
  have hxz : L.h x z=1 := by
    simp only [z,Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul,smul_eq_mul]
    have hxx : L.h x x=0 := by
      change L.Q x=0
      rw [← L.integralQValue_spec D.uniformizer 0 x]
      change (2*D.uniformizer^0)*q x=0
      rw [hqx,mul_zero]
    rw [hxy,hxx,mul_zero,sub_zero]
  refine ⟨⟨x,z,?_,?_,hxz⟩⟩
  · rw [← L.integralQValue_spec D.uniformizer 0 x]
    change (2*D.uniformizer^0)*q x=0
    rw [hqx,mul_zero]
  · rw [← L.integralQValue_spec D.uniformizer 0 z]
    change (2*D.uniformizer^0)*q z=0
    rw [hqz,mul_zero]

/-- A three-dimensional residual space suffices for the same Hensel lift. -/
theorem exists_hyperbolicPair_of_residualDimension_ge_three [HenselianLocalRing A]
    (hd : 3 ≤ L.residualDimension D 0) : Nonempty L.HyperbolicPair :=
  L.hyperbolicPair_of_residualIsotropicPair D
    (L.exists_residualIsotropicPair_of_residualDimension_ge_three D hd)

/-- The established four-dimensional specialization. -/
theorem exists_hyperbolicPair_of_residualDimension [HenselianLocalRing A]
    (hd : 4 ≤ L.residualDimension D 0) : Nonempty L.HyperbolicPair :=
  L.hyperbolicPair_of_residualIsotropicPair D (L.exists_residualIsotropicPair D hd)

/-- The rank-at-least-six hypotheses need only the independently derived
Henselian ring input, not a summand, isotropic vector or normal form. -/
theorem exists_hyperbolicPair [HenselianLocalRing A]
    (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1)
    (hn : 6 ≤ n) : Nonempty L.HyperbolicPair := by
  have hi := L.unimodular_noVertex D hM hω ho
  have hr := hM.jordanRank L D
  have hocc : 0 ∈ L.jordanScales D := (L.mem_jordanScales D 0).mpr (by rw [hr]; omega)
  have hs : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 <
      L.radicalNormExponent D.uniformizer D.uniformizer_irreducible 0 := by
    rw [L.unimodular_radicalNormExponent D hM]; omega
  have hd := L.strictNormImage_residualDimension_alternatives D 0 hi hocc (by simpa using hν) hs
  rw [hr] at hd
  exact L.exists_hyperbolicPair_of_residualDimension D (by omega)

namespace HyperbolicPair
open scoped Matrix
variable {L} (S : L.HyperbolicPair)

/-- The h restriction to the constructed two vectors is the hyperbolic Gram. -/
theorem restriction (x y : Fin 2 → A) :
    L.h (binaryEmbedding S.first S.second x) (binaryEmbedding S.first S.second y) =
      (binaryNormalLattice (F := F) D 0 0).h x y := by
  change L.h (x 0 • S.first+x 1 • S.second) (y 0 • S.first+y 1 • S.second) = _
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [L.h_symmetric.eq S.second S.first,S.pairing_one]
  have h1 : L.h S.first S.first=0 := S.first_norm
  have h2 : L.h S.second S.second=0 := S.second_norm
  rw [h1,h2]
  change _ = (Matrix.toBilin' !![0,1;1,2*0]) x y
  simp [Matrix.toBilin'_apply,Fin.sum_univ_two]
  ring

include D S in
/-- Integral elimination constructs a positive remaining lattice and h coordinates. No complement, projection or splitting is supplied. -/
theorem exists_coordinates (hn : 2<n) :
    ∃ r : ℕ, ∃ C : BasedLattice A F r,
      ∃ e : ((Fin r → A) × (Fin 2 → A)) ≃ₗ[A] (Fin n → A),
        r+2=n ∧ ∀ x y, L.h (e x) (e y)=C.h x.1 y.1+x.2 0*y.2 1+x.2 1*y.2 0 := by
  let H := binaryNormalLattice (F := F) D 0 0
  let emb := binaryEmbedding S.first S.second
  have hm : H.IsModular D.uniformizer 0 := H.binary_unimodular D 0 0 rfl
  let P := hm.presentation D.uniformizer_irreducible.ne_zero
  have hscale : L.BlockScaleDivides emb D.uniformizer 0 := by intro x j; simp
  have hrest : ∀ x y, L.h (emb x) (emb y)=H.h x y := S.restriction D
  let K := P.blockComplement emb D.uniformizer_irreducible.ne_zero hscale
  have hr : 2+Module.finrank A K=n :=
    P.blockComplement_rank emb D.uniformizer_irreducible.ne_zero hscale hrest
  have hpos : 0<Module.finrank A K := by omega
  let C := P.complementLattice emb D.uniformizer_irreducible.ne_zero hscale hrest hpos
  let e := (LinearEquiv.prodComm A (Fin (Module.finrank A K) → A) (Fin 2 → A)).trans
    (((LinearEquiv.refl A (Fin 2 → A)).prodCongr
      (P.blockComplementBasis emb D.uniformizer_irreducible.ne_zero hscale).equivFun.symm).trans
      (P.blockSplitting emb D.uniformizer_irreducible.ne_zero hscale hrest))
  refine ⟨Module.finrank A K,C,e,by omega,?_⟩
  intro x y
  change L.h (P.blockSplitting emb D.uniformizer_irreducible.ne_zero hscale hrest _)
    (P.blockSplitting emb D.uniformizer_irreducible.ne_zero hscale hrest _) = _
  rw [P.blockSplitting_pairing emb D.uniformizer_irreducible.ne_zero hscale hrest]
  rw [P.complementLattice_pairing emb D.uniformizer_irreducible.ne_zero hscale hrest hpos]
  change H.h x.2 y.2+
    L.h ((P.blockComplementBasis emb D.uniformizer_irreducible.ne_zero hscale).equivFun.symm x.1)
      ((P.blockComplementBasis emb D.uniformizer_irreducible.ne_zero hscale).equivFun.symm y.1) =
    L.h ((P.blockComplementBasis emb D.uniformizer_irreducible.ne_zero hscale).equivFun.symm x.1)
      ((P.blockComplementBasis emb D.uniformizer_irreducible.ne_zero hscale).equivFun.symm y.1)+
      x.2 0*y.2 1+x.2 1*y.2 0
  simp [H,binaryNormalLattice,h,Matrix.toBilin'_apply,Fin.sum_univ_two]
  ring

end HyperbolicPair

/-- Source higher rank yields h hyperbolic-summand coordinates
under a Henselian ring. The finite-extension theorem below constructs that input. -/
theorem exists_hyperbolicCoordinates [HenselianLocalRing A]
    (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1)
    (hn : 6 ≤ n) :
    ∃ r : ℕ, ∃ C : BasedLattice A F r,
      ∃ e : ((Fin r → A) × (Fin 2 → A)) ≃ₗ[A] (Fin n → A),
        r+2=n ∧ ∀ x y, L.h (e x) (e y)=C.h x.1 y.1+x.2 0*y.2 1+x.2 1*y.2 0 := by
  obtain ⟨S⟩ := L.exists_hyperbolicPair D hM hν hω ho hn
  exact S.exists_coordinates D (by omega)

/-- The constructed coordinates inhabit the existing hyperbolic-removal
formulation exactly, with the ambient rank and pairing. -/
theorem exists_hyperbolicSplitting {m : ℕ} (M : BasedLattice A F (m+2))
    (D : DyadicBase A κ) [HenselianLocalRing A]
    (hM : M.IsModular D.uniformizer 0)
    (hν : M.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 < D.ramificationIndex)
    (hω : M.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 = D.ramificationIndex)
    (ho : (D.ramificationIndex-M.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1)
    (hn : 6 ≤ m+2) :
    ∃ C : BasedLattice A F m, Nonempty (C.HyperbolicSplitting M) := by
  obtain ⟨r,C,e,hr,hpair⟩ := M.exists_hyperbolicCoordinates D hM hν hω ho hn
  have he : r=m := by omega
  subst r
  exact ⟨C,⟨⟨e,hpair⟩⟩⟩

/-- Integral hyperbolic removal also applies to the rank-six low-weight case
with a three-dimensional residual space. -/
theorem exists_hyperbolicSplitting_of_residualDimension_ge_three {m : ℕ}
    (M : BasedLattice A F (m+2)) (D : DyadicBase A κ) [HenselianLocalRing A]
    (hm : 0 < m) (hr : 3 ≤ M.residualDimension D 0) :
    ∃ C : BasedLattice A F m, Nonempty (C.HyperbolicSplitting M) := by
  obtain ⟨S⟩ := M.exists_hyperbolicPair_of_residualDimension_ge_three D hr
  obtain ⟨r,C,e,hrank,hpair⟩ := S.exists_coordinates D (by omega)
  have he : r=m := by omega
  subst r
  exact ⟨C,⟨⟨e,hpair⟩⟩⟩

end BasedLattice

namespace FiniteExtension
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance : NontriviallyNormedField F := normedFieldStructure F
local instance : IsUltrametricDist F := ultrametric F
local instance : ProperSpace F := proper F
local instance : CharZero F := charZero F
local instance : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance : Fintype (Residue F) := residueFintype F
local instance : CharP (Residue F) 2 := residue_charTwo F
variable {n : ℕ} (L : BasedLattice (Integers F) F n)

/-- Hyperbolic-summand existence for arbitrary finite extensions of Q_2,
with Henselianity, residue isotropy and integral elimination derived internally. -/
theorem exists_hyperbolicCoordinates
    (hM : L.IsModular (base F).uniformizer 0)
    (hν : L.canonicalNormExponent (base F).uniformizer (base F).uniformizer_irreducible 0 <
      (base F).ramificationIndex)
    (hω : L.canonicalWeightExponent (base F).uniformizer (base F).uniformizer_irreducible 0 =
      (base F).ramificationIndex)
    (ho : ((base F).ramificationIndex-
      L.canonicalNormExponent (base F).uniformizer (base F).uniformizer_irreducible 0)%2=1)
    (hn : 6 ≤ n) :
    ∃ r : ℕ, ∃ C : BasedLattice (Integers F) F r,
      ∃ e : ((Fin r → Integers F) × (Fin 2 → Integers F)) ≃ₗ[Integers F] (Fin n → Integers F),
        r+2=n ∧ ∀ x y, L.h (e x) (e y)=C.h x.1 y.1+x.2 0*y.2 1+x.2 1*y.2 0 := by
  letI := integer_henselian F
  exact L.exists_hyperbolicCoordinates (base F) hM hν hω ho hn

/-- The finite-extension summand is supplied in the removal
formulation, with no Henselianity or splitting input from the caller. -/
theorem exists_hyperbolicSplitting {m : ℕ} (M : BasedLattice (Integers F) F (m+2))
    (hM : M.IsModular (base F).uniformizer 0)
    (hν : M.canonicalNormExponent (base F).uniformizer (base F).uniformizer_irreducible 0 <
      (base F).ramificationIndex)
    (hω : M.canonicalWeightExponent (base F).uniformizer (base F).uniformizer_irreducible 0 =
      (base F).ramificationIndex)
    (ho : ((base F).ramificationIndex-
      M.canonicalNormExponent (base F).uniformizer (base F).uniformizer_irreducible 0)%2=1)
    (hn : 6 ≤ m+2) :
    ∃ C : BasedLattice (Integers F) F m, Nonempty (C.HyperbolicSplitting M) := by
  letI := integer_henselian F
  exact BasedLattice.exists_hyperbolicSplitting M (base F) hM hν hω ho hn

end FiniteExtension
end LocalDensityMass
