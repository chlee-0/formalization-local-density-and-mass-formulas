import LocalDensityMass.Invariants.FiniteGaussSum
import LocalDensityMass.Lattice.LatticeIdeals
import LocalDensityMass.Invariants.CanonicalInvariants
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index

/-! The finite Fourier identity, including the nontrivial radical-character case,
and the socle-primitive nonvanishing criterion. -/
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace LocalDensityMass.BasedLattice

private def quadraticRadical {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (Q : QuadraticForm B M) (χ : AddChar B ℂ) : AddSubgroup M where
  carrier := {z | ∀ y, χ (QuadraticMap.polar Q y z) = 1}
  zero_mem' := by intro y; rw [QuadraticMap.polar_zero_right, χ.map_zero_eq_one]
  add_mem' := by
    intro x z hx hz y
    rw [QuadraticMap.polar_add_right, χ.map_add_eq_mul, hx, hz, one_mul]
  neg_mem' := by
    intro z hz y
    rw [QuadraticMap.polar_neg_right, χ.map_neg_eq_inv, hz, inv_one]

private def polarCharacter {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (Q : QuadraticForm B M) (χ : AddChar B ℂ) (z : M) : AddChar M ℂ where
  toFun y := χ (QuadraticMap.polar Q y z)
  map_zero_eq_one' := by rw [QuadraticMap.polar_zero_left, χ.map_zero_eq_one]
  map_add_eq_mul' x y := by rw [QuadraticMap.polar_add_left, χ.map_add_eq_mul]

private def radicalCharacter {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (Q : QuadraticForm B M) (χ : AddChar B ℂ) :
    AddChar (quadraticRadical Q χ) ℂ where
  toFun z := χ (Q z)
  map_zero_eq_one' := by change χ (Q 0) = 1; rw [Q.map_zero, χ.map_zero_eq_one]
  map_add_eq_mul' x z := by
    change χ (Q ((x : M) + z)) = _
    rw [QuadraticMap.map_add Q, χ.map_add_eq_mul, χ.map_add_eq_mul,
      z.property x, mul_one]

private theorem finite_fourier {B M : Type*} [CommRing B] [AddCommGroup M]
    [Module B M] [Fintype B] [Fintype M] (Q : QuadraticForm B M) (χ : AddChar B ℂ) :
    ((Nat.card M : ℂ)⁻¹ * ∑ x : M, χ (Q x)) *
      (starRingEnd ℂ) ((Nat.card M : ℂ)⁻¹ * ∑ x : M, χ (Q x)) =
      (Nat.card M : ℂ)⁻¹ * (if ∀ z ∈ quadraticRadical Q χ, χ (Q z) = 1
        then (Nat.card (quadraticRadical Q χ) : ℂ) else 0) := by
  classical
  let H := quadraticRadical Q χ
  letI : Fintype H := Fintype.ofFinite H
  let S : ℂ := ∑ x : M, χ (Q x)
  have hterm (y z : M) : χ (Q (y + z)) * (starRingEnd ℂ) (χ (Q y)) =
      χ (Q z) * χ (QuadraticMap.polar Q y z) := by
    have hc (a : B) : (starRingEnd ℂ) (χ a) = χ (-a) := by
      simpa using (χ.map_neg_eq_conj a).symm
    calc
      _ = χ (Q (y + z) + -Q y) := by rw [χ.map_add_eq_mul, hc]
      _ = χ (Q z + QuadraticMap.polar Q y z) := by
        congr 1
        rw [QuadraticMap.map_add Q]
        abel
      _ = _ := χ.map_add_eq_mul _ _
  have hinner (z : M) : ∑ y : M, χ (QuadraticMap.polar Q y z) =
      if z ∈ H then (Nat.card M : ℂ) else 0 := by
    by_cases hz : z ∈ H
    · simp only [hz, if_true]
      simp only [show ∀ y, χ (QuadraticMap.polar Q y z) = 1 from hz,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card]
    · have hn : polarCharacter Q χ z ≠ 1 := by
        intro he
        apply hz
        intro y
        exact congrArg (fun f : AddChar M ℂ => f y) he
      have hh := AddChar.sum_eq_zero_of_ne_one hn
      change (∑ y : M, χ (QuadraticMap.polar Q y z)) = 0 at hh
      simpa only [hz, if_false] using hh
  have hsub : ∑ z : M, (if z ∈ H then χ (Q z) else 0) = ∑ z : H, χ (Q z) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  have hraw : S * (starRingEnd ℂ) S = (Nat.card M : ℂ) * ∑ z : H, χ (Q z) := by
    calc
      _ = ∑ y : M, ∑ x : M, χ (Q x) * (starRingEnd ℂ) (χ (Q y)) := by
        change (∑ x : M, χ (Q x)) * (starRingEnd ℂ) (∑ y : M, χ (Q y)) = _
        rw [map_sum, Finset.mul_sum]
        simp only [Finset.sum_mul]
      _ = ∑ y : M, ∑ z : M, χ (Q (y + z)) * (starRingEnd ℂ) (χ (Q y)) := by
        apply Finset.sum_congr rfl
        intro y _
        exact (Fintype.sum_bijective (fun z : M => y + z)
          (AddGroup.addLeft_bijective y) _ _ (fun _ => rfl)).symm
      _ = ∑ z : M, χ (Q z) * ∑ y : M, χ (QuadraticMap.polar Q y z) := by
        simp_rw [hterm]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = (Nat.card M : ℂ) * ∑ z : M, (if z ∈ H then χ (Q z) else 0) := by
        simp only [hinner, mul_ite, mul_zero, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        split_ifs <;> ring
      _ = _ := by rw [hsub]
  have hrad : ∑ z : H, χ (Q z) =
      if ∀ z ∈ quadraticRadical Q χ, χ (Q z) = 1 then (Nat.card H : ℂ) else 0 := by
    split_ifs with h
    · simp only [show ∀ z : H, χ (Q z) = 1 from fun z => h z z.property,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card]
    · have hn : radicalCharacter Q χ ≠ 1 := by
        intro he
        apply h
        intro z hz
        exact congrArg (fun f : AddChar H ℂ => f ⟨z,hz⟩) he
      exact AddChar.sum_eq_zero_of_ne_one hn
  have hc : (Nat.card M : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := M)).ne'
  change ((Nat.card M : ℂ)⁻¹ * S) * (starRingEnd ℂ) ((Nat.card M : ℂ)⁻¹ * S) = _
  rw [map_mul, map_inv₀]
  simp only [map_natCast]
  rw [show ((Nat.card M : ℂ)⁻¹ * S) * ((Nat.card M : ℂ)⁻¹ * (starRingEnd ℂ) S) =
    (Nat.card M : ℂ)⁻¹ ^ 2 * (S * (starRingEnd ℂ) S) by ring, hraw, hrad]
  field_simp [hc] <;> ring

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex
local notation:max "R" m:arg => CongruenceRing π m
local notation:max "G" m:arg => Fin n → R m
local notation "V" => Fin n → A
local notation:max "mk" m:arg => Ideal.Quotient.mk (Ideal.span {π ^ m})

/-- The character radical of the polar of the reduced Gram quadratic. -/
def levelRadical (m : ℕ) (χ : AddChar (R m) ℂ) : AddSubgroup (G m) :=
  quadraticRadical (L.levelQuadratic D m) χ

/-- Finite Fourier identity with both possible radical-character branches. -/
theorem gaussSum_mul_conj (m : ℕ) (χ : AddChar (R m) ℂ) :
    L.gaussSum D m χ * (starRingEnd ℂ) (L.gaussSum D m χ) =
      (Nat.card (G m) : ℂ)⁻¹ *
        (if ∀ z ∈ L.levelRadical D m χ, χ (L.levelQuadratic D m z) = 1
          then (Nat.card (L.levelRadical D m χ) : ℂ) else 0) := by
  classical
  letI : Finite (R m) := D.quotient_finite m
  letI : Fintype (R m) := Fintype.ofFinite (R m)
  have hf := finite_fourier (L.levelQuadratic D m) χ
  by_cases hrad : ∀ z ∈ quadraticRadical (L.levelQuadratic D m) χ,
      χ (L.levelQuadratic D m z) = 1
  · simpa [gaussSum, levelRadical, hrad] using hf
  · simpa [gaussSum, levelRadical, hrad] using hf

/-- Image of the additive norm group, in the level quotient. -/
def normImageSubgroup (r : ℕ) : AddSubgroup (R (e + r)) :=
  (L.normGroup (L.pairingLattice π r)).map (mk (e + r)).toAddMonoidHom

private theorem valuation_of_congruent_socle (m : ℕ) (hm : 0 < m) (g c : A)
    (hcong : mk m g = mk m (π ^ (m - 1) * c))
    (hne : mk m (π ^ (m - 1) * c) ≠ 0) :
    IsDiscreteValuationRing.addVal A g = ((m - 1 : ℕ) : ℕ∞) := by
  have hd : π ^ m ∣ g - π ^ (m - 1) * c :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hcong)
  have hg : ¬ π ^ m ∣ g := by
    intro hg
    apply hne
    rw [← hcong]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hg)
  have hlow : π ^ (m - 1) ∣ g := by
    have hdiff := dvd_trans (pow_dvd_pow π (by omega : m - 1 ≤ m)) hd
    have he : g = (g - π ^ (m - 1) * c) + π ^ (m - 1) * c := by ring
    rw [he]
    exact dvd_add hdiff (dvd_mul_right _ _)
  have hg0 : g ≠ 0 := fun hz => hg (hz ▸ dvd_zero _)
  obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hg0
    D.uniformizer_irreducible
  have hlo : m - 1 ≤ k := by
    rw [hu, u.isUnit.dvd_mul_left] at hlow
    exact (pow_dvd_pow_iff D.uniformizer_irreducible.ne_zero
      D.uniformizer_irreducible.not_isUnit).mp hlow
  have hhi : k < m := by
    by_contra hn
    apply hg
    rw [hu, u.isUnit.dvd_mul_left]
    exact pow_dvd_pow π (by omega)
  have hk : k = m - 1 := by omega
  rw [IsDiscreteValuationRing.addVal_def g u D.uniformizer_irreducible k hu, hk]

/-- The valuation exclusion is exactly the norm-image/socle disjointness. -/
theorem normImage_socle_trivial (r : ℕ)
    (hval : ∀ g ∈ L.normGroup (L.pairingLattice π r),
      IsDiscreteValuationRing.addVal A g ≠ ((e + r - 1 : ℕ) : ℕ∞)) :
    ∀ c : A, mk (e + r) (π ^ (e + r - 1) * c) ∈ L.normImageSubgroup D r →
      mk (e + r) (π ^ (e + r - 1) * c) = 0 := by
  intro c hc
  obtain ⟨g,hg,hge⟩ := hc
  by_contra hn
  exact hval g hg (valuation_of_congruent_socle D (e+r)
    (by have := D.ramification_pos; omega) g c hge hn)

/-- Construct the character on the finite additive quotient by the norm image. -/
theorem exists_soclePrimitive_trivial_on_normImage (r : ℕ) (hr : 1 ≤ r)
    (hval : ∀ g ∈ L.normGroup (L.pairingLattice π r),
      IsDiscreteValuationRing.addVal A g ≠ ((e + r - 1 : ℕ) : ℕ∞)) :
    ∃ χ : AddChar (R (e + r)) ℂ, IsSoclePrimitive D (e + r) χ ∧
      ∀ g ∈ L.normGroup (L.pairingLattice π r), χ (mk (e + r) g) = 1 := by
  letI : Finite (R (e+r)) := D.quotient_finite (e+r)
  let N := L.normImageSubgroup D r
  let p := QuotientAddGroup.mk' N
  have hm : 0 < e+r := by omega
  have hs : p (mk (e+r) (π^(e+r-1))) ≠ 0 := by
    intro hz
    have hN : mk (e+r) (π^(e+r-1)) ∈ N := (QuotientAddGroup.eq_zero_iff _).mp hz
    have he := L.normImage_socle_trivial D r hval 1 (by simpa using hN)
    have hd : π^(e+r) ∣ π^(e+r-1) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using he))
    have hb := (pow_dvd_pow_iff D.uniformizer_irreducible.ne_zero
      D.uniformizer_irreducible.not_isUnit).mp hd
    omega
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr hs
  let χ := ψ.compAddMonoidHom p
  refine ⟨χ, ⟨1, by simpa only [χ, AddChar.compAddMonoidHom_apply, mul_one] using hψ⟩, ?_⟩
  intro g hg
  have hN : mk (e+r) g ∈ N := ⟨g,hg,rfl⟩
  change ψ (p (mk (e+r) g)) = 1
  rw [show p (mk (e+r) g) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hN,
    ψ.map_zero_eq_one]

private def levelVectorMap (m : ℕ) : V →+ G m where
  toFun x i := mk m (x i)
  map_zero' := by ext i; exact map_zero _
  map_add' x y := by ext i; exact map_add _ _ _

private theorem levelVectorMap_surjective (m : ℕ) :
    Function.Surjective (levelVectorMap (n := n) D m) := by
  intro z
  choose x hx using fun i => Ideal.Quotient.mk_surjective (z i)
  exact ⟨x, funext hx⟩

private theorem level_polar_mk (m : ℕ) (x z : V) :
    QuadraticMap.polar (L.levelQuadratic D m)
      (levelVectorMap D m x) (levelVectorMap D m z) = mk m (2 * L.h x z) := by
  have hp := L.Q_polar x z
  have hadd : levelVectorMap D m x + levelVectorMap D m z = levelVectorMap D m (x+z) :=
    ((levelVectorMap D m).map_add x z).symm
  simp only [QuadraticMap.polar] at hp ⊢
  rw [hadd]
  change L.levelQuadratic D m (fun i => mk m ((x+z) i)) -
    L.levelQuadratic D m (fun i => mk m (x i)) -
    L.levelQuadratic D m (fun i => mk m (z i)) = _
  rw [L.levelQuadratic_mk, L.levelQuadratic_mk, L.levelQuadratic_mk,
    ← map_sub, ← map_sub, hp]

/-- Primitivity is tested on all multiples of an element, not on that element alone. -/
private theorem primitive_detects_ideal (m : ℕ) (hm : 0 < m)
    (χ : AddChar (R m) ℂ) (hχ : IsSoclePrimitive D m χ) (a : A) :
    (∀ b : A, χ (mk m (b*a)) = 1) ↔ π^m ∣ a := by
  constructor
  · intro h
    by_contra hd
    have ha : a ≠ 0 := fun hz => hd (hz ▸ dvd_zero _)
    obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha
      D.uniformizer_irreducible
    have hk : k < m := by
      by_contra hn
      apply hd
      rw [hu, u.isUnit.dvd_mul_left]
      exact pow_dvd_pow π (by omega)
    obtain ⟨c,hc⟩ := hχ
    let b : A := ↑(u⁻¹) * π^(m-1-k) * c
    have he : b*a = π^(m-1)*c := by
      have hexp : m-1-k+k = m-1 := by omega
      dsimp [b]
      rw [hu]
      calc
        _ = (↑(u⁻¹) * (u : A)) * (π^(m-1-k)*π^k) * c := by ring
        _ = _ := by rw [u.inv_mul, one_mul, ← pow_add, hexp]
    exact hc (he ▸ h b)
  · intro hd b
    have hz : mk m (b*a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_right hd b))
    rw [hz, χ.map_zero_eq_one]

private theorem dyadic_divisibility (r : ℕ) (a : A) :
    π^(e+r) ∣ (2:A)*a ↔ π^r ∣ a := by
  rw [D.two_eq, mul_assoc, D.twoUnit.isUnit.dvd_mul_left, pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero e D.uniformizer_irreducible.ne_zero)]

private theorem radical_mk_iff (r : ℕ) (χ : AddChar (R (e+r)) ℂ)
    (hχ : IsSoclePrimitive D (e+r) χ) (z : V) :
    levelVectorMap D (e+r) z ∈ L.levelRadical D (e+r) χ ↔ z ∈ L.pairingLattice π r := by
  have hm : 0 < e+r := by have := D.ramification_pos; omega
  constructor
  · intro hz y
    apply (dyadic_divisibility D r (L.h z y)).mp
    apply (primitive_detects_ideal D (e+r) hm χ hχ (2*L.h z y)).mp
    intro b
    have he := hz (levelVectorMap D (e+r) (b • y))
    rw [L.level_polar_mk, LinearMap.map_smul, LinearMap.smul_apply,
      smul_eq_mul, L.h_symmetric.eq y z] at he
    simpa only [mul_left_comm (2:A) b] using he
  · intro hz y
    obtain ⟨y0,rfl⟩ := levelVectorMap_surjective D (e+r) y
    rw [L.level_polar_mk, L.h_symmetric.eq y0 z]
    have hd := (dyadic_divisibility D r (L.h z y0)).mpr (hz y0)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd),
      χ.map_zero_eq_one]

/-- The radical is the image of the pairing lattice. -/
theorem levelRadical_eq_pairingLattice (r : ℕ) (χ : AddChar (R (e+r)) ℂ)
    (hχ : IsSoclePrimitive D (e+r) χ) :
    L.levelRadical D (e+r) χ =
      (L.pairingLattice π r).toAddSubgroup.map (levelVectorMap D (e+r)) := by
  ext z
  obtain ⟨z0,rfl⟩ := levelVectorMap_surjective D (e+r) z
  constructor
  · intro hz
    exact ⟨z0,(L.radical_mk_iff D r χ hχ z0).mp hz,rfl⟩
  · rintro ⟨x,hx,he⟩
    rw [← he]
    exact (L.radical_mk_iff D r χ hχ x).mpr hx

private theorem level_kernel_le_pairing (r : ℕ) :
    (levelVectorMap (n := n) D (e+r)).ker ≤ (L.pairingLattice π r).toAddSubgroup := by
  intro x hx
  have hcoords (i : Fin n) : π^(e+r) ∣ x i := by
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (congrFun hx i))
  choose y hy using hcoords
  have he : x = π^(e+r) • y := by ext i; exact hy i
  rw [he]
  intro z
  exact dvd_trans (pow_dvd_pow π (by omega : r ≤ e+r))
    (L.pairingLattice_smul_mem π (e+r) y z)

/-- Quotient by the image identifies the integral index. -/
private def levelIndexEquiv (r : ℕ) :
    (V ⧸ L.pairingLattice π r) ≃+
      ((G (e+r)) ⧸ ((L.pairingLattice π r).toAddSubgroup.map
        (levelVectorMap D (e+r)))) := by
  let S := (L.pairingLattice π r).toAddSubgroup
  let f := levelVectorMap (n := n) D (e+r)
  let H := S.map f
  let g := (QuotientAddGroup.mk' H).comp f
  have hker : g.ker = S := by
    ext x
    change ((f x : G (e+r)) : (G (e+r)) ⧸ H) = 0 ↔ x ∈ S
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨s,hs,he⟩
      have hd : x-s ∈ f.ker := by
        change f (x-s) = 0
        rw [map_sub, he, sub_self]
      have hm := L.level_kernel_le_pairing D r hd
      simpa only [sub_add_cancel] using S.add_mem hm hs
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hsurj : Function.Surjective g :=
    (QuotientAddGroup.mk'_surjective H).comp (levelVectorMap_surjective D (e+r))
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective g hsurj)

private theorem level_index_card (r : ℕ) :
    Nat.card (G (e+r)) = Nat.card (V ⧸ L.pairingLattice π r) *
      Nat.card ((L.pairingLattice π r).toAddSubgroup.map (levelVectorMap D (e+r))) := by
  rw [Nat.card_congr (L.levelIndexEquiv D r).toEquiv]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _

private theorem index_finite (r : ℕ) : Finite (V ⧸ L.pairingLattice π r) := by
  letI : Finite (R (e+r)) := D.quotient_finite (e+r)
  exact Finite.of_equiv _ (L.levelIndexEquiv D r).symm.toEquiv

/-- The Fourier magnitude is the inverse of the pairing-lattice index. -/
theorem gaussSum_mul_conj_eq_index (r : ℕ) (hr : 1 ≤ r)
    (χ : AddChar (R (e+r)) ℂ) (hχ : IsSoclePrimitive D (e+r) χ)
    (hN : ∀ g ∈ L.normGroup (L.pairingLattice π r), χ (mk (e+r) g) = 1) :
    L.gaussSum D (e+r) χ * (starRingEnd ℂ) (L.gaussSum D (e+r) χ) =
      (Nat.card (V ⧸ L.pairingLattice π r) : ℂ)⁻¹ := by
  classical
  letI : Finite (R (e+r)) := D.quotient_finite (e+r)
  letI : Finite (V ⧸ L.pairingLattice π r) := L.index_finite D r
  have hrad : ∀ z ∈ L.levelRadical D (e+r) χ, χ (L.levelQuadratic D (e+r) z) = 1 := by
    intro z hz
    rw [L.levelRadical_eq_pairingLattice D r χ hχ] at hz
    obtain ⟨z0,hz0,rfl⟩ := hz
    change χ (L.levelQuadratic D (e+r) (fun i => mk (e+r) (z0 i))) = 1
    rw [L.levelQuadratic_mk]
    apply hN
    exact ⟨⟨z0,hz0⟩,0,by simp,by simp⟩
  rw [L.gaussSum_mul_conj, if_pos hrad, L.levelRadical_eq_pairingLattice D r χ hχ]
  have hcard := L.level_index_card D r
  have hcardC : (Nat.card (G (e+r)) : ℂ) =
      (Nat.card (V ⧸ L.pairingLattice π r) : ℂ) *
        (Nat.card ((L.pairingLattice π r).toAddSubgroup.map
          (levelVectorMap D (e+r))) : ℂ) := by exact_mod_cast hcard
  have hG : (Nat.card (G (e+r)) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := G (e+r))).ne'
  have hI : (Nat.card (V ⧸ L.pairingLattice π r) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := V ⧸ L.pairingLattice π r)).ne'
  apply (mul_left_cancel₀ hI)
  calc
    _ = (Nat.card (G (e+r)) : ℂ)⁻¹ *
        ((Nat.card (V ⧸ L.pairingLattice π r) : ℂ) *
          (Nat.card ((L.pairingLattice π r).toAddSubgroup.map
            (levelVectorMap D (e+r))) : ℂ)) := by ring
    _ = (Nat.card (G (e+r)) : ℂ)⁻¹ * (Nat.card (G (e+r)) : ℂ) := by rw [← hcardC]
    _ = 1 := inv_mul_cancel₀ hG
    _ = _ := (mul_inv_cancel₀ hI).symm

/-- Under the valuation exclusion in `lem:gauss-nonvanishing`, some
socle-primitive character has nonzero Gauss sum. -/
theorem gauss_sum_ne_zero (r : ℕ) (hr : 1 ≤ r)
    (hval : ∀ g ∈ L.normGroup (L.pairingLattice π r),
      IsDiscreteValuationRing.addVal A g ≠ ((e + r - 1 : ℕ) : ℕ∞)) :
    ∃ χ : AddChar (R (e+r)) ℂ, IsSoclePrimitive D (e+r) χ ∧
      L.gaussSum D (e+r) χ ≠ 0 := by
  obtain ⟨χ,hχ,hN⟩ := L.exists_soclePrimitive_trivial_on_normImage D r hr hval
  refine ⟨χ,hχ,?_⟩
  intro hz
  have he := L.gaussSum_mul_conj_eq_index D r hr χ hχ hN
  rw [hz, zero_mul] at he
  haveI : Finite (V ⧸ L.pairingLattice π r) := L.index_finite D r
  have hc : (Nat.card (V ⧸ L.pairingLattice π r) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := V ⧸ L.pairingLattice π r)).ne'
  exact (inv_ne_zero hc) he.symm

end LocalDensityMass.BasedLattice
