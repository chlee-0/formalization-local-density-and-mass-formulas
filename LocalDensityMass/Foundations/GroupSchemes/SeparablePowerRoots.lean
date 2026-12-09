import LocalDensityMass.Foundations.FlatDescent.GroupFlatFromOpen
import LocalDensityMass.Foundations.GroupSchemes.PowerMapDominance
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteFunctionGroupReflectionCore

/-! Separable annihilators give odd-order roots in the same group.
Dense ordinary opens connect these point equations to the square morphism.
No source separability-open existence or target power dominance is asserted. -/
noncomputable section
open Polynomial
namespace LocalDensityMass.SeparableOddOrder
variable {K R G : Type*} [Field K] [CharP K 2] [Ring R] [Algebra K R] [Group G]
/-- A squarefree minimal polynomial removes a two-power equation
inside ANY algebra, including the zero algebra. -/
theorem pow_eq_one_of_two_power (f : R) (r m : ℕ)
    (hs : (minpoly K f).Separable) (hf : (f^m)^(2^r) = 1) : f^m = 1 := by
  have hd : minpoly K f ∣ ((Polynomial.X^m-1 : K[X])^(2^r)) := by
    apply minpoly.dvd
    rw [map_pow,map_sub,map_pow,Polynomial.aeval_X,map_one,
      CharacteristicTwoUnipotence.sub_one_pow (k := K),hf,sub_self]
  have h := minpoly.dvd_iff.mp ((hs.squarefree.dvd_pow_iff_dvd (pow_ne_zero r (by decide))).mp hd)
  simpa only [map_sub,map_pow,Polynomial.aeval_X,map_one,sub_eq_zero] using h

/-- A separable annihilator removes all two-primary order, with no eigenbasis. -/
theorem odd_of_separable_annihilator (ρ : G →* R) (hρ : Function.Injective ρ)
    (x : G) (hx : IsOfFinOrder x) (p : K[X]) (hp : p.Separable)
    (hz : aeval (ρ x) p = 0) : Odd (orderOf x) := by
  obtain ⟨r,m,hm,hn⟩ := Nat.exists_eq_two_pow_mul_odd hx.orderOf_pos.ne'
  have hsf : Squarefree (minpoly K (ρ x)) := hp.squarefree.squarefree_of_dvd (minpoly.dvd K (ρ x) hz)
  have hpow : (ρ x^m-1)^(2^r) = 0 := by
    rw [CharacteristicTwoUnipotence.sub_one_pow (k := K),← pow_mul,Nat.mul_comm,← hn,← map_pow,pow_orderOf_eq_one,map_one,sub_self]
  have hd : minpoly K (ρ x) ∣ ((X^m-1 : K[X])^(2^r)) := by
    apply minpoly.dvd
    simpa only [map_pow,map_sub,aeval_X,map_one] using hpow
  have hd' : minpoly K (ρ x) ∣ (X^m-1 : K[X]) :=
    (hsf.dvd_pow_iff_dvd (pow_ne_zero r (by decide))).mp hd
  have he : (ρ x)^m = 1 := by
    have h := minpoly.dvd_iff.mp hd'
    simpa only [map_sub,map_pow,aeval_X,map_one,sub_eq_zero] using h
  have hx' : x^m = 1 := hρ (by simpa only [map_pow,map_one] using he)
  exact hm.of_dvd_nat (orderOf_dvd_of_pow_eq_one hx')

/-- The exact polynomial criterion is equivalent to odd order for a genuine
faithful algebra-valued representation of a finite-order point. -/
theorem odd_iff_minpoly_separable (ρ : G →* R) (hρ : Function.Injective ρ)
    (x : G) (hx : IsOfFinOrder x) : Odd (orderOf x) ↔ (minpoly K (ρ x)).Separable := by
  constructor
  · intro ho
    have hs : (X^(orderOf x)-1 : K[X]).Separable := by
      simpa only [C_1] using (separable_X_pow_sub_C' 2 (orderOf x) (1 : K)
        (by simpa only [even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr ho)) one_ne_zero)
    apply hs.of_dvd
    apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,map_one,← map_pow,pow_orderOf_eq_one,map_one,sub_self]
  · intro hs
    exact odd_of_separable_annihilator ρ hρ x hx _ hs (minpoly.aeval K (ρ x))
/-- Jointly faithful families suffice; no individual representation need be
faithful, and the index type need not be finite or nonempty. -/
theorem odd_of_separable_family {G I : Type*} [Group G]
    {R : I → Type*} [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (ρ : ∀ i, G →* R i)
    (hρ : ∀ x y : G, (∀ i, ρ i x = ρ i y) → x = y)
    (x : G) (hx : IsOfFinOrder x) (hs : ∀ i, (minpoly K (ρ i x)).Separable) :
    Odd (orderOf x) := by
  obtain ⟨r,m,hm,hn⟩ := Nat.exists_eq_two_pow_mul_odd hx.orderOf_pos.ne'
  have hp : (x^m)^(2^r) = 1 := by rw [← pow_mul,Nat.mul_comm,← hn,pow_orderOf_eq_one]
  have he : x^m = 1 := by
    apply hρ
    intro i
    rw [map_pow,map_one]
    exact pow_eq_one_of_two_power (ρ i x) r m (hs i)
      (by rw [← map_pow,← map_pow,hp,map_one])
  exact hm.of_dvd_nat (orderOf_dvd_of_pow_eq_one he)
end LocalDensityMass.SeparableOddOrder
namespace LocalDensityMass.OddOrderSquareRoot
variable {G : Type*} [Group G]
theorem exists_odd_root (x : G) (hx : Odd (orderOf x)) :
    ∃ y : G, y^2 = x ∧ Odd (orderOf y) ∧ Commute y x := by
  have hodd := hx
  obtain ⟨m,hm⟩ := hx
  refine ⟨x^(m+1),?_,?_,Commute.pow_left (Commute.refl x) _⟩
  · rw [← pow_mul,show (m+1)*2 = orderOf x+1 by omega,pow_succ,pow_orderOf_eq_one,one_mul]
  · exact hodd.of_dvd_nat (orderOf_pow_dvd (x := x) _)
end LocalDensityMass.OddOrderSquareRoot

namespace LocalDensityMass.SeparableOddOrder
variable {K V G : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Group G]
/-- The characteristic polynomial is an annihilator; its separability
suffices without an eigenbasis, including the empty matrix. -/
theorem odd_of_charpoly_separable (ρ : G →* Module.End K V) (hρ : Function.Injective ρ)
    (x : G) (hx : IsOfFinOrder x) (hs : (ρ x).charpoly.Separable) : Odd (orderOf x) :=
  odd_of_separable_annihilator ρ hρ x hx _ hs (LinearMap.aeval_self_charpoly (ρ x))
end LocalDensityMass.SeparableOddOrder

open CategoryTheory AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.OddOrderSquareRoot
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
  (G : Over (NaiveOrthogonal.Base (A := K))) [GrpObj G]
  [LocallyOfFiniteType G.hom]

/-- Closed-field rational points of a dense open, with square
roots, prove dominance of the square morphism. No power group law,
point topology or supplied scheme-image certificate is used. -/
theorem square_dominant_of_dense_open (O : Set G.left) (hO : IsOpen O) (hd : Dense O)
    (hroot : ∀ p : AffineEtaleReduction.affine (A := K) K ⟶ G,
      p.left (IsLocalRing.closedPoint K) ∈ O → ∃ q, q^2 = p) :
    IsDominant ((𝟙 G)^2).left := by
  apply (isDominant_iff _).mpr
  apply dense_iff_inter_open.mpr
  intro U hU hUn
  have hi : (U ∩ O).Nonempty := (dense_iff_inter_open.mp hd U hU hUn).mono (by tauto)
  letI : JacobsonSpace G.left := @LocallyOfFiniteType.jacobsonSpace G.left (Spec (.of K)) G.hom inferInstance inferInstance
  obtain ⟨y,hy,hclosed⟩ := nonempty_inter_closedPoints hi (hU.inter hO).isLocallyClosed
  let p := (ComponentAffine.sameFieldTestIso (k := K)).hom ≫ GroupFlatOpen.point y hclosed
  have hp : p.left (IsLocalRing.closedPoint K) = y := GroupFlatOpen.point_value y hclosed
  obtain ⟨q,hq⟩ := hroot p (by rw [hp]; exact hy.2)
  have hpoint := congrArg (fun t => t.left (IsLocalRing.closedPoint K))
    ((PowerMapDominance.point_power 2 _ q).trans hq)
  refine ⟨y,hy.1,q.left (IsLocalRing.closedPoint K),?_⟩
  exact hpoint.trans hp

/-- An irreducible group needs only a nonempty ordinary odd-order
open; square roots are powers of the same point and so remain in this group. -/
theorem square_dominant_of_odd_open [IrreducibleSpace G.left]
    (O : Set G.left) (hO : IsOpen O) (hne : O.Nonempty)
    (hodd : ∀ p : AffineEtaleReduction.affine (A := K) K ⟶ G,
      p.left (IsLocalRing.closedPoint K) ∈ O → Odd (orderOf p)) :
    IsDominant ((𝟙 G)^2).left := by
  apply square_dominant_of_dense_open G O hO (hO.dense hne)
  intro p hp
  obtain ⟨q,hq,_,_⟩ := exists_odd_root p (hodd p hp)
  exact ⟨q,hq⟩
end LocalDensityMass.OddOrderSquareRoot
