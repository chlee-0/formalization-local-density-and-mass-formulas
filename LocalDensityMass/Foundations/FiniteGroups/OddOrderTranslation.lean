import LocalDensityMass.Foundations.Representations.EigenbasisUnipotence

/-! Central two-power elements are killed by an odd-order translated pair.
Nonempty scheme opens construct such pairs under irreducibility.
The existence of an odd-order open in the Q is not asserted. -/
noncomputable section
namespace LocalDensityMass.OddOrderTranslation
variable {G : Type*} [Group G]

/-- Coprime power equations force identity, including exponent one. -/
theorem eq_one_of_coprime_powers (z : G) {a b : ℕ} (h : Nat.Coprime a b)
    (ha : z^a = 1) (hb : z^b = 1) : z = 1 := by
  apply orderOf_eq_one_iff.mp
  apply Nat.dvd_one.mp
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  simpa only [h.gcd_eq_one] using hd

/-- Only power equations and one commutation law are needed. The
finite orders need not be minimal; oddness supplies the coprime comparison. -/
theorem eq_one_of_two_power_odd_translate (z x : G) (r a b : ℕ)
    (hz : z^(2^r) = 1) (ha : Odd a) (hb : Odd b)
    (hx : x^a = 1) (htranslate : (z*x)^b = 1) (hc : Commute z x) : z = 1 := by
  have hx' : x^(a*b) = 1 := by rw [pow_mul,hx,one_pow]
  have ht : (z*x)^(a*b) = 1 := by rw [Nat.mul_comm,pow_mul,htranslate,one_pow]
  have hz' : z^(a*b) = 1 := by
    rw [hc.mul_pow,hx',mul_one] at ht
    exact ht
  exact eq_one_of_coprime_powers z ((Nat.coprime_two_left.mpr (ha.mul hb)).pow_left r) hz hz'

/-- The direct order formulation retains the ambient group orders. -/
theorem eq_one_of_two_power_odd_orders (z x : G) (r : ℕ)
    (hz : z^(2^r) = 1) (hx : Odd (orderOf x))
    (ht : Odd (orderOf (z*x))) (hc : Commute z x) : z = 1 :=
  eq_one_of_two_power_odd_translate z x r _ _ hz hx ht
    (pow_orderOf_eq_one x) (pow_orderOf_eq_one (z*x)) hc
end LocalDensityMass.OddOrderTranslation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.TranslatedOpenPoints
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
  (G : Over (NaiveOrthogonal.Base (A := K))) [GrpObj G]
  [LocallyOfFiniteType G.hom] [IrreducibleSpace G.left]

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [IrreducibleSpace G.left] in
/-- Proper source-test conversion retains the entire translation
equation. No topology is placed on the field-point group. -/
theorem right_translation_point
    (z p : AffineEtaleReduction.affine (A := K) K ⟶ G) :
    p ≫ (GrpObj.mulRight ((ComponentAffine.sameFieldTestIso (k := K)).inv ≫ z)).hom = p*z := by
  simp only [GrpObj.mulRight_hom,comp_lift_assoc,Category.comp_id,comp_toUnit_assoc]
  have h : toUnit (AffineEtaleReduction.affine (A := K) K) ≫
      (ComponentAffine.sameFieldTestIso (k := K)).inv = 𝟙 _ := by
    rw [show toUnit (AffineEtaleReduction.affine (A := K) K) =
      (ComponentAffine.sameFieldTestIso (k := K)).hom from Subsingleton.elim _ _,Iso.hom_inv_id]
  rw [← Category.assoc,h,Category.id_comp]
  rfl

/-- Every nonempty open meets its translated preimage in a closed-field rational point. No point-coverage or pair certificate is input. -/
theorem pair_in_open (z : AffineEtaleReduction.affine (A := K) K ⟶ G)
    (O : Set G.left) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ x : AffineEtaleReduction.affine (A := K) K ⟶ G,
      x.left (IsLocalRing.closedPoint K) ∈ O ∧
      (x*z).left (IsLocalRing.closedPoint K) ∈ O := by
  let t := GrpObj.mulRight ((ComponentAffine.sameFieldTestIso (k := K)).inv ≫ z)
  have ht : IsOpen (t.hom.left ⁻¹' O) := hO.preimage t.hom.left.continuous
  have htn : (t.hom.left ⁻¹' O).Nonempty := by
    obtain ⟨y,hy⟩ := hne
    obtain ⟨v,hv⟩ := t.hom.left.homeomorph.surjective y
    change t.hom.left v = y at hv
    exact ⟨v,by change t.hom.left v ∈ O; rw [hv]; exact hy⟩
  have hi := nonempty_preirreducible_inter hO ht hne htn
  letI : JacobsonSpace G.left := @LocallyOfFiniteType.jacobsonSpace G.left (Spec (.of K)) G.hom inferInstance inferInstance
  obtain ⟨y,hy,hclosed⟩ := nonempty_inter_closedPoints hi (hO.inter ht).isLocallyClosed
  let p := GroupFlatOpen.point y hclosed
  let x := (ComponentAffine.sameFieldTestIso (k := K)).hom ≫ p
  have hx : x.left (IsLocalRing.closedPoint K) = y := by
    exact GroupFlatOpen.point_value y hclosed
  refine ⟨x,by rw [hx]; exact hy.1,?_⟩
  have hp := congrArg (fun f => f.left (IsLocalRing.closedPoint K)) (right_translation_point G z x)
  change t.hom.left (x.left (IsLocalRing.closedPoint K)) = (x*z).left (IsLocalRing.closedPoint K) at hp
  rw [← hp,hx]
  exact hy.2

/-- Conditional geometric endpoint: the input is an ordinary nonempty open
of odd-order points, not a source reductivity or centrality theorem. -/
theorem central_two_power_eq_one (z : AffineEtaleReduction.affine (A := K) K ⟶ G)
    (r : ℕ) (hz : z^(2^r) = 1)
    (hc : ∀ x : AffineEtaleReduction.affine (A := K) K ⟶ G, Commute z x)
    (O : Set G.left) (hO : IsOpen O) (hne : O.Nonempty)
    (hodd : ∀ x : AffineEtaleReduction.affine (A := K) K ⟶ G,
      x.left (IsLocalRing.closedPoint K) ∈ O → Odd (orderOf x)) : z = 1 := by
  obtain ⟨x,hx,ht⟩ := pair_in_open G z O hO hne
  exact OddOrderTranslation.eq_one_of_two_power_odd_orders z x r hz (hodd x hx) (by rw [(hc x).eq]; exact hodd (x*z) ht) (hc x)
end LocalDensityMass.TranslatedOpenPoints

universe v
namespace LocalDensityMass.AlgebraicOddEigenbasis
variable {k K V : Type u} {idx : Type v} [Field k] [Fintype k] [CharP k 2]
  [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
  [AddCommGroup V] [Module K V] [Fintype idx]
include k

/-- One finite coefficient field contains all eigenvalues. Its odd
unit-group exponent kills the entire operator, including the zero space. -/
theorem odd_power (b : Module.Basis idx K V) (f : Module.End K V)
    (a : idx → K) (ha : ∀ i, f (b i) = a i • b i) (hne : ∀ i, a i ≠ 0) :
    ∃ N : ℕ, Odd N ∧ f^N = 1 := by
  classical
  let s := Finset.univ.image a
  let E := IntermediateField.adjoin k (s : Set K)
  letI : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  letI : Finite E := Module.finite_of_finite k
  letI : Fintype E := Fintype.ofFinite E
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
  letI : CharP E 2 := inferInstance
  obtain ⟨d,_,hd⟩ := FiniteField.card E 2
  have heven : Fintype.card E % 2 = 0 := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero d.ne_zero
    rw [hd,hr,pow_succ,Nat.mul_mod]
    simp
  have hpos : 0 < Fintype.card E := Fintype.card_pos
  have hodd : Odd (Fintype.card E-1) := Nat.odd_iff.mpr (by omega)
  refine ⟨Fintype.card E-1,hodd,?_⟩
  apply b.ext
  intro i
  have hi : a i ∈ E := IntermediateField.subset_adjoin k _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  let v : E := ⟨a i,hi⟩
  have hv : v ≠ 0 := by intro h; exact hne i (congrArg Subtype.val h)
  have hp := congrArg (fun z : E => (z : K)) (FiniteField.pow_card_sub_one_eq_one v hv)
  change (a i)^(Fintype.card E-1) = 1 at hp
  simp only [EigenbasisUnipotence.pow_apply f (b i) (a i) (ha i),hp,one_smul,Module.End.one_apply]

/-- A genuine group action supplies the nonzero eigenvalues internally.
Point faithfulness is not needed for this represented power equation. -/
theorem representation_odd_power {H : Type u} [Group H]
    (ρ : H →* Module.End K V) (g : H) (b : Module.Basis idx K V)
    (a : idx → K) (ha : ∀ i, ρ g (b i) = a i • b i) :
    ∃ N : ℕ, Odd N ∧ (ρ g)^N = 1 := by
  apply odd_power (k := k) b (ρ g) a ha
  intro i hi
  have h := congrArg (fun v => ρ g⁻¹ v) (ha i)
  rw [hi,zero_smul,map_zero] at h
  change (ρ g⁻¹ * ρ g) (b i) = 0 at h
  rw [← map_mul,inv_mul_cancel,map_one] at h
  exact b.ne_zero i h

/-- Faithfulness transfers the derived odd exponent to the point; finite-dimensionality is carried by the finite eigenbasis. -/
theorem point_odd_order {H : Type u} [Group H]
    (ρ : H →* Module.End K V) (hρ : Function.Injective ρ) (g : H)
    (b : Module.Basis idx K V) (a : idx → K)
    (ha : ∀ i, ρ g (b i) = a i • b i) : Odd (orderOf g) := by
  obtain ⟨N,hN,hp⟩ := representation_odd_power (k := k) ρ g b a ha
  have hg : g^N = 1 := hρ (by simpa only [map_pow,map_one] using hp)
  exact hN.of_dvd_nat (orderOf_dvd_of_pow_eq_one hg)
end LocalDensityMass.AlgebraicOddEigenbasis
