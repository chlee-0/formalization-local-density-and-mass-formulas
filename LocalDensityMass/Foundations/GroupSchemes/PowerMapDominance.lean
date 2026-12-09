import LocalDensityMass.Foundations.FlatDescent.AffineGroupFlatNeighborhood
import LocalDensityMass.Foundations.Unipotence.UnitriangularTwoPower
/-! Integral finite squares transfer endomorphism dominance.
Uniform characteristic-two powers remove the two-part of finite-order points.
No source power-map dominance or semisimplicity is assumed proved. -/
noncomputable section
namespace LocalDensityMass.IntegralPowerTransfer
variable {R S T : Type*} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S] [CommRing T]
/-- Integral extension of a domain reflects injectivity from its restriction. -/
theorem injective_of_integral_restriction (i : R →+* S) (hi : i.IsIntegral)
    (f : S →+* T) (hf : Function.Injective (f.comp i)) : Function.Injective f := by
  letI : Algebra R S := i.toAlgebra
  letI : Algebra.IsIntegral R S := ⟨hi⟩
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  apply Ideal.eq_bot_of_comap_eq_bot (R := R)
  change RingHom.ker (f.comp i) = ⊥
  exact (RingHom.injective_iff_ker_eq_bot _).mp hf

theorem endomorphism_injective (i : R →+* S) (hi : i.IsIntegral)
    (hinj : Function.Injective i) (f : S →+* S) (g : R →+* R)
    (hsq : f.comp i = i.comp g) (hg : Function.Injective g) : Function.Injective f := by
  apply injective_of_integral_restriction i hi f
  rw [hsq]
  exact hinj.comp hg
end LocalDensityMass.IntegralPowerTransfer
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.IntegralPowerTransfer
universe u
variable {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsIntegral X] [IsReduced Y]
  
/-- The finite dominant square transfers dominance of a target
endomorphism, without identifying the finite kernel or requiring separability. -/
theorem dominant_of_finite_square (q : X ⟶ Y) [IsFinite q] [IsDominant q]
    (f : X ⟶ X) (g : Y ⟶ Y) [IsDominant g]
    (hsq : f ≫ q = q ≫ g) : IsDominant f := by
  letI : IsAffineHom g := isAffineHom_of_isAffine g
  letI : QuasiCompact g := inferInstance
  letI : Nontrivial Γ(Y,⊤) := q.appTop.hom.domain_nontrivial
  letI : IsSchemeTheoreticallyDominant g := (isSchemeTheoreticallyDominant_iff_isDominant g).mpr inferInstance
  letI : IsSchemeTheoreticallyDominant q := (isSchemeTheoreticallyDominant_iff_isDominant q).mpr inferInstance
  apply isDominant_of_of_appTop_injective
  have hfin : q.appTop.hom.Finite := q.finite_app ⊤ (isAffineOpen_top Y)
  have hint : q.appTop.hom.IsIntegral := by
    algebraize [q.appTop.hom]
    letI := hfin
    exact Algebra.IsIntegral.isIntegral
  apply endomorphism_injective q.appTop.hom hint
  · exact q.app_injective ⊤
  · have h := congrArg (fun t : X ⟶ Y => t.appTop.hom) hsq
    simpa only [Scheme.Hom.comp_appTop,CommRingCat.hom_comp] using h
  · exact g.app_injective ⊤
end LocalDensityMass.IntegralPowerTransfer

namespace LocalDensityMass.UniformOddPower
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
omit [CharP K 2] in
/-- Kernel stabilization bounds nilpotence by the same dimension,
including dimension zero. -/
theorem nilpotent_pow_finrank (f : Module.End K V) (hf : IsNilpotent f) :
    f^(Module.finrank K V) = 0 := by
  obtain ⟨r,hr⟩ := hf
  ext v
  have h : v ∈ LinearMap.ker (f^r) := by simp [hr]
  exact Module.End.ker_pow_le_ker_pow_finrank f r h

/-- One uniform two-power makes every finite-order faithfully represented
point have odd order. No eigenbasis or closed-field premise is supplied. -/
theorem point_power_odd {G : Type*} [Group G]
    (ρ : G →* Module.End K V) (hρ : Function.Injective ρ)
    (x : G) (hx : IsOfFinOrder x) : Odd (orderOf (x^(2^(Module.finrank K V)))) := by
  obtain ⟨r,m,hm,hn⟩ := Nat.exists_eq_two_pow_mul_odd hx.orderOf_pos.ne'
  have hp : (x^m)^(2^r) = 1 := by rw [← pow_mul,Nat.mul_comm,← hn,pow_orderOf_eq_one]
  have hnil := CharacteristicTwoUnipotence.sub_one_nilpotent (k := K) (ρ (x^m)) r (by rw [← map_pow,hp,map_one])
  have hz := nilpotent_pow_finrank (ρ (x^m)-1) hnil
  have hz' : (ρ (x^m)-1)^(2^(Module.finrank K V)) = 0 :=
    pow_eq_zero_of_le (Unitriangular.dimension_le_two_power _) hz
  rw [CharacteristicTwoUnipotence.sub_one_pow (k := K),sub_eq_zero] at hz'
  have hg : (x^m)^(2^(Module.finrank K V)) = 1 := hρ (by simpa only [map_pow,map_one] using hz')
  have hg' : (x^(2^(Module.finrank K V)))^m = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact hg
  exact hm.of_dvd_nat (orderOf_dvd_of_pow_eq_one hg')
end LocalDensityMass.UniformOddPower

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.PowerMapDominance
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]

/-- Categorical power maps retain their exact whole point equations. -/
theorem point_power (n : ℕ) (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    p ≫ (𝟙 G)^n = p^n := by rw [MonObj.comp_pow,Category.comp_id]

/-- The hom square for ANY power, without a commutative-group premise. -/
theorem square (q : G ⟶ H) [IsMonHom q] (n : ℕ) :
    ((𝟙 G)^n) ≫ q = q ≫ ((𝟙 H)^n) := by
  rw [MonObj.pow_comp,Category.id_comp,MonObj.comp_pow,Category.comp_id]

/-- A finite dominant group map transfers dominance of every power
from its target to its integral source. No whole-kernel reduction assumption. -/
theorem dominant_of_finite (q : G ⟶ H) [IsMonHom q]
    [IsAffine G.left] [IsAffine H.left] [IsIntegral G.left] [IsReduced H.left]
    [IsFinite q.left] [IsDominant q.left] (n : ℕ)
    (hd : IsDominant ((𝟙 H)^n).left) : IsDominant ((𝟙 G)^n).left := by
  letI := hd
  exact IntegralPowerTransfer.dominant_of_finite_square q.left ((𝟙 G)^n).left ((𝟙 H)^n).left
    (congrArg (fun f : G ⟶ H => f.left) (square q n))
/-- Literal composition of power morphisms, on the same group scheme. -/
theorem power_comp (a b : ℕ) : ((𝟙 G)^a) ≫ ((𝟙 G)^b) = (𝟙 G)^(a*b) := by
  rw [MonObj.comp_pow,Category.comp_id,← pow_mul]

/-- Dominance of the square map gives all iterated two-powers. -/
theorem two_power_dominant (hd : IsDominant ((𝟙 G)^2).left) (r : ℕ) :
    IsDominant ((𝟙 G)^(2^r)).left := by
  letI := hd
  induction r with
  | zero => simpa only [pow_zero,pow_one] using (inferInstanceAs (IsDominant (𝟙 G.left)))
  | succ r ih =>
    letI := ih
    have ht : IsDominant ((show G ⟶ G from ((𝟙 G)^(2^r)) ≫ ((𝟙 G)^2)).left) := by
      change IsDominant (((𝟙 G)^(2^r)).left ≫ ((𝟙 G)^2).left)
      infer_instance
    rw [power_comp] at ht
    simpa only [pow_succ] using ht

end LocalDensityMass.PowerMapDominance

namespace LocalDensityMass.PowerMapDominance
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))}
  [IsAffine G.left] [IsAffine H.left] [LocallyOfFiniteType G.hom]
  [LocallyOfFiniteType H.hom] [IsReduced H.left] [GrpObj H]

/-- A generic flat open produces a nonempty open in the whole image
of any dominant affine finite-type map. The map need not be a group hom. -/
theorem nonempty_open_image (f : G ⟶ H) [IsDominant f.left] :
    ∃ O : Set H.left, IsOpen O ∧ O.Nonempty ∧ O ⊆ Set.range f.left := by
  obtain ⟨V,hV,hflat⟩ := AffineGroupFlatNeighborhood.nonempty_flat_open f
  letI : LocallyOfFinitePresentation f.left := AffineGroupFlatNeighborhood.map_finitePresentation f
  let π := pullback.fst V.ι f.left
  letI : Flat π := hflat
  let j := π ≫ V.ι
  have hj : IsOpenMap j := V.ι.isOpenEmbedding.isOpenMap.comp π.isOpenMap
  have hr : Set.range j = Set.range V.ι ∩ Set.range f.left := Scheme.Pullback.range_fst_comp _ _
  obtain ⟨x,hx⟩ := f.left.denseRange.exists_mem_open V.isOpen hV
  refine ⟨Set.range j,hj.isOpen_range,?_,?_⟩
  · rw [hr]
    exact ⟨f.left x,⟨⟨f.left x,hx⟩,rfl⟩,⟨x,rfl⟩⟩
  · rw [hr]
    exact Set.inter_subset_right

omit [LocallyOfFiniteType H.hom] [IsReduced H.left] [GrpObj H] in
/-- Closed-field point membership in the whole affine scheme image
lifts the entire point. No arbitrary-test surjectivity is asserted. -/
theorem point_lift_of_image [IsAlgClosed k] (f : G ⟶ H)
    (p : AffineEtaleReduction.affine (A := k) k ⟶ H)
    (hp : p.left (IsLocalRing.closedPoint k) ∈ Set.range f.left) :
    ∃ x : AffineEtaleReduction.affine (A := k) k ⟶ G, x ≫ f = p := by
  let R := NaiveOrthogonal.globalRing H
  let S := NaiveOrthogonal.globalRing G
  letI := ComponentAffine.globalFiniteType G
  let φ := NaiveOrthogonal.globalPullback f
  let ε := AffineEtaleReduction.coordinates R (p ≫ (ComponentAffine.globalIso H).hom)
  have hev : (ComponentAffine.globalIso H).hom.left (p.left (IsLocalRing.closedPoint k)) =
      GeometricImagePoint.prime ε := by
    change (p ≫ (ComponentAffine.globalIso H).hom).left (IsLocalRing.closedPoint k) = _
    rw [← AffineEtaleReduction.affineMap_coordinates R (p ≫ (ComponentAffine.globalIso H).hom)]
    apply PrimeSpectrum.ext
    ext r
    rw [show IsLocalRing.closedPoint k = GeometricImagePoint.prime (AlgHom.id k k) from Subsingleton.elim _ _]
    rfl
  obtain ⟨v,hv⟩ := hp
  have hmem : GeometricImagePoint.prime ε ∈ Set.range (PrimeSpectrum.comap φ.toRingHom) := by
    refine ⟨(ComponentAffine.globalIso G).hom.left v,?_⟩
    have he := congrArg (fun g : G ⟶ AffineEtaleReduction.affine (A := k) R => g.left v)
      (AffineFieldFlat.coordinate_square f)
    change (AffineEtaleReduction.affineMap φ).left ((ComponentAffine.globalIso G).hom.left v) = _
    change (AffineEtaleReduction.affineMap φ).left ((ComponentAffine.globalIso G).hom.left v) =
      (ComponentAffine.globalIso H).hom.left (f.left v) at he
    exact he.trans ((congrArg (fun z => (ComponentAffine.globalIso H).hom.left z) hv).trans hev)
  obtain ⟨ψ,hψ⟩ := (GeometricImagePoint.image_iff_lift φ ε).mp hmem
  refine ⟨AffineEtaleReduction.affineMap ψ ≫ (ComponentAffine.globalIso G).inv,?_⟩
  apply (cancel_mono (ComponentAffine.globalIso H).hom).mp
  rw [Category.assoc,Category.assoc,← AffineFieldFlat.coordinate_expression f,
    ← AffineEtaleReduction.affineMap_comp,hψ]
  exact AffineEtaleReduction.affineMap_coordinates R _
end LocalDensityMass.PowerMapDominance
