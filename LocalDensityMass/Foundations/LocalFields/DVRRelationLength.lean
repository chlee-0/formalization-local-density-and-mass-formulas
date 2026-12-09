import LocalDensityMass.Foundations.CotangentTheory.AdaptedGlobalDifferentialMaps
import LocalDensityMass.Foundations.CotangentTheory.AdaptedRelationSaturation
import LocalDensityMass.Geometry.Smoothening.AdaptedCotangentQuotients

/-! Quotient torsion and the pi-power relation sandwich over a DVR.
No finite relation ideal or differential span is assumed saturated. -/
noncomputable section
open scoped nonZeroDivisors
namespace LocalDensityMass.PiRelationModule
variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]

theorem saturation_mono (π : A) {H N : Submodule A V} (h : H ≤ N) :
    saturation π H ≤ saturation π N := by
  rintro x ⟨n, hn⟩
  exact ⟨n, h hn⟩

theorem saturation_idem (π : A) (H : Submodule A V) :
    saturation π (saturation π H) = saturation π H := by
  apply le_antisymm
  · rintro x ⟨n, m, hm⟩
    exact ⟨m + n, by simpa only [pow_add, mul_smul] using hm⟩
  · exact le_saturation π _

theorem saturation_eq_of_sandwich (π : A) (H N : Submodule A V)
    (h : H ≤ N ∧ N ≤ saturation π H) :
    saturation π N = saturation π H := by
  apply le_antisymm
  · exact (saturation_mono π h.2).trans_eq (saturation_idem π H)
  · exact saturation_mono π h.1

/-- The usual exact-sequence length equation, with the kernel presented by an
surjective map before specializing nested torsion quotients. -/
theorem length_eq_quotient_kernel_add {M N W : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup W] [Module A W]
    (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (g : W →ₗ[A] LinearMap.ker f) (hg : Function.Surjective g) :
    Module.length A M = Module.length A (W ⧸ LinearMap.ker g) + Module.length A N := by
  have hlen := (LinearMap.quotKerEquivOfSurjective g hg).length_eq
  rw [Module.length_eq_add_of_exact (LinearMap.ker f).subtype f
    (Submodule.subtype_injective _) hf (LinearMap.exact_subtype_ker_map f)]
  exact congrArg (fun l => l + Module.length A N) hlen.symm

variable [IsDomain A] [IsDiscreteValuationRing A]

/-- Quotient torsion is exactly the image of power-saturated relations. -/
theorem mk_mem_torsion_iff (π : A) (hπ : Irreducible π) (H : Submodule A V) (x : V) :
    H.mkQ x ∈ Submodule.torsion A (V ⧸ H) ↔ x ∈ saturation π H := by
  constructor
  · rintro ⟨a, ha⟩
    have haz : (a : A) • x ∈ H := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change H.mkQ ((a : A) • x) = 0
      rw [map_smul]
      exact ha
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.coe_ne_zero a) hπ
    rw [hu, mul_smul] at haz
    refine ⟨n, ?_⟩
    simpa only [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] using H.smul_mem (↑u⁻¹ : A) haz
  · rintro ⟨n, hn⟩
    refine ⟨⟨π ^ n, mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hπ.ne_zero)⟩, ?_⟩
    change π ^ n • H.mkQ x = 0
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hn

/-- A sandwich gives a surjection on quotient torsion, with classes. -/
theorem torsion_factor_surjective (π : A) (hπ : Irreducible π)
    (H N : Submodule A V) (h : H ≤ N ∧ N ≤ saturation π H) :
    Function.Surjective (TorsionComparison.map (Submodule.factor h.1)) := by
  intro y
  obtain ⟨x, hx⟩ := N.mkQ_surjective (y : V ⧸ N)
  have hxt : x ∈ saturation π N := (mk_mem_torsion_iff π hπ N x).mp (hx ▸ y.property)
  rw [saturation_eq_of_sandwich π H N h] at hxt
  refine ⟨⟨H.mkQ x, (mk_mem_torsion_iff π hπ H x).mpr hxt⟩, ?_⟩
  apply Subtype.ext
  exact hx

/-- Enlarging relations within their saturation can only lower quotient torsion length. -/
theorem torsion_length_le_of_sandwich (π : A) (hπ : Irreducible π)
    (H N : Submodule A V) (h : H ≤ N ∧ N ≤ saturation π H) :
    Module.length A (Submodule.torsion A (V ⧸ N)) ≤
      Module.length A (Submodule.torsion A (V ⧸ H)) :=
  Module.length_le_of_surjective _ (torsion_factor_surjective π hπ H N h)

/-- The map induced by a linear injection on relation quotients. -/
def quotientMap (D : V →ₗ[A] V) (H : Submodule A V) :
    (V ⧸ H) →ₗ[A] (V ⧸ H.map D) :=
  H.mapQ (H.map D) D (fun _ hx => Submodule.mem_map.mpr ⟨_, hx, rfl⟩)

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem quotientMap_injective (D : V →ₗ[A] V) (hD : Function.Injective D)
    (H : Submodule A V) : Function.Injective (quotientMap D H) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨x, rfl⟩ := H.mkQ_surjective z
  have hx : D x ∈ H.map D := (Submodule.Quotient.mk_eq_zero _).mp hz
  obtain ⟨y, hy, he⟩ := hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hD he ▸ hy)

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- An injective ambient map retains quotient torsion and its length bound. -/
theorem torsion_length_le_map (D : V →ₗ[A] V) (hD : Function.Injective D)
    (H : Submodule A V) :
    Module.length A (Submodule.torsion A (V ⧸ H)) ≤
      Module.length A (Submodule.torsion A (V ⧸ H.map D)) := by
  apply Module.length_le_of_injective (TorsionComparison.map (quotientMap D H))
  intro x y hxy
  apply Subtype.ext
  exact quotientMap_injective D hD H (congrArg Subtype.val hxy)

/-- Multiplication by pi on the relation module, as an ambient submodule. -/
def scaled (π : A) (H : Submodule A V) : Submodule A V :=
  H.map (π • LinearMap.id)

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem scaled_le (π : A) (H : Submodule A V) : scaled π H ≤ H := by
  rintro _ ⟨x, hx, rfl⟩
  exact H.smul_mem π hx

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem le_saturation_scaled (π : A) (H : Submodule A V) : H ≤ saturation π (scaled π H) := by
  intro x hx
  refine ⟨1, ?_⟩
  rw [pow_one]
  change π • x ∈ H.map (π • (LinearMap.id : V →ₗ[A] V))
  exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

/-- The kernel of the torsion factor is generated by classes of relations. -/
def factorKernelMap (π : A) (hπ : Irreducible π) (H : Submodule A V) :
    H →ₗ[A] LinearMap.ker (TorsionComparison.map (Submodule.factor (scaled_le π H))) where
  toFun x := ⟨⟨(scaled π H).mkQ x, (mk_mem_torsion_iff π hπ _ _).mpr
    (le_saturation_scaled π H x.property)⟩,
    Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr x.property)⟩
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add _ _ _))
  map_smul' _ _ := Subtype.ext (Subtype.ext (map_smul _ _ _))

theorem factorKernelMap_surjective (π : A) (hπ : Irreducible π) (H : Submodule A V) :
    Function.Surjective (factorKernelMap π hπ H) := by
  intro z
  obtain ⟨x, hx⟩ := (scaled π H).mkQ_surjective (z.val.val)
  have hxH : x ∈ H := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have hz := congrArg Subtype.val z.property
    change Submodule.factor (scaled_le π H) z.val.val = 0 at hz
    rw [← hx] at hz
    exact hz
  refine ⟨⟨x, hxH⟩, Subtype.ext (Subtype.ext hx)⟩

theorem factorKernelMap_kernel (π : A) (hπ : Irreducible π) (H : Submodule A V) :
    LinearMap.ker (factorKernelMap π hπ H) = (scaled π H).comap H.subtype := by
  ext x
  change (factorKernelMap π hπ H x = 0) ↔ (x : V) ∈ scaled π H
  rw [Subtype.ext_iff, Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero _

/-- Exact length accounting for pi times a relation module, before computing its rank term. -/
theorem torsion_length_scaled (π : A) (hπ : Irreducible π) (H : Submodule A V) :
    Module.length A (Submodule.torsion A (V ⧸ scaled π H)) =
      Module.length A (H ⧸ (scaled π H).comap H.subtype) +
        Module.length A (Submodule.torsion A (V ⧸ H)) := by
  let f := TorsionComparison.map (Submodule.factor (scaled_le π H))
  have hlen := length_eq_quotient_kernel_add f
    (torsion_factor_surjective π hπ _ _ ⟨scaled_le π H, le_saturation_scaled π H⟩)
    (factorKernelMap π hπ H) (factorKernelMap_surjective π hπ H)
  rw [factorKernelMap_kernel] at hlen
  exact hlen

/-- The relation sandwich and an injective dual map give the full length comparison,
with the scalar reduction quotient retained as a module. -/
theorem torsion_length_bound_reduction (π : A) (hπ : Irreducible π)
    (D : V →ₗ[A] V) (hD : Function.Injective D) (H N : Submodule A V)
    (h : H ≤ N ∧ N ≤ saturation π H) :
    Module.length A (Submodule.torsion A (V ⧸ N)) +
      Module.length A (H.map D ⧸ (scaled π (H.map D)).comap (H.map D).subtype) ≤
        Module.length A (Submodule.torsion A (V ⧸ scaled π (H.map D))) := by
  rw [torsion_length_scaled π hπ, add_comm]
  exact add_le_add_right
    ((torsion_length_le_of_sandwich π hπ H N h).trans (torsion_length_le_map D hD H)) _

/-- A finite basis identifies reduction by pi with one residue quotient per basis vector. -/
def reductionMap {I : Type*} [Fintype I] (π : A) (b : Module.Basis I A V) :
    V →ₗ[A] (I → A ⧸ Ideal.span ({π} : Set A)) :=
  LinearMap.pi (fun i => (Ideal.span ({π} : Set A)).mkQ.comp
    ((LinearMap.proj i).comp b.equivFun.toLinearMap))

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem reductionMap_surjective {I : Type*} [Fintype I] (π : A) (b : Module.Basis I A V) :
    Function.Surjective (reductionMap π b) := by
  intro y
  choose x hx using fun i => (Ideal.span ({π} : Set A)).mkQ_surjective (y i)
  refine ⟨b.equivFun.symm x, ?_⟩
  ext i
  simpa only [reductionMap, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hx i

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem reductionMap_kernel {I : Type*} [Fintype I] (π : A) (b : Module.Basis I A V) :
    LinearMap.ker (reductionMap π b) = LinearMap.range (π • (LinearMap.id : V →ₗ[A] V)) := by
  ext x
  constructor
  · intro hx
    have hcoords : ∀ i, ∃ a : A, a * π = b.equivFun x i := by
      intro i
      have hz := congrFun (LinearMap.mem_ker.mp hx) i
      have hm : b.equivFun x i ∈ Ideal.span ({π} : Set A) :=
        (Submodule.Quotient.mk_eq_zero _).mp hz
      exact Submodule.mem_span_singleton.mp hm
    choose a ha using hcoords
    refine ⟨b.equivFun.symm a, b.equivFun.injective ?_⟩
    ext i
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, LinearEquiv.apply_symm_apply, mul_comm] using ha i
  · rintro ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext i
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine Submodule.mem_span_singleton.mpr ⟨b.equivFun y i, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      smul_eq_mul, mul_comm, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe]

/-- Each pi-reduced basis vector contributes length one, including an empty basis. -/
theorem reduction_length {I : Type*} [Fintype I] (π : A) (hπ : Irreducible π)
    (b : Module.Basis I A V) :
    Module.length A (V ⧸ LinearMap.range (π • (LinearMap.id : V →ₗ[A] V))) = Fintype.card I := by
  letI : (Ideal.span ({π} : Set A)).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  have hs : IsSimpleModule A (A ⧸ Ideal.span ({π} : Set A)) :=
    (isSimpleModule_iff_quot_maximal).mpr ⟨_, inferInstance, ⟨LinearEquiv.refl A _⟩⟩
  letI := hs
  have hlen := ((reductionMap π b).quotKerEquivOfSurjective
    (reductionMap_surjective π b)).length_eq
  rw [reductionMap_kernel, Module.length_pi_of_fintype] at hlen
  simpa only [Module.length_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] using hlen

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- The internal scalar reduction of a relation module. -/
theorem scaled_comap (π : A) (H : Submodule A V) :
    (scaled π H).comap H.subtype =
      LinearMap.range (π • (LinearMap.id : H →ₗ[A] H)) := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  · rintro ⟨y, hy⟩
    exact ⟨y.val, y.property, congrArg Subtype.val hy⟩

/-- A finite free relation module contributes exactly its rank to pi reduction. -/
theorem relation_reduction_length [Module.Free A V] [Module.Finite A V]
    (π : A) (hπ : Irreducible π) (H : Submodule A V) :
    Module.length A (H ⧸ (scaled π H).comap H.subtype) = Module.finrank A H := by
  let b := Module.Free.chooseBasis A H
  rw [scaled_comap, reduction_length π hπ b]
  exact congrArg Nat.cast (Module.finrank_eq_card_basis b).symm

/-- The abstract DVR bound for the entire relation sandwich, with no saturation certificate. -/
theorem torsion_length_bound [Module.Free A V] [Module.Finite A V]
    (π : A) (hπ : Irreducible π) (D : V →ₗ[A] V) (hD : Function.Injective D)
    (H N : Submodule A V) (h : H ≤ N ∧ N ≤ saturation π H) :
    Module.length A (Submodule.torsion A (V ⧸ N)) + Module.finrank A H ≤
      Module.length A (Submodule.torsion A (V ⧸ scaled π (H.map D))) := by
  have he : H ≃ₗ[A] H.map D := H.equivMapOfInjective D hD
  have hh := torsion_length_bound_reduction π hπ D hD H N h
  rw [relation_reduction_length π hπ, ← he.finrank_eq] at hh
  exact hh

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- The scalar product commutes with the ambient linear image. -/
theorem scaled_map (π : A) (D : V →ₗ[A] V) (H : Submodule A V) :
    scaled π (H.map D) = H.map (π • D) := by
  rw [scaled, ← Submodule.map_comp]
  congr 1

/-- Rank zero contributes no relations; this boundary does not require a nonempty family. -/
theorem rank_zero_eq_bot [Module.Free A V] [Module.Finite A V]
    (H : Submodule A V) (hH : Module.finrank A H = 0) : H = ⊥ := by
  haveI : Subsingleton H := (Module.finrank_eq_zero_iff_of_free A H).mp hH
  apply eq_bot_iff.mpr
  intro x hx
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 0)

omit [IsDiscreteValuationRing A] in
/-- The zero relation quotient has no torsion because the ambient module is free. -/
theorem torsion_length_bot [Module.Free A V] :
    Module.length A (Submodule.torsion A (V ⧸ (⊥ : Submodule A V))) = 0 := by
  have he := IdentityRelationQuotient.torsion_length_eq ((⊥ : Submodule A V).quotEquivOfEqBot rfl :
    (V ⧸ (⊥ : Submodule A V)) ≃ₗ[A] V)
  rw [he, Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance, Module.length_bot]

/-- A positive finite old torsion length forces positive relation rank and strict decrease. -/
theorem torsion_length_strict [Module.Free A V] [Module.Finite A V]
    (π : A) (hπ : Irreducible π) (D : V →ₗ[A] V) (hD : Function.Injective D)
    (H N : Submodule A V) (h : H ≤ N ∧ N ≤ saturation π H)
    (hp : 0 < Module.length A (Submodule.torsion A (V ⧸ scaled π (H.map D))))
    (hf : Module.length A (Submodule.torsion A (V ⧸ scaled π (H.map D))) ≠ ⊤) :
    0 < Module.finrank A H ∧
      Module.length A (Submodule.torsion A (V ⧸ N)) <
        Module.length A (Submodule.torsion A (V ⧸ scaled π (H.map D))) := by
  have hr : 0 < Module.finrank A H := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hb := rank_zero_eq_bot H hz
    rw [hb, Submodule.map_bot, scaled, Submodule.map_bot, torsion_length_bot] at hp
    exact (lt_irrefl _ hp)
  have hb := torsion_length_bound π hπ D hD H N h
  have hn : Module.length A (Submodule.torsion A (V ⧸ N)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hf
    exact le_trans le_self_add hb
  refine ⟨hr, lt_of_lt_of_le ?_ hb⟩
  have hz : (0 : ℕ∞) < (Module.finrank A H : ℕ∞) := by exact_mod_cast hr
  simpa only [add_zero] using (ENat.add_lt_add_iff_left hn).mpr hz

end LocalDensityMass.PiRelationModule

namespace LocalDensityMass.IdentityRelationQuotient
open AffineEtaleReduction
universe u
variable {A E T : Type u} [CommRing A] [CommRing E] [Algebra A E]
  [AddCommGroup T] [Module A T]

/-- Equal augmentations transport all quotient classes without a new kernel premise. -/
theorem conclusion_point {Z : Type*} (ε η : E →ₐ[A] A) (h : ε = η)
    (f : IdentityDifferential.Module E η →ₗ[A] T) (X : Set Z) (x : Z → E)
    (hC : Conclusion f X (fun z => IdentityDifferential.d E η (x z))) :
    Conclusion (f.comp (IdentityDifferential.pointEquiv ε η h).toLinearMap) X
      (fun z => IdentityDifferential.d E ε (x z)) := by
  cases h
  simpa only [IdentityDifferential.pointEquiv, LinearEquiv.refl_toLinearMap,
    LinearMap.comp_id] using hC

/-- A finite family reindexes the entire old kernel quotient, retaining every class. -/
theorem conclusion_range {M Z K : Type*} [AddCommGroup M] [Module A M]
    (f : M →ₗ[A] T) (z : K → Z) (v : Z → M) (h : Conclusion f (Set.range z) v) :
    Conclusion f Set.univ (fun i => v (z i)) := by
  dsimp only [Conclusion] at h ⊢
  intro I b
  have hh := h I b
  rw [← Set.range_comp' (fun w => b.repr (v w)) z] at hh
  rw [Set.image_univ]
  exact hh

/-- The first-isomorphism conclusion retains its target torsion length in any basis. -/
theorem length_of_conclusion {M Z : Type*} {I : Type} [AddCommGroup M] [Module A M]
    (f : M →ₗ[A] T) (X : Set Z) (v : Z → M) (h : Conclusion f X v)
    (b : Module.Basis I A M) :
    Module.length A (Submodule.torsion A ((I →₀ A) ⧸
      Submodule.span A ((fun z => b.repr (v z)) '' X))) =
      Module.length A (Submodule.torsion A T) := by
  obtain ⟨_, _, hl⟩ := h I b
  exact hl

end LocalDensityMass.IdentityRelationQuotient

namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
attribute [local instance] Classical.propDecidable
universe u
variable {A E S R : Type u} [CommRing A] [CommRing E] [CommRing S] [CommRing R]
  [Algebra A E] [Algebra A S] [Algebra A R] [IsDomain A] [IsDiscreteValuationRing A]
variable {ι ρ σ : Type} [Fintype ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
  (c : (σ ⊕ ρ) ↪ (σ ⊕ ι))
  (ε : AffineDilatation.Presentation A E π g →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (presentation P.toPresentation π g).val
    (bareMinor (presentation P.toPresentation π g) c))))
  (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)
  (coeff : R →ₐ[A] S) {K : Type*} (y : K → R) (x : K → E)
variable {Told Tnew : Type u} [AddCommGroup Told] [Module A Told]
  [AddCommGroup Tnew] [Module A Tnew]

/-- The rank bound and its strict positive-defect consequence at the same bases. -/
def RelationLengthConclusion : Prop :=
  let η := CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c ε hε e
  ∃ hc : ∀ r, ∃ z, c r = Sum.inr z,
    let b := blockBasis P π g c hc ε hε e
    let H := Submodule.span A (Set.range (fun i => b.repr (IdentityDifferential.d _ η (coeff (y i)))))
    Module.length A (Submodule.torsion A Tnew) + Module.finrank A H ≤
      Module.length A (Submodule.torsion A Told) ∧
    (0 < Module.length A (Submodule.torsion A Told) →
      Module.length A (Submodule.torsion A Told) ≠ ⊤ →
      0 < Module.finrank A H ∧ Module.length A (Submodule.torsion A Tnew) <
        Module.length A (Submodule.torsion A Told))

/-- Quotient equivalences and the proved sandwich derive the length bound;
no length or saturation certificate is supplied. -/
theorem relationLengthConclusion (hπ : Irreducible π)
    (hold : IdentityDifferential.Module E (oldCounit π g ε) →ₗ[A] Told)
    (hnew : IdentityDifferential.Module S
      (CompleteJacobianChart.transportedCounit _ c ε hε e) →ₗ[A] Tnew)
    (h : RelationSandwichConclusion P π g c ε hε e coeff y x)
    (hqold : IdentityRelationQuotient.Conclusion hold Set.univ
      (fun i => IdentityDifferential.d E (oldCounit π g ε) (x i)))
    (hqnew : IdentityRelationQuotient.Conclusion hnew
      {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range y)}
      (fun z => IdentityDifferential.d S
        (CompleteJacobianChart.transportedCounit _ c ε hε e) (coeff z))) :
    RelationLengthConclusion (Told := Told) (Tnew := Tnew) P π g c ε hε e coeff y := by
  obtain ⟨hc, hH, hN, hR, hD⟩ := h
  let b := blockBasis P π g c hc ε hε e
  let bold := oldBasis P π g c hc ε hε
  let H := Submodule.span A (Set.range (fun i => b.repr
    (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e) (coeff (y i)))))
  let N := Submodule.span A ((fun z => b.repr
    (IdentityDifferential.d S (CompleteJacobianChart.transportedCounit _ c ε hε e) (coeff z))) ''
    {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range y)})
  obtain ⟨_, _, hlold⟩ := hqold _ bold
  obtain ⟨_, _, hlnew⟩ := hqnew _ b
  rw [Set.image_univ] at hlold
  rw [hR, ← PiRelationModule.scaled_map] at hlold
  have hb := PiRelationModule.torsion_length_bound π hπ _ hD H N ⟨hH, hN⟩
  rw [hlold, hlnew] at hb
  refine ⟨hc, hb, ?_⟩
  intro hp hf
  have hs := PiRelationModule.torsion_length_strict π hπ _ hD H N ⟨hH, hN⟩
    (hlold.symm ▸ hp) (hlold.symm ▸ hf)
  rw [hlold, hlnew] at hs
  exact hs

/-- A proved equality with the augmentation keeps the quotient comparison
inside the small generic presentation, before specializing nested localizations. -/
theorem relationLengthConclusion_atPoint (hπ : Irreducible π)
    (ηold : E →ₐ[A] A) (hη : oldCounit π g ε = ηold)
    (hold : IdentityDifferential.Module E ηold →ₗ[A] Told)
    (hnew : IdentityDifferential.Module S
      (CompleteJacobianChart.transportedCounit _ c ε hε e) →ₗ[A] Tnew)
    (h : RelationSandwichConclusion P π g c ε hε e coeff y x)
    (hqold : IdentityRelationQuotient.Conclusion hold Set.univ
      (fun i => IdentityDifferential.d E ηold (x i)))
    (hqnew : IdentityRelationQuotient.Conclusion hnew
      {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range y)}
      (fun z => IdentityDifferential.d S
        (CompleteJacobianChart.transportedCounit _ c ε hε e) (coeff z))) :
    RelationLengthConclusion (Told := Told) (Tnew := Tnew) P π g c ε hε e coeff y :=
  relationLengthConclusion P π g c ε hε e coeff y x hπ _ hnew h
    (IdentityRelationQuotient.conclusion_point _ _ hη hold Set.univ x hqold) hqnew

end LocalDensityMass.LiteralDividedPresentation
