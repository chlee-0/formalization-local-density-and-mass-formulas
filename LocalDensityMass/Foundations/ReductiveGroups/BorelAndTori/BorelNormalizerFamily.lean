import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelConjugacy
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelTorusComparison
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.NilpotentBorelSolvability
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Finite

/-! # The family of Borels containing the same split maximal torus

The rational normalizer permutes the whole Borel ideals containing the torus.
In characteristic two the placed torus-conjugacy theorem gives transitivity.
The normalizer's finite character image controls the orbit, since its kernel
lies in the whole centralizer and hence in the reference Borel.
-/

noncomputable section

open CategoryTheory WithConv TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelNormalizerFamily

universe u

section FiniteImage

/-- A function constant on the fibers of a map with finite range has finite range. -/
theorem finite_range_of_constant_on_fibers {A C D : Type*} (p : A → C) (f : A → D)
    (hp : (Set.range p).Finite) (hf : ∀ a b, p a = p b → f a = f b) :
    (Set.range f).Finite := by
  classical
  let _ : Finite (Set.range p) := hp.to_subtype
  let F : Set.range p → D := fun c => f c.property.choose
  refine (Set.finite_range F).subset ?_
  rintro _ ⟨a, rfl⟩
  let c : Set.range p := ⟨p a, ⟨a, rfl⟩⟩
  exact ⟨c, hf _ a c.property.choose_spec⟩

/-- Kernel elements fixing a point make its orbit factor through the finite image. -/
theorem finite_range_smul_of_ker_fixes {N C D : Type*} [Group N] [Group C] [MulAction N D]
    (p : N →* C) (d : D) (hp : (Set.range p).Finite)
    (hfix : ∀ n : N, p n = 1 → n • d = d) :
    (Set.range fun n : N => n • d).Finite := by
  refine finite_range_of_constant_on_fibers p _ hp ?_
  intro a b hab
  have hker : p (a⁻¹ * b) = 1 := by
    rw [map_mul, map_inv, hab, inv_mul_cancel]
  have h := congrArg (fun e : D => a • e) (hfix _ hker)
  simpa only [smul_smul, mul_inv_cancel_left] using h.symm

/-- The image in a coset space is finite when the character kernel maps into the subgroup. -/
theorem finite_range_coset_of_ker_mem {N C P : Type*} [Group N] [Group C] [Group P]
    (p : N →* C) (i : N →* P) (S : Subgroup P) (hp : (Set.range p).Finite)
    (hker : ∀ n : N, p n = 1 → i n ∈ S) :
    (Set.range fun n : N => (QuotientGroup.mk (i n) : P ⧸ S)).Finite := by
  refine finite_range_of_constant_on_fibers p _ hp ?_
  intro a b hab
  have h : p (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
  apply QuotientGroup.eq.mpr
  simpa only [map_mul, map_inv] using hker _ h

end FiniteImage

section WholeSubgroup

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [_root_.HopfAlgebra k H]

/-- A rational point of a closed subgroup fixes its whole defining ideal by conjugation.
The proof uses the quotient map and works for a nonreduced subgroup. -/
theorem conjugate_eq_of_mem_own_points (I : HopfIdeal k H) (g : WithConv (H →ₐ[k] k))
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) I
      (CommAlgCat.of k k)) :
    I.conjugate g = I := by
  let H₀ := _root_.CommHopfAlgCat.of k H
  let q := (_root_.CommHopfAlgCat.mkQuotient H₀ I).hom
  obtain ⟨t, ht⟩ := hg
  change CommHopfAlgCat.quotientPointsHom H₀ I (CommAlgCat.of k k) t = g at ht
  have hg' : BialgHom.mapDomain q t = g := by
    rw [BialgHom.mapDomain_apply, ← ht, CommHopfAlgCat.quotientPointsHom_apply] <;> rfl
  apply HopfIdeal.ext
  intro x
  rw [HopfIdeal.mem_conjugate,
    ← _root_.CommHopfAlgCat.mkQuotient_eq_zero_iff H₀ I (HopfAlgebra.pointConjugationAlgHom g x),
    ← _root_.CommHopfAlgCat.mkQuotient_eq_zero_iff H₀ I x]
  change q (HopfAlgebra.pointConjugationAlgHom g x) = 0 ↔ q x = 0
  have h := AlgHom.congr_fun (comp_pointConjugationAlgHom_mapDomain q t) x
  rw [hg'] at h
  change q (HopfAlgebra.pointConjugationAlgHom g x) =
    HopfAlgebra.pointConjugationAlgHom t (q x) at h
  rw [h]
  constructor
  · intro hx
    have hinj : Function.Injective (HopfAlgebra.pointConjugationAlgHom t) := by
      rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
      exact (HopfAlgebra.pointConjugationBialgEquiv t).injective
    exact hinj (by simpa only [map_zero] using hx)
  · intro hx
    rw [hx, map_zero]

end WholeSubgroup

section Normalizer

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {X : Type u} [CommGroup X]
  (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)

local notation "T" => HopfIdeal.kerOfSurjective π hπ
local notation "N" => BialgHom.normalizerPoints π hπ
local notation "χ" => BialgHom.normalizerCharacterHom π hπ
local notation "Points" => WithConv (G →ₐ[k] k)
local notation "Bpts" B:max => CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k)

/-- In ideal order the Borel ideal is below the torus ideal. -/
abbrev borelsContaining (I : HopfIdeal k G) : Set (HopfIdeal k G) :=
  {B | HopfIdeal.IsBorelOverAlgClosed k G B ∧ B ≤ I}

/-- A normalizing point permutes the family with the torus fixed. -/
theorem conjugate_mem_borelsContaining_iff (g : N) (B : HopfIdeal k G) :
    B.conjugate (g : WithConv (G →ₐ[k] k)) ∈ borelsContaining G T ↔
      B ∈ borelsContaining G T := by
  have ht := (BialgHom.mem_normalizerPoints π hπ _).mp g.property
  change (HopfIdeal.IsBorelOverAlgClosed k G (B.conjugate (g : WithConv (G →ₐ[k] k))) ∧
    B.conjugate (g : WithConv (G →ₐ[k] k)) ≤ T) ↔
      HopfIdeal.IsBorelOverAlgClosed k G B ∧ B ≤ T
  have hle : B.conjugate g.val ≤ T ↔ B ≤ T := by
    calc
      B.conjugate g.val ≤ T ↔ B.conjugate g.val ≤ HopfIdeal.conjugate T g.val := by rw [ht]
      _ ↔ B ≤ T := HopfIdeal.conjugate_le_conjugate_iff B T g.val
  exact and_congr (HopfIdeal.isBorelOverAlgClosed_conjugate_iff B g.val) hle

/-- The character kernel annihilates the defining ideal of the whole centralizer. -/
theorem centralizer_le_ker_of_character_eq_one (g : N) (hg : χ g = 1) :
    (BialgHom.centralizerHopfIdeal π).toIdeal ≤ RingHom.ker g.val.ofConv := by
  have hi : χ g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
  have h := (BialgHom.normalizerCharacterHom_eq_one_iff π hπ g⁻¹).mp hi
  apply (BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq π g.val).mpr
  simpa only [Subgroup.coe_inv, inv_inv] using h

/-- A character-kernel point lies in the rational points of any subgroup containing
the whole centralizer. -/
theorem mem_points_of_character_eq_one (B : HopfIdeal k G)
    (hB : B ≤ BialgHom.centralizerHopfIdeal π) (g : N) (hg : χ g = 1) :
    g.val ∈ Bpts B := by
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr ?_
  intro x hx
  exact RingHom.mem_ker.mp
    (centralizer_le_ker_of_character_eq_one G π hπ g hg
      (HopfIdeal.mem_toIdeal.mpr (hB hx)))

/-- A character-kernel point fixes the whole defining ideal of such a subgroup. -/
theorem conjugate_eq_of_character_eq_one (B : HopfIdeal k G)
    (hB : B ≤ BialgHom.centralizerHopfIdeal π) (g : N) (hg : χ g = 1) :
    B.conjugate g.val = B :=
  conjugate_eq_of_mem_own_points B g.val (mem_points_of_character_eq_one G π hπ B hB g hg)

/-- The orbit of a whole subgroup containing the centralizer has finite range. -/
theorem finite_range_normalizer_conjugate (B : HopfIdeal k G)
    (hB : B ≤ BialgHom.centralizerHopfIdeal π) :
    (Set.range fun g : N => B.conjugate g.val).Finite := by
  change (Set.range fun g : N => g • B).Finite
  exact finite_range_smul_of_ker_fixes χ B
    (BialgHom.finite_range_normalizerCharacterHom π hπ)
    (conjugate_eq_of_character_eq_one G π hπ B hB)

section CharTwo

variable [CharP k 2]

/-- Right multiplication by a point of the Borel puts a representative into
the rational normalizer. In particular the coset has a normalizer representative. -/
theorem exists_right_adjustment_mem_normalizer
    (hT : HopfIdeal.IsMaximalTorus k G.obj T) (B : HopfIdeal k G)
    (hB : B ∈ borelsContaining G T) (g : Points) (hg : B.conjugate g ≤ T) :
    ∃ c : Points, c ∈ Bpts B ∧ g * c ∈ N := by
  have hTg : B ≤ HopfIdeal.conjugate T g⁻¹ := by
    simpa only [HopfIdeal.conjugate_inv_conjugate] using HopfIdeal.conjugate_mono g⁻¹ hg
  obtain ⟨c, hc, hcT⟩ := BorelTorusComparison.hI2_of_charTwo G B T (HopfIdeal.conjugate T g⁻¹)
    hB.1 hT (HopfIdeal.IsMaximalTorus.conjugate hT g⁻¹) hB.2 hTg
  refine ⟨c, hc, ?_⟩
  rw [BialgHom.mem_normalizerPoints, HopfIdeal.conjugate_mul, hcT,
    HopfIdeal.conjugate_conjugate_inv]

/-- Two Borels containing the same maximal torus are conjugate by a rational normalizer point. -/
theorem exists_normalizer_conjugate_eq
    (hT : HopfIdeal.IsMaximalTorus k G.obj T) {B C : HopfIdeal k G}
    (hB : B ∈ borelsContaining G T) (hC : C ∈ borelsContaining G T) :
    ∃ g : N, B.conjugate g.val = C := by
  obtain ⟨g, hg⟩ := isBorelOverAlgClosed_exists_conjugate_eq hB.1 hC.1
  obtain ⟨c, hc, hn⟩ := exists_right_adjustment_mem_normalizer G π hπ hT B hB g (hg.symm ▸ hC.2)
  refine ⟨⟨g * c, hn⟩, ?_⟩
  change B.conjugate (g * c) = C
  rwa [HopfIdeal.conjugate_mul, conjugate_eq_of_mem_own_points B c hc]

/-- The range of normalizer conjugation of a reference Borel is the full family. -/
theorem range_normalizer_conjugate_eq_borelsContaining
    (hT : HopfIdeal.IsMaximalTorus k G.obj T) (B : HopfIdeal k G)
    (hB : B ∈ borelsContaining G T) :
    Set.range (fun g : N => B.conjugate g.val) = borelsContaining G T := by
  ext C
  constructor
  · rintro ⟨g, rfl⟩
    exact (conjugate_mem_borelsContaining_iff G π hπ g B).mpr hB
  · exact exists_normalizer_conjugate_eq G π hπ hT hB

/-- The family is finite for the smooth connected group of the characteristic-two program.
The reference Borel is chosen by the maximal-torus existence theorem. -/
theorem finite_borelsContaining_maximalTorus [Algebra.Smooth k G]
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T) :
    (borelsContaining G T).Finite := by
  obtain ⟨B, hBT, hB⟩ := HopfIdeal.IsMaximalTorus.exists_isBorelOverAlgClosed_le (H := G) hT
  have hBC := NilpotentBorelSolvability.centralizer_le_of_isBorel G π hπ hG hT hB hBT
  rw [← range_normalizer_conjugate_eq_borelsContaining G π hπ hT B ⟨hB, hBT⟩]
  exact finite_range_normalizer_conjugate G π hπ B hBC

/-- The entire coset family for which the conjugate Borel contains the torus is
the image of the rational normalizer. This keeps cosets distinct even if they have
the same conjugate Borel ideal. -/
theorem range_normalizer_cosets_eq
    (hT : HopfIdeal.IsMaximalTorus k G.obj T) (B : HopfIdeal k G)
    (hB : B ∈ borelsContaining G T) :
    Set.range (fun n : N => (QuotientGroup.mk n.val : Points ⧸ Bpts B)) =
      {q | ∃ g : Points, QuotientGroup.mk g = q ∧ B.conjugate g ≤ T} := by
  ext q
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n.val, rfl, ((conjugate_mem_borelsContaining_iff G π hπ n B).mpr hB).2⟩
  · rintro ⟨g, rfl, hg⟩
    obtain ⟨c, hc, hn⟩ := exists_right_adjustment_mem_normalizer G π hπ hT B hB g hg
    refine ⟨⟨g * c, hn⟩, QuotientGroup.eq.mpr ?_⟩
    simpa [mul_assoc] using (Bpts B).inv_mem hc

/-- The rational cosets representing Borels containing the torus form a finite set. -/
theorem finite_cosets_borelsContaining [Algebra.Smooth k G]
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T) (B : HopfIdeal k G)
    (hB : B ∈ borelsContaining G T) :
    ({q : Points ⧸ Bpts B | ∃ g : Points, QuotientGroup.mk g = q ∧
      B.conjugate g ≤ T}).Finite := by
  have hBC := NilpotentBorelSolvability.centralizer_le_of_isBorel G π hπ hG hT hB.1 hB.2
  rw [← range_normalizer_cosets_eq G π hπ hT B hB]
  exact finite_range_coset_of_ker_mem χ (Subgroup.subtype N) (Bpts B)
    (BialgHom.finite_range_normalizerCharacterHom π hπ)
    (mem_points_of_character_eq_one G π hπ B hBC)

end CharTwo
end Normalizer

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelNormalizerFamily
