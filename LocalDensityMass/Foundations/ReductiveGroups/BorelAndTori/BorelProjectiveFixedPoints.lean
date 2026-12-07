import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelProjectiveModel
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelNormalizerFamily
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Homogeneous
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-! # Rational torus-fixed points of the retained Borel orbit

The comparison uses closed points of the orbit scheme and its translation automorphisms. The whole Borel governs the fibers.
Point separation is used on the torus quotient to recover whole containment.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace WithConv TauCeti TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelProjectiveFixedPoints

universe u

section Quotients

/-- A surjection with the fibers of a coset quotient induces the coset equivalence. -/
def cosetEquivOfFiber {P D : Type*} [Group P] (S : Subgroup P) (f : P → D)
    (hsurj : Function.Surjective f)
    (hf : ∀ g h : P, f g = f h ↔ (QuotientGroup.mk g : P ⧸ S) = QuotientGroup.mk h) :
    (P ⧸ S) ≃ D := by
  let q : P ⧸ S → D := Quotient.lift f fun g h hrel ↦ (hf g h).mpr (Quotient.sound hrel)
  refine Equiv.ofBijective q ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro g h he
    exact (hf g h).mp he
  · intro y
    obtain ⟨g, rfl⟩ := hsurj y
    exact ⟨QuotientGroup.mk g, rfl⟩

theorem cosetEquivOfFiber_apply {P D : Type*} [Group P] (S : Subgroup P) (f : P → D)
    (hsurj : Function.Surjective f)
    (hf : ∀ g h : P, f g = f h ↔ (QuotientGroup.mk g : P ⧸ S) = QuotientGroup.mk h)
    (g : P) : cosetEquivOfFiber S f hsurj hf (QuotientGroup.mk g) = f g := rfl

/-- A left translate preserves a coset exactly when the conjugate point is in the subgroup. -/
theorem coset_mul_eq_iff {P : Type*} [Group P] (S : Subgroup P) (g t : P) :
    (QuotientGroup.mk g : P ⧸ S) = QuotientGroup.mk (t * g) ↔ g⁻¹ * t * g ∈ S := by
  rw [QuotientGroup.eq, mul_assoc]

end Quotients

section Orbit

variable {k : Type u} [Field k] [IsAlgClosed k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {M : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k G M]
  (m : M) (hm : Module.IsUnimodular k m)

local notation "Points" => WithConv (G →ₐ[k] k)
local notation "Y" => projectiveOrbitScheme (H := G) m hm
local notation "pts" I:max => CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k k)

/-- The rational point of the orbit defined by the given group point. -/
def orbitPoint (g : Points) : Y :=
  toProjectiveOrbit (H := G) m hm (AlgHom.kernelPoint g.ofConv)

/-- Translation of a rational image uses left multiplication of its representative. -/
theorem translate_orbitPoint (t g : Points) :
    (projectiveOrbitTranslation (H := G) m hm t).hom (orbitPoint G m hm g) =
      orbitPoint G m hm (t * g) :=
  projectiveOrbitTranslation_toProjectiveOrbit_kernelPoint m hm t g

theorem range_orbitPoint : Set.range (orbitPoint G m hm) = closedPoints Y :=
  range_toProjectiveOrbit_kernelPoint_eq_closedPoints m hm

/-- The section and its underlying point have the same whole-Borel coset fibers. -/
theorem orbitPoint_eq_iff (B : HopfIdeal k G) (hB : (k ∙ m).stabilizerHopfIdeal G = B)
    (g h : Points) :
    orbitPoint G m hm g = orbitPoint G m hm h ↔
      (QuotientGroup.mk g : Points ⧸ pts B) = QuotientGroup.mk h := by
  let s (a : Points) : Spec (.of k) ⟶ Y :=
    Spec.map (CommRingCat.ofHom a.ofConv.toRingHom) ≫ toProjectiveOrbit (H := G) m hm
  have hbase (a : Points) : s a ≫ projectiveOrbitToSpec (H := G) m hm = 𝟙 _ := by
    dsimp only [s]
    rw [Category.assoc, toProjectiveOrbit_projectiveOrbitToSpec, ← Spec.map_comp]
    have ha : CommRingCat.ofHom (algebraMap k G) ≫ CommRingCat.ofHom a.ofConv.toRingHom =
        𝟙 (CommRingCat.of k) := by
      ext c
      exact a.ofConv.commutes c
    rw [ha, Spec.map_id]
  have hpoint (a : Points) : s a (IsLocalRing.closedPoint k) = orbitPoint G m hm a := by
    change toProjectiveOrbit (H := G) m hm
      ((Spec.map (CommRingCat.ofHom a.ofConv.toRingHom)) (IsLocalRing.closedPoint k)) = _
    rw [orbitPoint, AlgHom.kernelPoint]
    exact congrArg (fun x : PrimeSpectrum k =>
      toProjectiveOrbit (H := G) m hm (PrimeSpectrum.comap a.ofConv.toRingHom x))
      (@Subsingleton.elim (PrimeSpectrum k) inferInstance _ _)
  rw [← BorelProjectiveModel.borel_orbit_fiber_iff G B m hm hB (CommAlgCat.of k k) g h]
  change orbitPoint G m hm g = orbitPoint G m hm h ↔ s g = s h
  constructor
  · intro he
    exact AlgebraicGeometry.ext_of_apply_closedPoint_eq
      (projectiveOrbitToSpec (H := G) m hm) (hbase g) (hbase h) (by simpa only [hpoint] using he)
  · intro he
    rw [← hpoint g, ← hpoint h, he]

/-- The coset space is in bijection with the closed points of the retained orbit. -/
def orbitCosetEquiv (B : HopfIdeal k G) (hB : (k ∙ m).stabilizerHopfIdeal G = B) :
    (Points ⧸ pts B) ≃ closedPoints Y := by
  let f (g : Points) : closedPoints Y :=
    ⟨orbitPoint G m hm g, by rw [← range_orbitPoint G m hm]; exact ⟨g, rfl⟩⟩
  refine cosetEquivOfFiber (pts B) f ?_ fun g h ↦ ?_
  · intro x
    let x₀ : Y := x.val
    have hx : x₀ ∈ Set.range (orbitPoint G m hm) :=
      (Set.ext_iff.mp (range_orbitPoint G m hm) x₀).mpr x.property
    obtain ⟨g, hg⟩ := hx
    exact ⟨g, Subtype.ext hg⟩
  · exact Subtype.ext_iff.trans (orbitPoint_eq_iff G m hm B hB g h)

theorem orbitCosetEquiv_apply (B : HopfIdeal k G) (hB : (k ∙ m).stabilizerHopfIdeal G = B)
    (g : Points) :
    (orbitCosetEquiv G m hm B hB (QuotientGroup.mk g)).val = orbitPoint G m hm g := rfl

/-- The closed points fixed by every rational point of the given closed subgroup. -/
def fixedClosedPoints (T : HopfIdeal k G) : Set (closedPoints Y) :=
  {x | ∀ t : pts T, (projectiveOrbitTranslation (H := G) m hm t.val).hom x.val = x.val}

private theorem mapValue_ofId_self (g : Points) :
    AlgHom.mapValue (H := G) (Algebra.ofId k (CommAlgCat.of k k)) g = g := by
  apply ofConv_injective
  rw [AlgHom.mapValue_apply, ofConv_toConv]
  exact AlgHom.ext fun _ ↦ rfl

/-- The whole orbit stabilizer conjugates with the representative. -/
theorem translate_orbitPoint_eq_iff (B : HopfIdeal k G)
    (hB : (k ∙ m).stabilizerHopfIdeal G = B) (t g : Points) :
    (projectiveOrbitTranslation (H := G) m hm t).hom (orbitPoint G m hm g) =
      orbitPoint G m hm g ↔ t ∈ pts (B.conjugate g) := by
  rw [translate_orbitPoint, eq_comm, orbitPoint_eq_iff G m hm B hB, coset_mul_eq_iff]
  have hc := CommHopfAlgCat.pointConjugation_mem_conjugate_iff B g (CommAlgCat.of k k)
    (g⁻¹ * t * g)
  rw [mapValue_ofId_self G, show g * (g⁻¹ * t * g) * g⁻¹ = t by simp [mul_assoc]] at hc
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hc ⊢
  exact hc.symm

/-- Point separation on the reduced subgroup recovers the whole ideal inclusion. -/
theorem orbitCosetEquiv_mem_fixedClosedPoints_iff (B T : HopfIdeal k G)
    (hB : (k ∙ m).stabilizerHopfIdeal G = B) [IsReduced (CommHopfAlgCat.quotient G.obj T)]
    (g : Points) :
    orbitCosetEquiv G m hm B hB (QuotientGroup.mk g) ∈ fixedClosedPoints G m hm T ↔
      B.conjugate g ≤ T := by
  change (∀ t : pts T, (projectiveOrbitTranslation (H := G) m hm t.val).hom
    (orbitCosetEquiv G m hm B hB (QuotientGroup.mk g)).val =
      (orbitCosetEquiv G m hm B hB (QuotientGroup.mk g)).val) ↔ _
  have horbit := orbitCosetEquiv_apply G m hm B hB g
  constructor
  · intro h
    apply HopfIdeal.le_of_quotientPointsSubgroup_le (K := k) (H := G.obj)
    intro t ht
    have he := h ⟨t, ht⟩
    rw [horbit] at he
    exact (translate_orbitPoint_eq_iff G m hm B hB t g).mp he
  · intro h t
    rw [horbit]
    exact (translate_orbitPoint_eq_iff G m hm B hB t.val g).mpr
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj h (CommAlgCat.of k k) t.property)

end Orbit

section Torus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) {X : Type u} [CommGroup X]
  (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
  {M : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k G M]
  (m : M) (hm : Module.IsUnimodular k m)

local notation "T" => HopfIdeal.kerOfSurjective π hπ
local notation "N" => BialgHom.normalizerPoints π hπ
local notation "Points" => WithConv (G →ₐ[k] k)
local notation "Y" => projectiveOrbitScheme (H := G) m hm
local notation "pts" I:max => CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k k)

private theorem torusQuotient_isReduced (hT : HopfIdeal.IsMaximalTorus k G.obj T) :
    IsReduced (CommHopfAlgCat.quotient G.obj T) := by
  have ht := ((HopfIdeal.isMaximalTorus_iff k G.obj T).mp hT).1
  exact (geometricallyReducedCommHopfAlgProperty_iff_isReduced_of_isAlgClosed
    k (CommHopfAlgCat.quotient G.obj T)).mp ht.geometricallyReduced

/-- The fixed closed points correspond exactly to the cosets whose conjugate contains the torus. -/
theorem image_orbitCosetEquiv_eq_fixedClosedPoints
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : (k ∙ m).stabilizerHopfIdeal G = B) :
    orbitCosetEquiv G m hm B hB ''
      {q : Points ⧸ pts B | ∃ g : Points, QuotientGroup.mk g = q ∧ B.conjugate g ≤ T} =
        fixedClosedPoints G m hm T := by
  letI := torusQuotient_isReduced G π hπ hT
  ext x
  constructor
  · rintro ⟨q, ⟨g, rfl, hg⟩, rfl⟩
    exact (orbitCosetEquiv_mem_fixedClosedPoints_iff G m hm B T hB g).mpr hg
  · intro hx
    obtain ⟨q, rfl⟩ := (orbitCosetEquiv G m hm B hB).surjective x
    revert hx
    refine Quotient.inductionOn q ?_
    intro g hg
    exact ⟨QuotientGroup.mk g,
      ⟨g, rfl, (orbitCosetEquiv_mem_fixedClosedPoints_iff G m hm B T hB g).mp hg⟩, rfl⟩

/-- The fixed closed points form a finite set. -/
theorem finite_fixedClosedPoints [Algebra.Smooth k G]
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : (k ∙ m).stabilizerHopfIdeal G = B)
    (hBT : B ∈ BorelNormalizerFamily.borelsContaining G T) :
    (fixedClosedPoints G m hm T).Finite := by
  rw [← image_orbitCosetEquiv_eq_fixedClosedPoints G π hπ m hm hT B hB]
  exact (BorelNormalizerFamily.finite_cosets_borelsContaining G π hπ hG hT B hBT).image _

/-- Every fixed closed point is a normalizer translate of the identity image. -/
theorem exists_normalizer_translate_of_mem_fixedClosedPoints
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : (k ∙ m).stabilizerHopfIdeal G = B)
    (hBT : B ∈ BorelNormalizerFamily.borelsContaining G T)
    {x : closedPoints Y} (hx : x ∈ fixedClosedPoints G m hm T) :
    ∃ n : N, (projectiveOrbitTranslation (H := G) m hm n.val).hom (orbitPoint G m hm 1) =
      x.val := by
  rw [← image_orbitCosetEquiv_eq_fixedClosedPoints G π hπ m hm hT B hB,
    ← BorelNormalizerFamily.range_normalizer_cosets_eq G π hπ hT B hBT] at hx
  obtain ⟨q, ⟨n, rfl⟩, rfl⟩ := hx
  refine ⟨n, ?_⟩
  rw [translate_orbitPoint, mul_one, orbitCosetEquiv_apply]

end Torus

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelProjectiveFixedPoints
