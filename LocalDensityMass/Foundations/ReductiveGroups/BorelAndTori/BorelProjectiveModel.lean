import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Unimodular
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.LineFibers
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Fibers
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Scheme

/-! # The retained Borel line and its actual homogeneous orbit

Chevalley's exterior-line construction gives a generator that retains both the whole
stabilizer ideal and the all-algebra coset criterion for the SAME orbit map.
The actual orbit scheme and its identity base point therefore refer to the
given Borel, including on nonreduced value algebras. See Milne 17.56 for the
projective homogeneous space of a Borel subgroup.

Uses the public API of TauCeti for the Chevalley line, through
`TauCeti.HopfIdeal.exists_finite_subcomodule_exteriorPower_line_stabilizer`, and for orbit fibers.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry WithConv TauCeti TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelProjectiveModel

universe u

/-- Universal algebra-valued tests recover the whole ideal, without taking a radical. -/
theorem ideal_le_of_all_algHom {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (I J : Ideal R)
    (h : ∀ (A : Type u) [CommRing A] [Algebra k A] (f : R →ₐ[k] A),
      J ≤ RingHom.ker f.toRingHom → I ≤ RingHom.ker f.toRingHom) :
    I ≤ J := by
  have hq := h (R ⧸ J) (Ideal.Quotient.mkₐ k J) (by
    rw [AlgHom.toRingHom_eq_coe, Ideal.Quotient.mkₐ_ker])
  simpa only [AlgHom.toRingHom_eq_coe, Ideal.Quotient.mkₐ_ker] using hq

/-- A one-dimensional subspace has a unimodular generator in its ambient vector space. -/
theorem exists_unimodular_generator {k M : Type u} [Field k] [AddCommGroup M]
    [Module k M] [Module.Finite k M] (L : Submodule k M) (hL : Module.finrank k L = 1) :
    ∃ m : M, Module.IsUnimodular k m ∧ L = k ∙ m := by
  obtain ⟨m, hm, hgen⟩ := (finrank_eq_one_iff' (K := k) (V := L)).mp hL
  have hspan : L = k ∙ (m : M) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨c, hc⟩ := hgen ⟨z, hz⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr m.property)
  exact ⟨m, Module.isUnimodular_iff.mpr
    (Module.Projective.exists_dual_eq_one k (Subtype.coe_injective.ne hm)), hspan⟩

section Stabilizer

variable {k : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M]

/-- Equality of all algebra-valued line-stabilizer tests gives equality of whole ideals. -/
theorem line_stabilizer_eq (B : HopfIdeal k G) (m : M)
    (hstab : ∀ (A : CommAlgCat.{u} k) (g : WithConv (G →ₐ[k] A)),
      g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj B A ↔
        ((k ∙ m).baseChange A).map (endOfPoint M g.ofConv) = (k ∙ m).baseChange A) :
    (k ∙ m).stabilizerHopfIdeal G = B := by
  have hmem (I : HopfIdeal k G) (A : Type u) [CommRing A] [Algebra k A]
      (f : G →ₐ[k] A) :
      toConv f ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k A) ↔
        I.toIdeal ≤ RingHom.ker f.toRingHom := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    exact ⟨fun h x hx ↦ RingHom.mem_ker.mpr (h x hx),
      fun h x hx ↦ RingHom.mem_ker.mp (h hx)⟩
  apply le_antisymm
  · apply HopfIdeal.toIdeal_le_toIdeal.mp
    apply ideal_le_of_all_algHom (k := k)
    intro A _ _ f hf
    exact ((k ∙ m).stabilizerHopfIdeal_le_ker_iff (toConv f)).mpr
      ((hstab (CommAlgCat.of k A) (toConv f)).mp ((hmem B A f).mpr hf))
  · apply HopfIdeal.toIdeal_le_toIdeal.mp
    apply ideal_le_of_all_algHom (k := k)
    intro A _ _ f hf
    apply (hmem B A f).mp
    apply (hstab (CommAlgCat.of k A) (toConv f)).mpr
    exact ((k ∙ m).stabilizerHopfIdeal_le_ker_iff (toConv f)).mp hf

variable [Module.Finite k M]

/-- The chosen whole stabilizer gives the projective orbit fibers on every test algebra. -/
theorem projectiveOrbit_fiber_iff (B : HopfIdeal k G) (m : M)
    (hm : Module.IsUnimodular k m) (hB : (k ∙ m).stabilizerHopfIdeal G = B)
    (A : CommAlgCat.{u} k) (g h : WithConv (G →ₐ[k] A)) :
    Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ projectiveOrbitMap (H := G) m hm =
        Spec.map (CommRingCat.ofHom h.ofConv.toRingHom) ≫ projectiveOrbitMap (H := G) m hm ↔
      (QuotientGroup.mk g : WithConv (G →ₐ[k] A) ⧸
        CommHopfAlgCat.quotientPointsSubgroup G.obj B A) = QuotientGroup.mk h := by
  rw [projectiveOrbitMap_SpecMap_eq_iff_exists_units_matrixCoefficient]
  apply (B.coset_eq_iff_exists_units_matrixCoefficient m hm A ?_ g h).symm
  intro a
  rw [← hB, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  have hker : (∀ x ∈ (k ∙ m).stabilizerHopfIdeal G, a.ofConv x = 0) ↔
      ((k ∙ m).stabilizerHopfIdeal G).toIdeal ≤ RingHom.ker a.ofConv :=
    ⟨fun h x hx ↦ RingHom.mem_ker.mpr (h x hx),
      fun h x hx ↦ RingHom.mem_ker.mp (h hx)⟩
  rw [hker, (k ∙ m).stabilizerHopfIdeal_le_ker_iff a]

/-- Restricting the target to the same orbit scheme preserves that all-algebra fiber relation. -/
theorem borel_orbit_fiber_iff [IsAlgClosed k] (B : HopfIdeal k G) (m : M)
    (hm : Module.IsUnimodular k m) (hB : (k ∙ m).stabilizerHopfIdeal G = B)
    (A : CommAlgCat.{u} k) (g h : WithConv (G →ₐ[k] A)) :
    Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ toProjectiveOrbit (H := G) m hm =
        Spec.map (CommRingCat.ofHom h.ofConv.toRingHom) ≫ toProjectiveOrbit (H := G) m hm ↔
      (QuotientGroup.mk g : WithConv (G →ₐ[k] A) ⧸
        CommHopfAlgCat.quotientPointsSubgroup G.obj B A) = QuotientGroup.mk h := by
  rw [← cancel_mono (projectiveOrbitι (H := G) m hm)]
  simpa only [Category.assoc, toProjectiveOrbit_projectiveOrbitι] using
    projectiveOrbit_fiber_iff G B m hm hB A g h

/-- The identity base point is a morphism into the same locally closed orbit scheme. -/
def basePoint [IsAlgClosed k] (m : M) (hm : Module.IsUnimodular k m) :
    Spec (.of k) ⟶ projectiveOrbitScheme (H := G) m hm :=
  Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k G).toRingHom) ≫
    toProjectiveOrbit (H := G) m hm

/-- Its stabilizer fiber is the whole Borel on arbitrary value algebras. -/
theorem borel_basePoint_fiber_iff [IsAlgClosed k] (B : HopfIdeal k G) (m : M)
    (hm : Module.IsUnimodular k m) (hB : (k ∙ m).stabilizerHopfIdeal G = B)
    (A : CommAlgCat.{u} k) (g : WithConv (G →ₐ[k] A)) :
    Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ toProjectiveOrbit (H := G) m hm =
        Spec.map (CommRingCat.ofHom (algebraMap k A)) ≫ basePoint G m hm ↔
      g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj B A := by
  have hone : Spec.map (CommRingCat.ofHom (1 : WithConv (G →ₐ[k] A)).ofConv.toRingHom) ≫
      toProjectiveOrbit (H := G) m hm =
        Spec.map (CommRingCat.ofHom (algebraMap k A)) ≫ basePoint G m hm := by
    change Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k G).toRingHom ≫
      CommRingCat.ofHom (algebraMap k A)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc]
    rfl
  rw [← hone, borel_orbit_fiber_iff G B m hm hB A g 1, QuotientGroup.eq]
  simp only [mul_one, Subgroup.inv_mem_iff]

end Stabilizer

section Choice

variable {k : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)

attribute [local instance] Comodule.exteriorPower

/-- Retain ONE Chevalley generator with its literal whole stabilizer.
This algebraic construction works for every closed subgroup, not only Borels. -/
theorem exists_line_stabilizer (B : HopfIdeal k G) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Comodule k G M)
      (_ : Module.Finite k M) (m : M) (hm : Module.IsUnimodular k m),
      (k ∙ m).stabilizerHopfIdeal G = B := by
  letI := Algebra.FiniteType.isNoetherianRing k G
  obtain ⟨V, n, hV, L, hL, _, hstab⟩ :=
    B.exists_finite_subcomodule_exteriorPower_line_stabilizer (IsNoetherian.noetherian _)
  letI : Module.Finite k V := hV
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  letI : AddCommGroup (⋀[k]^n V) := Module.addCommMonoidToAddCommGroup k
  obtain ⟨m, huni, hspan⟩ := exists_unimodular_generator L hL
  refine ⟨⋀[k]^n V, inferInstance, inferInstance, inferInstance, inferInstance,
    m, huni, ?_⟩
  apply line_stabilizer_eq G B
  intro A a
  simpa only [hspan] using hstab A a

/-- The Borel, its ONE retained line, and its all-algebra homogeneous fibers.
This result intentionally makes NO claim that its orbit is closed or proper. -/
theorem exists_borel_line_stabilizer [IsAlgClosed k] (B : HopfIdeal k G)
    (hB : HopfIdeal.IsBorelOverAlgClosed k G B) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Comodule k G M)
      (_ : Module.Finite k M) (m : M) (hm : Module.IsUnimodular k m),
      (k ∙ m).stabilizerHopfIdeal G = B ∧
      HopfIdeal.IsBorelOverAlgClosed k G ((k ∙ m).stabilizerHopfIdeal G) ∧
      (∀ (A : CommAlgCat.{u} k) (g h : WithConv (G →ₐ[k] A)),
        Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ toProjectiveOrbit (H := G) m hm =
            Spec.map (CommRingCat.ofHom h.ofConv.toRingHom) ≫ toProjectiveOrbit (H := G) m hm ↔
          (QuotientGroup.mk g : WithConv (G →ₐ[k] A) ⧸
            CommHopfAlgCat.quotientPointsSubgroup G.obj B A) = QuotientGroup.mk h) ∧
      (∀ (A : CommAlgCat.{u} k) (g : WithConv (G →ₐ[k] A)),
        Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ toProjectiveOrbit (H := G) m hm =
            Spec.map (CommRingCat.ofHom (algebraMap k A)) ≫ basePoint G m hm ↔
          g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj B A) ∧
      toProjectiveOrbit (H := G) m hm ≫ projectiveOrbitToSpec (H := G) m hm =
        Spec.map (CommRingCat.ofHom (algebraMap k G)) := by
  obtain ⟨M, hAdd, hModule, hComodule, hFinite, m, hm, hstab⟩ := exists_line_stabilizer G B
  letI := hAdd
  letI := hModule
  letI := hComodule
  letI := hFinite
  refine ⟨M, hAdd, hModule, hComodule, hFinite, m, hm, hstab, ?_,
    fun A g h ↦ borel_orbit_fiber_iff G B m hm hstab A g h,
    fun A g ↦ borel_basePoint_fiber_iff G B m hm hstab A g,
    toProjectiveOrbit_projectiveOrbitToSpec m hm⟩
  simpa only [hstab] using hB

end Choice
end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelProjectiveModel
