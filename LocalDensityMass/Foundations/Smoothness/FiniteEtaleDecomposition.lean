import LocalDensityMass.Foundations.Smoothness.FiniteEtaleIdempotents
import LocalDensityMass.Foundations.Smoothness.EtaleReductionFamily
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.Quotient

/-! Special-fiber primitive idempotents and finite étale local factors.
The residue family is constructed from the reduced Artinian special fiber. -/
noncomputable section
open scoped Classical
namespace LocalDensityMass.FiniteEtaleDecomposition
open IsLocalRing

section Artinian
variable (R : Type*) [CommRing R] [IsArtinianRing R] [IsReduced R]

/-- The primitive idempotent attached to a maximal ideal of the reduced special fiber. -/
def primitive (i : MaximalSpectrum R) : R :=
  (IsArtinianRing.equivPi R).symm (Pi.single i 1)

/-- Quotient coordinates of the primitive family. -/
theorem primitive_coordinates (i j : MaximalSpectrum R) :
    Ideal.Quotient.mk j.asIdeal (primitive R i) = Pi.single (M := fun j => R ⧸ j.asIdeal) i 1 j := by
  have h := (IsArtinianRing.equivPi R).commutes (primitive R i)
  have h' := (IsArtinianRing.equivPi R).apply_symm_apply (Pi.single (M := fun j => R ⧸ j.asIdeal) i 1)
  exact congrFun (h.symm.trans h') j

/-- The special-fiber primitive family is complete and orthogonal, not supplied by the caller. -/
theorem primitive_complete :
    letI : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
    CompleteOrthogonalIdempotents (primitive R) := by
  classical
  letI : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  have he : ∀ i, IsIdempotentElem (primitive R i) := by
    intro i
    change primitive R i * primitive R i = primitive R i
    apply (IsArtinianRing.equivPi R).injective
    ext j
    change Ideal.Quotient.mk j.asIdeal (primitive R i * primitive R i) =
      Ideal.Quotient.mk j.asIdeal (primitive R i)
    rw [map_mul, primitive_coordinates]
    by_cases hij : i = j
    · subst j; simp
    · simp [Pi.single_eq_of_ne (Ne.symm hij)]
  have ho : Pairwise (fun i j => primitive R i * primitive R j = 0) := by
    intro i j hij
    apply (IsArtinianRing.equivPi R).injective
    ext k
    change Ideal.Quotient.mk k.asIdeal (primitive R i * primitive R j) =
      Ideal.Quotient.mk k.asIdeal 0
    rw [map_mul, map_zero, primitive_coordinates, primitive_coordinates]
    by_cases hik : i = k
    · subst k; simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_eq_of_ne (Ne.symm hik)]
  refine ⟨⟨he, ho⟩, ?_⟩
  apply (IsArtinianRing.equivPi R).injective
  ext j
  change Ideal.Quotient.mk j.asIdeal (∑ i, primitive R i) = Ideal.Quotient.mk j.asIdeal 1
  simp [map_sum, primitive_coordinates, Pi.single_apply, eq_comm]


/-- The coordinate kernel is the complementary primitive ideal. -/
theorem primitive_span (i : MaximalSpectrum R) :
    Ideal.span {1 - primitive R i} = i.asIdeal := by
  ext x
  rw [Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨a, rfl⟩
    simp [map_mul, map_sub, primitive_coordinates]
  · intro hx
    refine ⟨x, ?_⟩
    apply (IsArtinianRing.equivPi R).injective
    ext j
    have hc := primitive_coordinates R i j
    have hq : (IsArtinianRing.equivPi R) x j = Ideal.Quotient.mk j.asIdeal x := by
      simpa using congrFun ((IsArtinianRing.equivPi R).commutes x) j
    have he : (IsArtinianRing.equivPi R) (primitive R i) j =
        Ideal.Quotient.mk j.asIdeal (primitive R i) := by
      simpa using congrFun ((IsArtinianRing.equivPi R).commutes (primitive R i)) j
    simp only [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    rw [hq, he, hc]
    by_cases hij : i = j
    · subst j
      simp [hx]
    · simp [Pi.single_eq_of_ne (Ne.symm hij)]

end Artinian


/-- A surjective field reduction with Jacobson kernel reflects units. -/
theorem isUnit_of_field_map {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (hs : Function.Surjective φ)
    (hk : RingHom.ker φ ≤ Ideal.jacobson (⊥ : Ideal R)) {x : R}
    (hx : IsUnit (φ x)) : IsUnit x := by
  obtain ⟨y₀, hy₀⟩ := hx.exists_right_inv
  obtain ⟨y, rfl⟩ := hs y₀
  have h : x * y - 1 ∈ Ideal.jacobson (⊥ : Ideal R) := hk (by
    simp [RingHom.mem_ker, map_sub, map_mul, hy₀])
  exact ((Commute.all x y).isUnit_mul_iff.mp
    (Ideal.isUnit_of_sub_one_mem_jacobson_bot (x * y) h)).1

/-- Field residue and Jacobson cancellation derive locality, without a local-ring certificate. -/
theorem local_of_field_map {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (hs : Function.Surjective φ)
    (hk : RingHom.ker φ ≤ Ideal.jacobson (⊥ : Ideal R)) : IsLocalRing R := by
  letI : Nontrivial R := φ.domain_nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases hx : φ x = 0
  · exact Or.inr (isUnit_of_field_map φ hs hk (by simp [map_sub, hx]))
  · exact Or.inl (isUnit_of_field_map φ hs hk (isUnit_iff_ne_zero.mpr hx))

section Fiber
variable {A O : Type*} [CommRing A] [IsLocalRing A] [CommRing O]
variable [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]

abbrev Fiber := O ⧸ (maximalIdeal A).map (algebraMap A O)

/-- Finite étale special fibers are reduced Artinian algebras over the base residue field. -/
theorem fiber_facts : IsArtinianRing (Fiber (A := A) (O := O)) ∧
    IsReduced (Fiber (A := A) (O := O)) := by
  letI : Algebra (ResidueField A) (Fiber (A := A) (O := O)) :=
    inferInstanceAs (Algebra (A ⧸ maximalIdeal A) (O ⧸ (maximalIdeal A).map (algebraMap A O)))
  letI : IsScalarTower A (ResidueField A) (Fiber (A := A) (O := O)) :=
    inferInstanceAs (IsScalarTower A (A ⧸ maximalIdeal A) (O ⧸ (maximalIdeal A).map (algebraMap A O)))
  letI : Algebra.FormallyUnramified A (Fiber (A := A) (O := O)) := .comp A O _
  letI : Algebra.FormallyUnramified (ResidueField A) (Fiber (A := A) (O := O)) :=
    .of_restrictScalars A _ _
  letI : Module.Finite A (Fiber (A := A) (O := O)) := inferInstance
  letI : Module.Finite (ResidueField A) (Fiber (A := A) (O := O)) :=
    Module.Finite.of_restrictScalars_finite A _ _
  exact ⟨isArtinian_of_tower (ResidueField A) inferInstance,
    Algebra.FormallyUnramified.isReduced_of_field (ResidueField A) (Fiber (A := A) (O := O))⟩
end Fiber

section Etale
variable {A O : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]
variable [IsAdicComplete (maximalIdeal A) A]
local notation "S" => Fiber (A := A) (O := O)
local notation "I" => Ideal.map (algebraMap A O) (maximalIdeal A)
local instance : IsArtinianRing S := fiber_facts.1
local instance : IsReduced S := fiber_facts.2
local instance : Fintype (MaximalSpectrum S) := Fintype.ofFinite _
local instance : HenselianRing O I := FiniteEtaleIdempotents.etaleHenselian

/-- The lift of the derived primitive special-fiber idempotent. -/
def lifted (i : MaximalSpectrum S) : O :=
  FiniteEtaleIdempotents.liftIdempotent I (primitive S i) ((primitive_complete S).idem i)

theorem lifted_idem (i : MaximalSpectrum S) : IsIdempotentElem (lifted i) :=
  FiniteEtaleIdempotents.liftIdempotent_idem _ _ _

@[simp] theorem lifted_reduce (i : MaximalSpectrum S) :
    Ideal.Quotient.mk I (lifted i) = primitive S i :=
  FiniteEtaleIdempotents.liftIdempotent_reduce _ _ _

/-- Literal component quotient; the primitive family is internally constructed. -/
abbrev Component (i : MaximalSpectrum S) := O ⧸ Ideal.span {1 - lifted i}

/-- Every component is finite étale over the base. -/
theorem component_finiteEtale (i : MaximalSpectrum S) :
    Module.Finite A (Component i) ∧ Algebra.Etale A (Component i) :=
  FiniteEtaleIdempotents.quotient_finiteEtale (lifted_idem i)

/-- Reduction from O to the primitive residue field. -/
def residueMap (i : MaximalSpectrum S) : O →+* S ⧸ i.asIdeal :=
  (Ideal.Quotient.mk i.asIdeal).comp (Ideal.Quotient.mk I)

@[simp] theorem residueMap_lifted (i : MaximalSpectrum S) : residueMap i (lifted i) = 1 := by
  simp [residueMap, primitive_coordinates]

/-- Component reduction, with the exact quotient coordinates. -/
def componentResidue (i : MaximalSpectrum S) : Component i →+* S ⧸ i.asIdeal := by
  letI := Ideal.Quotient.field i.asIdeal
  exact FiniteEtaleIdempotents.componentReduction (residueMap i) (lifted i) (residueMap_lifted i)

@[simp] theorem componentResidue_apply (i : MaximalSpectrum S) (x : O) :
    componentResidue i (Ideal.Quotient.mk _ x) = residueMap i x := rfl

theorem componentResidue_surjective (i : MaximalSpectrum S) :
    Function.Surjective (componentResidue i) := by
  intro y
  obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x₀
  exact ⟨Ideal.Quotient.mk _ x, rfl⟩

/-- The component residue kernel is exactly the mapped base maximal ideal. -/
theorem componentResidue_ker (i : MaximalSpectrum S) :
    RingHom.ker (componentResidue i) = (maximalIdeal A).map (algebraMap A (Component i)) := by
  apply le_antisymm
  · intro c hc
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hx : Ideal.Quotient.mk I x ∈ i.asIdeal := by
      exact Ideal.Quotient.eq_zero_iff_mem.mp hc
    rw [← primitive_span S i, Ideal.mem_span_singleton] at hx
    obtain ⟨a₀, ha₀⟩ := hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a₀
    have hd : x - (1 - lifted i) * a ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_sub, map_one, lifted_reduce]
      exact sub_eq_zero.mpr ha₀
    have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {1 - lifted i})) hd
    have hm : Ideal.map (Ideal.Quotient.mk (Ideal.span {1 - lifted i})) I =
        (maximalIdeal A).map (algebraMap A (Component i)) := by
      rw [Ideal.map_map]; rfl
    rw [hm] at h
    simpa only [map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton (1 - lifted i))), zero_mul, sub_zero] using h
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change residueMap i (algebraMap A O a) = 0
    change Ideal.Quotient.mk i.asIdeal (Ideal.Quotient.mk I (algebraMap A O a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap A O) ha), map_zero]

/-- The component quotient is genuinely local, using its field reduction and derived Jacobson kernel. -/
theorem component_local (i : MaximalSpectrum S) : IsLocalRing (Component i) := by
  letI := Ideal.Quotient.field i.asIdeal
  letI := (component_finiteEtale i).1
  letI := (component_finiteEtale i).2
  letI := FiniteEtaleIdempotents.etaleAdicComplete (A := A) (O := Component i)
  apply local_of_field_map (componentResidue i) (componentResidue_surjective i)
  rw [componentResidue_ker]
  exact IsAdicComplete.le_jacobson_bot _

/-- The finite étale algebra is a product of the constructed local component quotients. -/
def localProduct : O ≃ₐ[A] ∀ i : MaximalSpectrum S, Component i :=
  FiniteEtaleIdempotents.specialFiberPiSplit (primitive S) (primitive_complete S)

@[simp] theorem localProduct_apply (x : O) (i : MaximalSpectrum S) :
    localProduct x i = Ideal.Quotient.mk _ x := rfl

/-- The component residue ideal is its unique maximal ideal. -/
theorem component_maximalIdeal (i : MaximalSpectrum S) :
    letI := component_local i
    maximalIdeal (Component i) = RingHom.ker (componentResidue i) := by
  letI := component_local i
  letI := Ideal.Quotient.field i.asIdeal
  letI := RingHom.ker_isMaximal_of_surjective (componentResidue i) (componentResidue_surjective i)
  exact (IsLocalRing.eq_maximalIdeal (inferInstance :
    (RingHom.ker (componentResidue i)).IsMaximal)).symm

/-- Canonical residue identification, through the component reduction. -/
def componentResidueEquiv (i : MaximalSpectrum S) :
    letI := component_local i
    ResidueField (Component i) ≃+* S ⧸ i.asIdeal := by
  letI := component_local i
  exact (Ideal.quotEquivOfEq (component_maximalIdeal i)).trans
    (RingHom.quotientKerEquivOfSurjective (componentResidue_surjective i))

@[simp] theorem componentResidueEquiv_reduction (i : MaximalSpectrum S) (x : Component i) :
    letI := component_local i
    componentResidueEquiv i (residue (Component i) x) = componentResidue i x := rfl

/-- Every field evaluation chooses a unique constructed local component. -/
theorem selected_component {K : Type*} [Field K] [Algebra A K] (φ : O →ₐ[A] K) :
    ∃! i : MaximalSpectrum S, φ (lifted i) = 1 :=
  FiniteEtaleIdempotents.field_map_completeOrthogonal φ.toRingHom lifted
    (FiniteEtaleIdempotents.lift_completeOrthogonal I (primitive S) (primitive_complete S))

/-- The given field evaluation factors as an A-algebra map on the chosen local factor. -/
def selectedReduction {K : Type*} [Field K] [Algebra A K] (φ : O →ₐ[A] K)
    (i : MaximalSpectrum S) (hi : φ (lifted i) = 1) : Component i →ₐ[A] K :=
  FiniteEtaleIdempotents.componentReductionAlgHom φ (lifted i) hi

@[simp] theorem selectedReduction_apply {K : Type*} [Field K] [Algebra A K]
    (φ : O →ₐ[A] K) (i : MaximalSpectrum S) (hi : φ (lifted i) = 1) (x : O) :
    selectedReduction φ i hi (Ideal.Quotient.mk _ x) = φ x := rfl

end Etale


section Family
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [IsAdicComplete (maximalIdeal A) A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (K : Type u) [Field K] [Algebra A K]
open NaiveOrthogonal.FlatGroup

omit [IsFractionRing A F] in
/-- Every full-family lift has a local finite étale factor with identical reduction. -/
theorem exists_local_lift (x : EtaleReduction.Lift H F K) :
    ∃ y : EtaleReduction.Lift H F K, IsLocalRing y.O ∧ y.reduce H F = x.reduce H F := by
  obtain ⟨i, hi, hu⟩ := selected_component x.reduction
  letI := (component_finiteEtale i).1
  letI := (component_finiteEtale i).2
  let y : EtaleReduction.Lift H F K := {
    O := Component i
    ring := inferInstance
    algebra := inferInstance
    finite := inferInstance
    etale := inferInstance
    reduction := selectedReduction x.reduction i hi
    point := Point.map H F (Ideal.Quotient.mkₐ A (Ideal.span {1 - lifted i})) x.point }
  refine ⟨y, component_local i, ?_⟩
  apply Point.ext H F
  ext r
  exact selectedReduction_apply x.reduction i hi (x.point.coordinates r)

/-- The full finite étale algebra family is exactly the family of local finite étale reductions. -/
theorem mem_subgroup_iff_local (p : Point H F K) :
    p ∈ EtaleReduction.subgroup H F K ↔
      ∃ x : EtaleReduction.Lift H F K, IsLocalRing x.O ∧ x.reduce H F = p := by
  constructor
  · rintro ⟨x, rfl⟩
    exact exists_local_lift H F K x
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, hp⟩
end Family

section Source
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
variable {O : Type*} [CommRing O] [Algebra (FiniteExtension.Integers F) O]
variable [Module.Finite (FiniteExtension.Integers F) O] [Algebra.Etale (FiniteExtension.Integers F) O]

/-- Canonical finite étale local decomposition, with no supplied residue family. -/
def latticeLocalProduct :
    letI : IsDiscreteValuationRing (FiniteExtension.Integers F) := (FiniteExtension.integer_facts F).2.1
    letI := FiniteExtension.integer_isAdicComplete F
    O ≃ₐ[FiniteExtension.Integers F]
      ∀ i : MaximalSpectrum (Fiber (A := FiniteExtension.Integers F) (O := O)), Component i := by
  letI : IsDiscreteValuationRing (FiniteExtension.Integers F) := (FiniteExtension.integer_facts F).2.1
  letI := FiniteExtension.integer_isAdicComplete F
  exact localProduct

/-- Quotient factors are local finite étale algebras; their locality is derived. -/
theorem lattice_component_local
    (i : MaximalSpectrum (Fiber (A := FiniteExtension.Integers F) (O := O))) :
    letI : IsDiscreteValuationRing (FiniteExtension.Integers F) := (FiniteExtension.integer_facts F).2.1
    letI := FiniteExtension.integer_isAdicComplete F
    IsLocalRing (Component i) := by
  letI : IsDiscreteValuationRing (FiniteExtension.Integers F) := (FiniteExtension.integer_facts F).2.1
  letI := FiniteExtension.integer_isAdicComplete F
  exact component_local i
end Source


section SourceFamily
universe u
variable (F : Type u) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance : IsDiscreteValuationRing (FiniteExtension.Integers F) :=
  (FiniteExtension.integer_facts F).2.1
local instance : IsAdicComplete (maximalIdeal (FiniteExtension.Integers F))
    (FiniteExtension.Integers F) := FiniteExtension.integer_isAdicComplete F
local instance : IsFractionRing (FiniteExtension.Integers F) F := FiniteExtension.integer_fractionRing F
variable {n : ℕ} (H : Matrix (Fin n) (Fin n) (FiniteExtension.Integers F))
variable (K : Type u) [Field K] [Algebra (FiniteExtension.Integers F) K]
open NaiveOrthogonal.FlatGroup

/-- Every reduction has a local finite étale lift, with base completeness derived. -/
theorem lattice_exists_local_lift (x : EtaleReduction.Lift H F K) :
    ∃ y : EtaleReduction.Lift H F K, IsLocalRing y.O ∧ y.reduce H F = x.reduce H F :=
  exists_local_lift H F K x

/-- Full-algebra and local-algebra reduction families coincide literally. -/
theorem lattice_mem_subgroup_iff_local (p : Point H F K) :
    p ∈ EtaleReduction.subgroup H F K ↔
      ∃ x : EtaleReduction.Lift H F K, IsLocalRing x.O ∧ x.reduce H F = p :=
  mem_subgroup_iff_local H F K p
end SourceFamily

end LocalDensityMass.FiniteEtaleDecomposition
