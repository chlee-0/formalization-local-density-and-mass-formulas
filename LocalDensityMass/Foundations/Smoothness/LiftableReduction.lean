import LocalDensityMass.Foundations.OrthogonalGroups.FlatOrthogonalGroup
import LocalDensityMass.Geometry.Smoothening.DilatationSchemeFactorization
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! Reduced equations of an integral reduction family. The chosen
algebra/reduction is literal. No unramified or smoothening center is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.LiftableReduction
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable {O K : Type u} [CommRing O] [Algebra A O] [Field K] [Algebra A K]
variable (ρ : O →ₐ[A] K)

/-- The reduction homomorphism on the group. -/
def reductionHom : Point H F O →* Point H F K := Point.mapHom H F ρ

/-- Precisely the reductions of points over the chosen integral algebra. -/
def subgroup : Subgroup (Point H F K) := (reductionHom H F ρ).range

theorem mem_subgroup (y : Point H F K) :
    y ∈ subgroup H F ρ ↔ ∃ x : Point H F O, Point.map H F ρ x = y := Iff.rfl

/-- Evaluations in the residue field, not finite residual V_i actions. -/
def evaluation (x : Point H F O) : CoordinateRing H F →ₐ[A] K :=
  ρ.comp x.coordinates

/-- Equations vanishing on every reduction in this family. -/
def ideal : Ideal (CoordinateRing H F) :=
  ⨅ x : Point H F O, RingHom.ker (evaluation H F ρ x)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem mem_ideal (r : CoordinateRing H F) :
    r ∈ ideal H F ρ ↔ ∀ x : Point H F O, ρ (x.coordinates r) = 0 := by
  simp [ideal, evaluation, RingHom.mem_ker]

/-- Vanishing is exactly vanishing on the image subgroup. -/
theorem mem_ideal_iff_subgroup (r : CoordinateRing H F) :
    r ∈ ideal H F ρ ↔ ∀ y ∈ subgroup H F ρ, y.coordinates r = 0 := by
  rw [mem_ideal]
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := hy
    exact h x
  · intro h x
    exact h (Point.map H F ρ x) ⟨x, rfl⟩

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- Field evaluation kernels and their intersection are radical. -/
theorem ideal_isRadical : (ideal H F ρ).IsRadical := by
  apply Ideal.isRadical_iInf
  intro x
  rw [RingHom.ker_eq_comap_bot]
  exact Ideal.isRadical_bot.comap _

abbrev CenterRing := CoordinateRing H F ⧸ ideal H F ρ

def centerQuotient : CoordinateRing H F →ₐ[A] CenterRing H F ρ :=
  Ideal.Quotient.mkₐ A (ideal H F ρ)

instance centerReduced : IsReduced (CenterRing H F ρ) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (ideal_isRadical H F ρ)

instance centerFiniteType : Algebra.FiniteType A (CenterRing H F ρ) := inferInstance

/-- Every reduced integral point actually factors through the center quotient. -/
def centerPoint (x : Point H F O) : CenterRing H F ρ →ₐ[A] K :=
  Ideal.Quotient.liftₐ _ (evaluation H F ρ x) (fun _ hr => (mem_ideal H F ρ _).mp hr x)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem centerPoint_quotient (x : Point H F O) :
    (centerPoint H F ρ x).comp (centerQuotient H F ρ) = evaluation H F ρ x := by
  ext r
  rfl

/-- Identity reduction gives a field-valued point and nonzero center. -/
instance centerNontrivial : Nontrivial (CenterRing H F ρ) :=
  (centerPoint H F ρ (1 : Point H F O)).toRingHom.domain_nontrivial

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- Reduction of a scalar killed by the residue map belongs to the center ideal. -/
theorem scalar_mem_ideal (π : A) (hπK : algebraMap A K π = 0) :
    algebraMap A (CoordinateRing H F) π ∈ ideal H F ρ := by
  rw [mem_ideal]
  intro x
  rw [x.coordinates.commutes, ρ.commutes, hπK]

/-- The closed affine center in the flat group. -/
def centerScheme : Scheme := Spec (CommRingCat.of (CenterRing H F ρ))
def centerMorphism : centerScheme H F ρ ⟶ flatClosureScheme H F :=
  Spec.map (CommRingCat.ofHom (centerQuotient H F ρ).toRingHom)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
theorem centerMorphism_isClosedImmersion : IsClosedImmersion (centerMorphism H F ρ) := by
  apply IsClosedImmersion.spec_of_surjective
  exact Ideal.Quotient.mk_surjective

/-- The closed center really lies over Spec(A/pi), with a base map. -/
def centerSpecialFiberMap (π : A) (hπK : algebraMap A K π = 0) :
    A ⧸ Ideal.span ({π} : Set A) →+* CenterRing H F ρ :=
  Ideal.Quotient.lift _ (algebraMap A (CenterRing H F ρ)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul]
    have hz : algebraMap A (CenterRing H F ρ) π = 0 := by
      change centerQuotient H F ρ (algebraMap A (CoordinateRing H F) π) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (scalar_mem_ideal H F ρ π hπK)
    rw [hz, zero_mul])

def centerSpecialFiberProjection (π : A) (hπK : algebraMap A K π = 0) :
    centerScheme H F ρ ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span ({π} : Set A))) :=
  Spec.map (CommRingCat.ofHom (centerSpecialFiberMap H F ρ π hπK))

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- The closed-center map has the special-fiber base equation. -/
theorem centerSpecialFiberProjection_comp (π : A) (hπK : algebraMap A K π = 0) :
    centerSpecialFiberProjection H F ρ π hπK ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({π} : Set A)))) =
      centerMorphism H F ρ ≫ flatClosureProjection H F := by
  let f : CommRingCat.of A ⟶ CommRingCat.of (A ⧸ Ideal.span ({π} : Set A)) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({π} : Set A)))
  let g : CommRingCat.of (A ⧸ Ideal.span ({π} : Set A)) ⟶
      CommRingCat.of (CenterRing H F ρ) :=
    CommRingCat.ofHom (centerSpecialFiberMap H F ρ π hπK)
  let b : CommRingCat.of A ⟶ CommRingCat.of (CoordinateRing H F) :=
    CommRingCat.ofHom (algebraMap A (CoordinateRing H F))
  let q : CommRingCat.of (CoordinateRing H F) ⟶ CommRingCat.of (CenterRing H F ρ) :=
    CommRingCat.ofHom (centerQuotient H F ρ).toRingHom
  have he : f ≫ g = b ≫ q := by
    ext a
    exact ((centerQuotient H F ρ).commutes a).symm
  exact (Spec.map_comp f g).symm.trans
    ((congrArg (fun h : CommRingCat.of A ⟶ CommRingCat.of (CenterRing H F ρ) =>
      Spec.map h) he).trans (Spec.map_comp b q))

/-- Genuine morphism into the literal categorical special-fiber pullback. -/
def centerFiberMorphism (π : A) (hπK : algebraMap A K π = 0) :
    centerScheme H F ρ ⟶ Limits.pullback (flatClosureProjection H F)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({π} : Set A))))) :=
  Limits.pullback.lift (centerMorphism H F ρ) (centerSpecialFiberProjection H F ρ π hπK)
    (centerSpecialFiberProjection_comp H F ρ π hπK).symm

/-- Inversion preserves the vanishing ideal. -/
theorem coinverse_mem {r : CoordinateRing H F} (hr : r ∈ ideal H F ρ) :
    coinverse H F r ∈ ideal H F ρ := by
  rw [mem_ideal] at hr ⊢
  intro x
  exact hr x⁻¹

/-- The identity annihilates every center equation. -/
theorem counit_zero {r : CoordinateRing H F} (hr : r ∈ ideal H F ρ) :
    algebraMap A K (counit H F r) = 0 := by
  have h := (mem_ideal H F ρ r).mp hr (1 : Point H F O)
  change ρ (algebraMap A O (counit H F r)) = 0 at h
  rwa [ρ.commutes] at h

/-- Multiplication annihilates center equations on every pair of lifts.
This does not assert a scheme-level tensor coideal inclusion. -/
theorem comultiplication_zero {r : CoordinateRing H F} (hr : r ∈ ideal H F ρ)
    (x y : Point H F O) :
    Algebra.TensorProduct.lift (evaluation H F ρ x) (evaluation H F ρ y)
      (fun _ _ => Commute.all _ _) (comultiplication H F r) = 0 := by
  have h := (mem_ideal H F ρ r).mp hr (x*y)
  change ρ (Algebra.TensorProduct.lift x.coordinates y.coordinates
    (fun _ _ => Commute.all _ _) (comultiplication H F r)) = 0 at h
  have he : (Algebra.TensorProduct.lift (evaluation H F ρ x) (evaluation H F ρ y)
      (fun _ _ => Commute.all _ _)) =
      ρ.comp (Algebra.TensorProduct.lift x.coordinates y.coordinates
        (fun _ _ => Commute.all _ _)) := by
    apply Algebra.TensorProduct.ext
    · ext a
      simp [evaluation]
    · ext b
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul,
        map_one, one_mul]
      rfl
  rw [he]
  exact h

omit [IsFractionRing A F] in
/-- Noetherianity derives a finite generator family for this ideal. -/
theorem exists_generators : ∃ m : ℕ, ∃ g : Fin m → CoordinateRing H F,
    Ideal.span (Set.range g) = ideal H F ρ := by
  letI : IsNoetherianRing (CoordinateRing H F) := Algebra.FiniteType.isNoetherianRing A _
  exact Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian _)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- With the residue kernel, every integral lift satisfies the exact
center condition for any generators of its vanishing ideal. -/
theorem integral_centerCondition (π : A)
    (hker : RingHom.ker ρ = Ideal.span ({algebraMap A O π} : Set O))
    {σ : Type*} (g : σ → CoordinateRing H F)
    (hg : Ideal.span (Set.range g) = ideal H F ρ) (x : Point H F O) :
    AffineDilatation.CenterCondition A (CoordinateRing H F) π g x.coordinates := by
  intro j
  apply Ideal.mem_span_singleton.mp
  rw [← hker]
  exact (mem_ideal H F ρ (g j)).mp (hg ▸ Ideal.subset_span ⟨j, rfl⟩) x

omit [IsDedekindDomain A] in
/-- Divided coordinates, saturation and cancellation preserve every
integral point uniquely. No chosen divided coordinates are a caller input. -/
theorem existsUnique_integralLift [Module.IsTorsionFree A O] (π : A) (hπ : π ≠ 0)
    (hker : RingHom.ker ρ = Ideal.span ({algebraMap A O π} : Set O))
    {σ : Type*} (g : σ → CoordinateRing H F)
    (hg : Ideal.span (Set.range g) = ideal H F ρ) (x : Point H F O) :
    ∃! f : AffineDilatation.Ring A F (CoordinateRing H F) π g →ₐ[A] O,
      f.comp (AffineDilatation.comparison A F (CoordinateRing H F) π g) = x.coordinates :=
by
  have hc : AffineDilatation.CenterCondition A (CoordinateRing H F) π g x.coordinates :=
    integral_centerCondition H F ρ π hker g hg x
  exact AffineDilatation.existsUnique_lift A F (CoordinateRing H F) π g hπ x.coordinates hc

/-- A finite family is chosen only from the proved Noetherian existence theorem. -/
def generatorCount : ℕ := (exists_generators H F ρ).choose

def generators : Fin (generatorCount H F ρ) → CoordinateRing H F :=
  (exists_generators H F ρ).choose_spec.choose

omit [IsFractionRing A F] in
@[simp] theorem generators_span :
    Ideal.span (Set.range (generators H F ρ)) = ideal H F ρ :=
  (exists_generators H F ρ).choose_spec.choose_spec

/-- The one-step dilatation, with derived finite center coordinates. -/
abbrev DilatationRing (π : A) :=
  AffineDilatation.Ring A F (CoordinateRing H F) π (generators H F ρ)

/-- Every point of the specified integral algebra survives uniquely. This is
not a claim about all unramified algebras or smoothening termination. -/
theorem every_integralPoint_lifts [Module.IsTorsionFree A O] (π : A) (hπ : π ≠ 0)
    (hker : RingHom.ker ρ = Ideal.span ({algebraMap A O π} : Set O)) (x : Point H F O) :
    ∃! f : DilatationRing H F ρ π →ₐ[A] O,
      f.comp (AffineDilatation.comparison A F (CoordinateRing H F) π (generators H F ρ)) =
        x.coordinates := by
  apply AffineDilatation.existsUnique_lift A F (CoordinateRing H F) π (generators H F ρ)
    hπ x.coordinates
  exact integral_centerCondition H F ρ π hker (generators H F ρ) (generators_span H F ρ) x

/-- Exact point preservation on the specified integral algebra. Flatness of the
algebra is not assumed beyond scalar torsion-freeness. -/
def integralPointsEquiv [Module.IsTorsionFree A O] (π : A) (hπ : π ≠ 0)
    (hker : RingHom.ker ρ = Ideal.span ({algebraMap A O π} : Set O)) :
    (DilatationRing H F ρ π →ₐ[A] O) ≃ Point H F O where
  toFun f := ⟨f.comp (AffineDilatation.comparison A F _ π (generators H F ρ))⟩
  invFun x := AffineDilatation.lift A F _ π (generators H F ρ) x.coordinates
    (integral_centerCondition H F ρ π hker _ (generators_span H F ρ) x)
  left_inv f := AffineDilatation.hom_ext A F _ π (generators H F ρ) hπ _ f
    (AffineDilatation.lift_comparison A F _ π _ _ _)
  right_inv x := Point.ext H F (AffineDilatation.lift_comparison A F _ π _ x.coordinates _)

end LocalDensityMass.NaiveOrthogonal.FlatGroup.LiftableReduction

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [CharZero A]
  [IsDiscreteValuationRing A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The reduction and source uniformizer give the residue step. -/
def integralReductionDilatationRing : Type u :=
  letI : Algebra A κ := D.reduction.toAlgebra
  FlatGroup.LiftableReduction.DilatationRing L.gram F (Algebra.ofId A κ) D.uniformizer

/-- Data derive kernel/nonzero-scalar/torsion-freeness and center
coordinates. The conclusion preserves h matrix isometries over A;
it supplies neither unramified model points nor a smoothening certificate. -/
def integralReductionDilatationPointsEquiv :
    letI : Algebra A κ := D.reduction.toAlgebra
    (FlatGroup.LiftableReduction.DilatationRing L.gram F (Algebra.ofId A κ) D.uniformizer →ₐ[A] A) ≃
      NaiveOrthogonal.Point L.gram A := by
  letI : Algebra A κ := D.reduction.toAlgebra
  have hk : RingHom.ker (Algebra.ofId A κ) = Ideal.span ({algebraMap A A D.uniformizer} : Set A) := by
    change RingHom.ker D.reduction = Ideal.span ({D.uniformizer} : Set A)
    exact D.reduction_kernel
  exact (FlatGroup.LiftableReduction.integralPointsEquiv L.gram F (Algebra.ofId A κ)
    D.uniformizer D.uniformizer_irreducible.ne_zero hk).trans (FlatGroup.Point.naiveEquiv L.gram F).toEquiv

end LocalDensityMass.BasedLattice
