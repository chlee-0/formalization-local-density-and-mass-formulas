import LocalDensityMass.Foundations.CotangentTheory.IdentityJacobianDividedRelations

/-! Adapted first-order data for the same open center. The reduced
center generators span a finite projective conormal module and their finite
linear-combination map has a section. This does not assert a global basis or
smoothness of the divided ambient. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.SmoothCenterPresentation
universe u v w
variable {k : Type u} [CommRing k] {C : Type v} [CommRing C] [Algebra k C]
variable (P : Algebra.Extension.{w} k C)
variable [Algebra.FormallySmooth k P.Ring] [Algebra.FormallySmooth k C]

/-- The conormal splitting makes the conormal module projective. -/
theorem conormal_projective : Module.Projective C P.Cotangent := by
  letI : Module.Projective C P.CotangentSpace := inferInstance
  exact Module.Projective.of_split P.cotangentComplex
    (conormalRetraction P) (conormalRetraction_comp P)

/-- A generating family of the kernel gives a split coordinate map
on the conormal module, rather than a basis certificate. -/
theorem conormal_generators_split {ι : Type*} (g : ι → P.Ring)
    (hg : Ideal.span (Set.range g) = P.ker) :
    let v := fun i => Algebra.Extension.Cotangent.mk
      (⟨g i, hg.le (Ideal.subset_span ⟨i, rfl⟩)⟩ : P.ker)
    ∃ s : P.Cotangent →ₗ[C] (ι →₀ C),
      (Finsupp.linearCombination C v).comp s = LinearMap.id := by
  letI := conormal_projective P
  let v := fun i => Algebra.Extension.Cotangent.mk
    (⟨g i, hg.le (Ideal.subset_span ⟨i, rfl⟩)⟩ : P.ker)
  have hs : Function.Surjective (Finsupp.linearCombination C v) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact Algebra.Extension.Cotangent.span_eq_top_of_span_eq_ker g hg
  obtain ⟨s, he⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination C v) (LinearMap.id : P.Cotangent →ₗ[C] P.Cotangent) hs
  exact ⟨s, he⟩

end LocalDensityMass.SmoothCenterPresentation

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k]
@[reducible] def adaptedClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def adaptedClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def adaptedClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def adaptedClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance adaptedClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def adaptedQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def adaptedAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def adaptedCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def adaptedCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def adaptedCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def adaptedCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

/-- The reduced ambient-to-center extension, with surjectivity derived
from same chart coordinates and residue scalars. -/
def residueCenterExtension (hk : Function.Surjective (algebraMap A k)) :
    Algebra.Extension k (Localized G a c k (AlgebraicClosure k)) :=
  Algebra.Extension.ofSurjective (specialFiberPoint G a c k (AlgebraicClosure k))
    (specialFiberPoint_surjective G a c k (AlgebraicClosure k) hk)

/-- The same integral center generators, reduced in the ambient. -/
def residueCenterGenerators : Fin (centerGeneratorCount G a c k) → k ⊗[A] Ambient G a c :=
  fun i => algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) (centerGenerators G a c k i)

/-- Reduction maps same integral center ideal onto the full residue kernel. -/
theorem residueCenterGenerators_span (hk : Function.Surjective (algebraMap A k)) :
    Ideal.span (Set.range (residueCenterGenerators G a c k)) =
      (residueCenterExtension G a c k hk).ker := by
  have he := congrArg (fun J : Ideal (Ambient G a c) =>
    J.map (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c)))
    (centerGenerators_span G a c k)
  rw [Ideal.map_span, ← Set.range_comp, integralIdeal_eq_comap,
    Ideal.map_comap_of_surjective (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c))
      (Algebra.TensorProduct.includeRight_surjective
      (Ambient G a c) hk)] at he
  exact he

/-- The first-order classes of the generators used in the saturated chart. -/
def residueConormalGenerators (hk : Function.Surjective (algebraMap A k)) :
    Fin (centerGeneratorCount G a c k) → (residueCenterExtension G a c k hk).Cotangent :=
  fun i => Algebra.Extension.Cotangent.mk
    ⟨residueCenterGenerators G a c k i,
      (residueCenterGenerators_span G a c k hk).le (Ideal.subset_span ⟨i, rfl⟩)⟩

theorem residueConormalGenerators_span (hk : Function.Surjective (algebraMap A k)) :
    Submodule.span (Localized G a c k (AlgebraicClosure k))
      (Set.range (residueConormalGenerators G a c k hk)) = ⊤ :=
  Algebra.Extension.Cotangent.span_eq_top_of_span_eq_ker _
    (residueCenterGenerators_span G a c k hk)

variable [Algebra.FiniteType A B] [Fintype k]

/-- Smooth residue algebras derive projectivity of the same conormal module. -/
theorem residueConormal_projective (hk : Function.Surjective (algebraMap A k)) :
    Module.Projective (Localized G a c k (AlgebraicClosure k))
      (residueCenterExtension G a c k hk).Cotangent := by
  letI := specialFiber_smooth G a c k
  letI := localizedCenter_smooth G a c k (AlgebraicClosure k)
  letI : Algebra.FormallySmooth k (residueCenterExtension G a c k hk).Ring :=
    inferInstanceAs (Algebra.FormallySmooth k (k ⊗[A] Ambient G a c))
  exact SmoothCenterPresentation.conormal_projective (residueCenterExtension G a c k hk)

omit [Algebra.FiniteType A B] [Fintype k] in
/-- The finite generator classes derive conormal finiteness. -/
theorem residueConormal_finite (hk : Function.Surjective (algebraMap A k)) :
    Module.Finite (Localized G a c k (AlgebraicClosure k))
      (residueCenterExtension G a c k hk).Cotangent := by
  apply Algebra.Extension.Cotangent.finite
  rw [← residueCenterGenerators_span G a c k hk]
  exact Submodule.fg_span (Set.finite_range _)

/-- Projectivity and finiteness derive finite presentation, without a basis hypothesis. -/
theorem residueConormal_finitePresentation (hk : Function.Surjective (algebraMap A k)) :
    Module.FinitePresentation (Localized G a c k (AlgebraicClosure k))
      (residueCenterExtension G a c k hk).Cotangent := by
  letI := residueConormal_projective G a c k hk
  letI := residueConormal_finite G a c k hk
  exact Module.finitePresentation_of_projective _ _

/-- The literal finite conormal coordinate map has a derived section. -/
theorem residueConormal_coordinates_split (hk : Function.Surjective (algebraMap A k)) :
    ∃ t : (residueCenterExtension G a c k hk).Cotangent →ₗ[Localized G a c k (AlgebraicClosure k)]
        (Fin (centerGeneratorCount G a c k) →₀ Localized G a c k (AlgebraicClosure k)),
      (Finsupp.linearCombination _ (residueConormalGenerators G a c k hk)).comp t =
        LinearMap.id := by
  letI := specialFiber_smooth G a c k
  letI := localizedCenter_smooth G a c k (AlgebraicClosure k)
  letI : Algebra.FormallySmooth k (residueCenterExtension G a c k hk).Ring :=
    inferInstanceAs (Algebra.FormallySmooth k (k ⊗[A] Ambient G a c))
  exact SmoothCenterPresentation.conormal_generators_split
    (residueCenterExtension G a c k hk) _ (residueCenterGenerators_span G a c k hk)

/-- Smoothness gives a section of this exact ambient first-order thickening. -/
def residueSquareSection (hk : Function.Surjective (algebraMap A k)) :
    Localized G a c k (AlgebraicClosure k) →ₐ[k]
      (k ⊗[A] Ambient G a c) ⧸ (residueCenterExtension G a c k hk).ker ^ 2 := by
  letI := specialFiber_smooth G a c k
  letI := localizedCenter_smooth G a c k (AlgebraicClosure k)
  exact (Algebra.FormallySmooth.iff_split_surjection
    (specialFiberPoint G a c k (AlgebraicClosure k))
    (specialFiberPoint_surjective G a c k (AlgebraicClosure k) hk)).mp inferInstance |>.choose

theorem residueSquareSection_comp (hk : Function.Surjective (algebraMap A k)) :
    (specialFiberPoint G a c k (AlgebraicClosure k)).kerSquareLift.comp
      (residueSquareSection G a c k hk) = AlgHom.id k _ := by
  letI := specialFiber_smooth G a c k
  letI := localizedCenter_smooth G a c k (AlgebraicClosure k)
  exact (Algebra.FormallySmooth.iff_split_surjection
    (specialFiberPoint G a c k (AlgebraicClosure k))
    (specialFiberPoint_surjective G a c k (AlgebraicClosure k) hk)).mp inferInstance |>.choose_spec

omit [Algebra.FiniteType A B] [Fintype k] in
/-- Conormal differentiation retains the literal reduced center-generator coordinates. -/
theorem residueConormalGenerators_differential (hk : Function.Surjective (algebraMap A k))
    (i : Fin (centerGeneratorCount G a c k)) :
    let P := residueCenterExtension G a c k hk
    letI : Algebra P.Ring (Localized G a c k (AlgebraicClosure k)) := P.algebra₂
    letI : Module P.Ring (Localized G a c k (AlgebraicClosure k)) := Algebra.toModule
    (residueCenterExtension G a c k hk).cotangentComplex (residueConormalGenerators G a c k hk i) =
      1 ⊗ₜ[(residueCenterExtension G a c k hk).Ring]
        KaehlerDifferential.D k (residueCenterExtension G a c k hk).Ring
        (residueCenterGenerators G a c k i) :=
  Algebra.Extension.cotangentComplex_mk _ _

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every same stage derives adapted first-order data on its open
center: finite projective conormal, generator coordinates and a section
of the exact ambient square thickening. No adapted basis is supplied. -/
theorem geometricDilatationStage_adaptedCenterConormal
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
    letI : CommRing T := Ideal.Quotient.commRing _
    letI : SMul T T := ⟨(· * ·)⟩
    letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
    letI : Module T T := Semiring.toModule
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))) ∧
      let C := Center.Localized G a c κ (AlgebraicClosure κ)
      let P := Center.residueCenterExtension G a c κ D.reduction_surjective
      letI : Algebra P.Ring C := P.algebra₂
      letI : Module P.Ring C := Algebra.toModule
      Module.Projective C P.Cotangent ∧ Module.FinitePresentation C P.Cotangent ∧
      Ideal.span (Set.range (Center.residueCenterGenerators G a c κ)) = P.ker ∧
      Submodule.span C (Set.range
        (Center.residueConormalGenerators G a c κ D.reduction_surjective)) = ⊤ ∧
      (∃ t : P.Cotangent →ₗ[C] (Fin (Center.centerGeneratorCount G a c κ) →₀ C),
        (Finsupp.linearCombination C
          (Center.residueConormalGenerators G a c κ D.reduction_surjective)).comp t = LinearMap.id) ∧
      (Center.specialFiberPoint G a c κ (AlgebraicClosure κ)).kerSquareLift.comp
        (Center.residueSquareSection G a c κ D.reduction_surjective) = AlgHom.id κ C ∧
      (∀ i, P.cotangentComplex
          (Center.residueConormalGenerators G a c κ D.reduction_surjective i) =
        1 ⊗ₜ[P.Ring] KaehlerDifferential.D κ P.Ring
          (Center.residueCenterGenerators G a c κ i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
  letI : CommRing T := Ideal.Quotient.commRing _
  letI : SMul T T := ⟨(· * ·)⟩
  letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
  letI : Module T T := Semiring.toModule
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, _, _, hu, _⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  exact ⟨r, a, c, hu,
    Center.residueConormal_projective G a c κ D.reduction_surjective,
    Center.residueConormal_finitePresentation G a c κ D.reduction_surjective,
    Center.residueCenterGenerators_span G a c κ D.reduction_surjective,
    Center.residueConormalGenerators_span G a c κ D.reduction_surjective,
    Center.residueConormal_coordinates_split G a c κ D.reduction_surjective,
    Center.residueSquareSection_comp G a c κ D.reduction_surjective,
    Center.residueConormalGenerators_differential G a c κ D.reduction_surjective⟩

end LocalDensityMass.BasedLattice
