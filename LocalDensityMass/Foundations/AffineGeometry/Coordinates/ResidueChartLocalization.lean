import LocalDensityMass.Foundations.CotangentTheory.LocalizedConormalExtension

/-! Scalar change commutes with the same principal chart localization, with
coefficient laws. Full adapted integral ideal generation is separate. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.ResidueChartLocalization
universe u v w
variable (A : Type u) (k : Type v) (E : Type w)
  [CommRing A] [CommRing k] [CommRing E] [Algebra A k] [Algebra A E]
variable (u : E)
attribute [local instance] Algebra.TensorProduct.rightAlgebra

abbrev Reduced := k ⊗[A] E
abbrev IntegralOpen := Localization.Away u
abbrev ResidueOpen := Localization.Away (algebraMap E (Reduced A k E) u)
abbrev ChangedOpen := k ⊗[A] IntegralOpen E u

/-- The integral coordinate map into the localized residue chart. -/
def coordinates : E →ₐ[A] ResidueOpen A k E u :=
  (IsScalarTower.toAlgHom A (Reduced A k E) (ResidueOpen A k E u)).comp
    Algebra.TensorProduct.includeRight

theorem coordinates_unit : IsUnit (coordinates A k E u u) := by
  change IsUnit (algebraMap (Reduced A k E) (ResidueOpen A k E u) (algebraMap E (Reduced A k E) u))
  exact IsLocalization.Away.algebraMap_isUnit (S := ResidueOpen A k E u) _

/-- Extend the same integral coordinates to the integral open. -/
def integralMap : IntegralOpen E u →ₐ[A] ResidueOpen A k E u :=
  IsLocalization.liftAlgHom (A := A) (R := E) (S := IntegralOpen E u) (P := ResidueOpen A k E u) (M := Submonoid.powers u) (f := coordinates A k E u)
    (by rintro ⟨_, n, rfl⟩; rw [map_pow]; exact (coordinates_unit A k E u).pow n)

theorem integralMap_apply (x : E) :
    integralMap A k E u (algebraMap E (IntegralOpen E u) x) =
      algebraMap (Reduced A k E) (ResidueOpen A k E u) (algebraMap E (Reduced A k E) x) := by
  change IsLocalization.lift _ (algebraMap E (IntegralOpen E u) x) = coordinates A k E u x
  exact IsLocalization.lift_eq _ x

/-- Tensor the integral localization map, with its k-algebra structure. -/
def coefficientMap : Reduced A k E →ₐ[k] ChangedOpen A k E u :=
  Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom A E (IntegralOpen E u))

theorem coefficientMap_unit :
    IsUnit (coefficientMap A k E u (algebraMap E (Reduced A k E) u)) := by
  change IsUnit (1 ⊗ₜ[A] algebraMap E (IntegralOpen E u) u)
  exact (IsLocalization.Away.algebraMap_isUnit u).map
    (Algebra.TensorProduct.includeRight : IntegralOpen E u →ₐ[A] ChangedOpen A k E u)

/-- From the localized residue chart to scalar change of the integral open. -/
def forward : ResidueOpen A k E u →ₐ[k] ChangedOpen A k E u :=
  IsLocalization.liftAlgHom (A := k) (R := Reduced A k E) (S := ResidueOpen A k E u)
    (M := Submonoid.powers (algebraMap E (Reduced A k E) u))
    (f := coefficientMap A k E u)
    (by rintro ⟨_, n, rfl⟩; rw [map_pow]; exact (coefficientMap_unit A k E u).pow n)

theorem forward_apply (z : Reduced A k E) :
    forward A k E u (algebraMap (Reduced A k E) (ResidueOpen A k E u) z) =
      coefficientMap A k E u z := IsLocalization.lift_eq _ _

/-- The inverse uses the same extended integral coordinates. -/
def backward : ChangedOpen A k E u →ₐ[k] ResidueOpen A k E u :=
  Algebra.TensorProduct.lift (Algebra.ofId k _) (integralMap A k E u)
    (fun _ _ => Commute.all _ _)

theorem backward_tmul (t : k) (x : IntegralOpen E u) :
    backward A k E u (t ⊗ₜ[A] x) = algebraMap k (ResidueOpen A k E u) t * integralMap A k E u x :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem backward_forward : (backward A k E u).comp (forward A k E u) = AlgHom.id k _ := by
  apply IsLocalization.algHom_ext (R := k) (A := Reduced A k E)
    (L := ResidueOpen A k E u) (Submonoid.powers (algebraMap E (Reduced A k E) u))
  apply Algebra.TensorProduct.ext'
  intro t x
  change backward A k E u (forward A k E u
    (algebraMap (Reduced A k E) (ResidueOpen A k E u) (t ⊗ₜ[A] x))) = _
  rw [forward_apply]
  change backward A k E u (t ⊗ₜ[A] algebraMap E (IntegralOpen E u) x) = _
  rw [backward_tmul, integralMap_apply]
  change algebraMap k (ResidueOpen A k E u) t *
    algebraMap (Reduced A k E) (ResidueOpen A k E u) (1 ⊗ₜ[A] x) =
      algebraMap (Reduced A k E) (ResidueOpen A k E u) (t ⊗ₜ[A] x)
  rw [IsScalarTower.algebraMap_apply k (Reduced A k E) (ResidueOpen A k E u), ← map_mul]
  apply congrArg (algebraMap (Reduced A k E) (ResidueOpen A k E u))
  have hscalar : algebraMap k (Reduced A k E) t = (t ⊗ₜ[A] (1 : E)) := rfl
  have hmul : (t ⊗ₜ[A] (1 : E)) * ((1 : k) ⊗ₜ[A] x) = t ⊗ₜ[A] x := by
    simpa only [mul_one, one_mul] using
      (Algebra.TensorProduct.tmul_mul_tmul (R := A) t (1 : k) (1 : E) x)
  exact (congrArg (fun z : Reduced A k E => z * ((1 : k) ⊗ₜ[A] x)) hscalar).trans hmul

theorem forward_backward : (forward A k E u).comp (backward A k E u) = AlgHom.id k _ := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply IsLocalization.algHom_ext (R := A) (A := E) (L := IntegralOpen E u) (Submonoid.powers u)
    apply AlgHom.ext
    intro x
    change forward A k E u (backward A k E u (1 ⊗ₜ[A] algebraMap E (IntegralOpen E u) x)) = _
    rw [backward_tmul, map_one, one_mul, integralMap_apply, forward_apply]
    rfl

/-- K-algebra equivalence. No flat/domain/smoothness/nonzero premise. -/
def equiv : ResidueOpen A k E u ≃ₐ[k] ChangedOpen A k E u :=
  AlgEquiv.ofAlgHom (forward A k E u) (backward A k E u)
    (forward_backward A k E u) (backward_forward A k E u)

theorem equiv_apply (t : k) (x : E) :
    equiv A k E u (algebraMap (Reduced A k E) (ResidueOpen A k E u) (t ⊗ₜ[A] x)) =
      t ⊗ₜ[A] algebraMap E (IntegralOpen E u) x := by
  change forward A k E u _ = _
  rw [forward_apply]
  rfl

theorem equiv_symm_apply (t : k) (x : E) :
    (equiv A k E u).symm (t ⊗ₜ[A] algebraMap E (IntegralOpen E u) x) =
      algebraMap (Reduced A k E) (ResidueOpen A k E u) (t ⊗ₜ[A] x) := by
  apply (equiv A k E u).injective
  rw [AlgEquiv.apply_symm_apply, equiv_apply]

end LocalDensityMass.ResidueChartLocalization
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
@[reducible] def residueLocalizationClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def residueLocalizationClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def residueLocalizationClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def residueLocalizationClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance residueLocalizationClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def residueLocalizationQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def residueLocalizationAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def residueLocalizationCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def residueLocalizationCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def residueLocalizationCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def residueLocalizationCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

@[reducible] def residueLocalizationCoordinateRing (u : Ambient G a c) :
    CommRing (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def residueLocalizationCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def residueLocalizationCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra
local instance residueLocalizationCoordinateTower (u : Ambient G a c) :
    IsScalarTower A k (k ⊗[A] CoordinateAmbient G a c u) :=
  TensorProduct.isScalarTower_left
local instance residueLocalizationResidueAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) : Algebra (k ⊗[A] Ambient G a c) (localResidueExtension G a c k hk u).Ring :=
  inferInstanceAs (Algebra (k ⊗[A] Ambient G a c)
    (Localization.Away (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)))

/-- The further residue ring is scalar change of the integral open. -/
def residueLocalizationEquiv (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    (localResidueExtension G a c k hk u).Ring ≃ₐ[k] k ⊗[A] CoordinateAmbient G a c u :=
  ResidueChartLocalization.equiv A k (Ambient G a c) u

theorem residueLocalizationEquiv_apply (hk : Function.Surjective (algebraMap A k))
    (u x : Ambient G a c) :
    residueLocalizationEquiv G a c k hk u
      (algebraMap (k ⊗[A] Ambient G a c) (localResidueExtension G a c k hk u).Ring
        (1 ⊗ₜ[A] x)) =
      1 ⊗ₜ[A] algebraMap (Ambient G a c) (CoordinateAmbient G a c u) x :=
  ResidueChartLocalization.equiv_apply A k (Ambient G a c) u 1 x

/-- The center normalization uses the proved equality of the same element. -/
def residueCenterEquiv (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    LocalizedConormalExtension.Target (residueCenterExtension G a c k hk)
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u) ≃ₐ[Localized G a c k (AlgebraicClosure k)]
        CoordinateCenter G a c k u := by
  change Localization.Away _ ≃ₐ[_] Localization.Away _
  rw [reducedElement_point G a c k hk u]

/-- The point on scalar change of the integral open, transported through
the two constructed equivalences. -/
def changedResiduePoint (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    k ⊗[A] CoordinateAmbient G a c u →ₐ[k] CoordinateCenter G a c k u :=
  ((residueCenterEquiv G a c k hk u).restrictScalars k).toAlgHom.comp
    ((LocalizedConormalExtension.point (residueCenterExtension G a c k hk)
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)).comp
      (residueLocalizationEquiv G a c k hk u).symm.toAlgHom)

theorem changedResiduePoint_surjective (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) : Function.Surjective (changedResiduePoint G a c k hk u) :=
  (residueCenterEquiv G a c k hk u).surjective.comp
    ((LocalizedConormalExtension.point_surjective _ _).comp
      (residueLocalizationEquiv G a c k hk u).symm.surjective)

/-- The literal integral coordinate point is retained on the entire integral open. -/
theorem changedResiduePoint_includeRight (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) :
    ((changedResiduePoint G a c k hk u).restrictScalars A).comp
      Algebra.TensorProduct.includeRight = localCoordinates G a c k u := by
  apply IsLocalization.algHom_ext (R := A) (A := Ambient G a c)
    (L := CoordinateAmbient G a c u) (Submonoid.powers u)
  apply AlgHom.ext
  intro x
  change residueCenterEquiv G a c k hk u
    (LocalizedConormalExtension.point (residueCenterExtension G a c k hk)
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)
      ((ResidueChartLocalization.equiv A k (Ambient G a c) u).symm
        (1 ⊗ₜ[A] algebraMap (Ambient G a c) (CoordinateAmbient G a c u) x))) = _
  rw [ResidueChartLocalization.equiv_symm_apply]
  change residueCenterEquiv G a c k hk u
    (LocalizedConormalExtension.point (residueCenterExtension G a c k hk)
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)
      (algebraMap (residueCenterExtension G a c k hk).Ring
        (LocalizedConormalExtension.Ring (residueCenterExtension G a c k hk)
          (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u))
        (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) x))) =
    localCoordinates G a c k u (algebraMap (Ambient G a c) (CoordinateAmbient G a c u) x)
  have hp := LocalizedConormalExtension.point_apply (residueCenterExtension G a c k hk)
    (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)
    (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) x)
  refine (congrArg (residueCenterEquiv G a c k hk u) hp).trans ?_
  rw [(residueCenterEquiv G a c k hk u).commutes]
  rw [reducedElement_point G a c k hk x, localCoordinates_apply G a c k u x]

/-- Consequently this is the canonical scalar extension of the integral
coordinate point, not merely an abstract surjection. -/
theorem changedResiduePoint_eq (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    changedResiduePoint G a c k hk u =
      Algebra.TensorProduct.lift (Algebra.ofId k _) (localCoordinates G a c k u)
        (fun _ _ => Commute.all _ _) := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · rw [Algebra.TensorProduct.lift_comp_includeRight]
    exact changedResiduePoint_includeRight G a c k hk u

/-- The two points agree through the same ring and center equivalences. -/
theorem changedResiduePoint_equiv (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (z : (localResidueExtension G a c k hk u).Ring) :
    changedResiduePoint G a c k hk u (residueLocalizationEquiv G a c k hk u z) =
      residueCenterEquiv G a c k hk u
        (LocalizedConormalExtension.point (residueCenterExtension G a c k hk)
          (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u) z) := by
  change residueCenterEquiv G a c k hk u
    (LocalizedConormalExtension.point _ _
      ((residueLocalizationEquiv G a c k hk u).symm (residueLocalizationEquiv G a c k hk u z))) = _
  rw [AlgEquiv.symm_apply_apply]

/-- This computes the entire kernel preimage, with no nonzero-open premise. -/
theorem changedResiduePoint_kernel (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) :
    (RingHom.ker (changedResiduePoint G a c k hk u).toRingHom).comap
      (residueLocalizationEquiv G a c k hk u).toRingHom =
        (localResidueExtension G a c k hk u).ker := by
  ext z
  change changedResiduePoint G a c k hk u (residueLocalizationEquiv G a c k hk u z) = 0 ↔ _
  rw [changedResiduePoint_equiv]
  exact (residueCenterEquiv G a c k hk u).injective.eq_iff' (map_zero _)

omit [CategoryTheory.GrpObj (affine (A := A) B)] in
theorem changedResidueAmbient_smooth (u : Ambient G a c) :
    Algebra.Smooth k (k ⊗[A] CoordinateAmbient G a c u) := by
  letI := coordinateAmbient_smooth G a c u
  infer_instance


variable [Algebra.FiniteType A B] [Fintype k]
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- Concrete identity-compatible scalar-change chart conclusion. Its maps,
equivalence and complete kernel correspondence are constructed internally. -/
def TensorResidueNeighborhood (hk : Function.Surjective (algebraMap A k)) : Prop :=
  ∃ u : Ambient G a c, IsUnit (chartCounit G a c hε u) ∧
    ambientCoordinates G a c k (AlgebraicClosure k) u ∉ identityPrime G a c k hε ∧
    Algebra.Smooth k (k ⊗[A] CoordinateAmbient G a c u) ∧
    Function.Surjective (changedResiduePoint G a c k hk u) ∧
    ((changedResiduePoint G a c k hk u).restrictScalars A).comp
      Algebra.TensorProduct.includeRight = localCoordinates G a c k u ∧
    (RingHom.ker (changedResiduePoint G a c k hk u).toRingHom).comap
      (residueLocalizationEquiv G a c k hk u).toRingHom =
        (localResidueExtension G a c k hk u).ker

theorem tensorResidueNeighborhood_exists (hk : Function.Surjective (algebraMap A k))
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x) :
    TensorResidueNeighborhood G a c k hε hk := by
  obtain ⟨u, hu, hp, _, _, _, _⟩ := localResidueNeighborhood_exists G a c k hε hk hreflect
  exact ⟨u, hu, hp, changedResidueAmbient_smooth G a c k u,
    changedResiduePoint_surjective G a c k hk u,
    changedResiduePoint_includeRight G a c k hk u,
    changedResiduePoint_kernel G a c k hk u⟩

end LocalDensityMass.IdentityJacobianChart.Center



namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every stage derives the same identity-compatible scalar-change
chart, coordinate point and entire kernel correspondence. The selected
conormal basis and integral counit unit are retained, without a supplied comparison. -/
theorem geometricDilatationStage_tensorResidueNeighborhood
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
      ∃ hε : IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))),
        Center.TensorResidueNeighborhood G a c κ hε D.reduction_surjective := by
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
  obtain ⟨r, a, c, _, _, hε, _⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  have hreflect : ∀ x : A, algebraMap A κ x ≠ 0 → IsUnit x := by
    intro x hx
    rw [← IsLocalRing.notMem_maximalIdeal,
      D.uniformizer_irreducible.maximalIdeal_eq, ← D.reduction_kernel]
    exact hx
  exact ⟨r, a, c, hε, Center.tensorResidueNeighborhood_exists G a c κ hε
    D.reduction_surjective hreflect⟩

end LocalDensityMass.BasedLattice
