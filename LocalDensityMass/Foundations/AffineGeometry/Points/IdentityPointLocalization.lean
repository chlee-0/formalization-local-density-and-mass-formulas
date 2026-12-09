import LocalDensityMass.Foundations.AffineGeometry.Morphisms.SpecialIdentityLocalization

/-! Inverting an element with unit counit preserves the same special
identity local ring, all coefficients, and the entire base-counit. -/
noncomputable section
namespace LocalDensityMass.SpecialIdentity
universe u
variable {A R : Type u} [CommRing A] [IsLocalRing A] [CommRing R] [Algebra A R]
variable (ε : R →ₐ[A] A) (r : R) (hr : IsUnit (ε r))

/-- The local counit reflects unit values because its maximal preimage is exact. -/
theorem localCounit_reflects_unit (z : PointRing ε) (hz : IsUnit (localCounit ε z)) : IsUnit z := by
  by_contra h
  have hm : z ∈ IsLocalRing.maximalIdeal (PointRing ε) := by
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using h
  rw [← localCounit_maximal ε] at hm
  have hn : ¬ localCounit ε z ∈ IsLocalRing.maximalIdeal A := by
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using not_not.mpr hz
  exact hn hm

/-- Away coefficients extend into the identity ring. -/
def awayToPoint : Localization.Away r →ₐ[A] PointRing ε :=
  IsLocalization.liftAlgHom (M := Submonoid.powers r)
    (f := IsScalarTower.toAlgHom A R (PointRing ε)) (by
      rintro ⟨_, n, rfl⟩
      change IsUnit (algebraMap R (PointRing ε) (r ^ n))
      rw [map_pow]
      apply IsUnit.pow
      apply localCounit_reflects_unit ε
      simpa only [localCounit_algebraMap] using hr)

@[simp] theorem awayToPoint_coefficient (x : R) :
    awayToPoint ε r hr (algebraMap R (Localization.Away r) x) = algebraMap R (PointRing ε) x :=
  IsLocalization.lift_eq _ _

variable (η : Localization.Away r →ₐ[A] A)
  (hη : η.comp (IsScalarTower.toAlgHom A R (Localization.Away r)) = ε)
include hη

/-- The entire point square holds through the same away map. -/
theorem awayToPoint_point : (localCounit ε).comp (awayToPoint ε r hr) = η := by
  apply IsLocalization.algHom_ext (W := Submonoid.powers r)
  apply AlgHom.ext
  intro x
  change localCounit ε (awayToPoint ε r hr (algebraMap R (Localization.Away r) x)) =
    η (algebraMap R (Localization.Away r) x)
  rw [awayToPoint_coefficient, localCounit_algebraMap]
  exact (DFunLike.congr_fun hη x).symm

/-- The inverse extends all special denominators using their counit units. -/
def awayPointInverse : PointRing η →ₐ[A] PointRing ε :=
  IsLocalization.liftAlgHom (M := (pointIdeal η).primeCompl) (f := awayToPoint ε r hr) (by
    intro s
    apply localCounit_reflects_unit ε
    have he := DFunLike.congr_fun (awayToPoint_point ε r hr η hη) (s : Localization.Away r)
    change localCounit ε (awayToPoint ε r hr s) = η s at he
    rw [he]
    exact denominator_unit η s)

@[simp] theorem awayPointInverse_coefficient (x : Localization.Away r) :
    awayPointInverse ε r hr η hη (algebraMap _ (PointRing η) x) = awayToPoint ε r hr x :=
  IsLocalization.lift_eq _ _

/-- Both comparisons compose to identity on the special point ring. -/
theorem awayPointInverse_forward :
    (awayPointInverse ε r hr η hη).comp
      (comparison ε η (IsScalarTower.toAlgHom A R (Localization.Away r)) hη) = AlgHom.id A _ := by
  apply IsLocalization.algHom_ext (W := (pointIdeal ε).primeCompl)
  apply AlgHom.ext
  intro x
  change awayPointInverse ε r hr η hη
    (comparison ε η _ hη (algebraMap R (PointRing ε) x)) = algebraMap R (PointRing ε) x
  rw [comparison_algebraMap, awayPointInverse_coefficient]
  exact awayToPoint_coefficient ε r hr x

/-- The forward map also inverts the inverse on all localized coefficients. -/
theorem awayPointForward_coefficient :
    (comparison ε η (IsScalarTower.toAlgHom A R (Localization.Away r)) hη).comp
      (awayToPoint ε r hr) = IsScalarTower.toAlgHom A (Localization.Away r) (PointRing η) := by
  apply IsLocalization.algHom_ext (W := Submonoid.powers r)
  apply AlgHom.ext
  intro x
  change comparison ε η _ hη (awayToPoint ε r hr (algebraMap R (Localization.Away r) x)) =
    algebraMap (Localization.Away r) (PointRing η) (algebraMap R (Localization.Away r) x)
  rw [awayToPoint_coefficient, comparison_algebraMap]
  rfl

/-- Both comparisons compose to identity on the retained localized special point ring. -/
theorem awayPointForward_inverse :
    (comparison ε η (IsScalarTower.toAlgHom A R (Localization.Away r)) hη).comp
      (awayPointInverse ε r hr η hη) = AlgHom.id A _ := by
  apply IsLocalization.algHom_ext (W := (pointIdeal η).primeCompl)
  apply AlgHom.ext
  intro x
  change comparison ε η _ hη (awayPointInverse ε r hr η hη (algebraMap _ (PointRing η) x)) =
    algebraMap _ (PointRing η) x
  rw [awayPointInverse_coefficient]
  exact DFunLike.congr_fun (awayPointForward_coefficient ε r hr η hη) x

/-- The identity localization equivalence preserves the forward comparison. -/
def awayPointEquiv : PointRing ε ≃ₐ[A] PointRing η :=
  AlgEquiv.ofAlgHom (comparison ε η (IsScalarTower.toAlgHom A R (Localization.Away r)) hη)
    (awayPointInverse ε r hr η hη) (awayPointForward_inverse ε r hr η hη)
    (awayPointInverse_forward ε r hr η hη)

@[simp] theorem awayPointEquiv_coefficient (x : R) :
    awayPointEquiv ε r hr η hη (algebraMap R (PointRing ε) x) =
      algebraMap (Localization.Away r) (PointRing η) (algebraMap R (Localization.Away r) x) :=
  comparison_algebraMap ε η (IsScalarTower.toAlgHom A R (Localization.Away r)) hη x

/-- The entire A-counit is preserved by the true point equivalence. -/
theorem awayPointEquiv_point : (localCounit η).comp (awayPointEquiv ε r hr η hη).toAlgHom = localCounit ε :=
  comparison_point ε η (IsScalarTower.toAlgHom A R (Localization.Away r)) hη

end LocalDensityMass.SpecialIdentity
