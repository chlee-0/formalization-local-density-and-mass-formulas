import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupGammaUnitFibre
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! The whole-kernel dimension comparison at the rational units.
The local formula uses the EXTENDED TARGET maximal ideal, without radicalizing
it or substituting the source maximal ideal. Global-versus-unit dimension for
whole finite-type groups is a separate obligation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace LocalDensityMass.FlatLocalDimension
variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  [IsNoetherianRing R] [IsNoetherianRing S]

/-- Flat local dimension addition for the entire closed fibre (Stacks 00ON). -/
theorem dimension_add (α : R →+* S) [IsLocalHom α] (hflat : α.Flat) :
    ringKrullDim S = ringKrullDim R +
      ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map α) := by
  letI : Algebra R S := α.toAlgebra
  letI : Module.Flat R S := RingHom.flat_algebraMap_iff.mp hflat
  let p := IsLocalRing.maximalIdeal R
  let P := IsLocalRing.maximalIdeal S
  let I := p.map α
  letI : P.LiesOver p := ⟨(IsLocalRing.maximalIdeal_comap α).symm⟩
  letI : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (IsLocalRing.map_maximalIdeal_lt_top α).ne
  letI : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  letI : IsLocalRing (S ⧸ I) := IsLocalRing.of_surjective
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P
  have hP : P.map (Ideal.Quotient.mk I) = IsLocalRing.maximalIdeal (S ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  change P.height = p.height + (P.map (Ideal.Quotient.mk I)).height at h
  rw [hP] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast h

/-- A Noetherian local ring has a finite nonnegative dimension. -/
theorem exists_nat_dimension (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : ∃ n : ℕ, ringKrullDim R = (n : WithBot ENat) := by
  refine ⟨(IsLocalRing.maximalIdeal R).height.toNat, ?_⟩
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact congrArg (fun n : ENat => (n : WithBot ENat))
    (ENat.natCast_toNat_eq_self.mpr Ideal.height_ne_top_of_isPrime).symm

/-- Addition is an equality of finite natural numbers before any subtraction. -/
theorem exists_nat_dimensions (α : R →+* S) [IsLocalHom α] (hflat : α.Flat) :
    ∃ r s t : ℕ, ringKrullDim R = (r : WithBot ENat) ∧
      ringKrullDim S = (s : WithBot ENat) ∧
      ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map α) = (t : WithBot ENat) ∧
      s = r + t := by
  let I := (IsLocalRing.maximalIdeal R).map α
  letI : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (IsLocalRing.map_maximalIdeal_lt_top α).ne
  letI : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  letI : IsLocalRing (S ⧸ I) := IsLocalRing.of_surjective
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨r, hr⟩ := exists_nat_dimension R
  obtain ⟨s, hs⟩ := exists_nat_dimension S
  obtain ⟨t, ht⟩ := exists_nat_dimension (S ⧸ I)
  refine ⟨r, s, t, hr, hs, ht, ?_⟩
  have h := dimension_add α hflat
  rw [hr, hs, ht] at h
  exact_mod_cast h
end LocalDensityMass.FlatLocalDimension

namespace LocalDensityMass.GroupGammaUnitFibre
universe u
variable {k : Type u} [Field k]
variable (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]

/-- The Gamma kernel point is the image of the scheme unit. -/
theorem unitGammaPoint : G.left.isoSpec.hom
    ((unitPoint G).left (UnitFibreScheme.fieldPoint (k := k))) =
      (⟨RationalIdentity.pointIdeal (counit G), inferInstance⟩ :
        PrimeSpectrum (NaiveOrthogonal.globalRing G)) := by
  have h := congrArg (fun g : Spec (CommRingCat.of k) ⟶
    Spec (CommRingCat.of (NaiveOrthogonal.globalRing G)) =>
      g (UnitFibreScheme.fieldPoint (k := k))) (counit_spec G)
  have hp : Spec.map (CommRingCat.ofHom (counit G).toRingHom)
      (UnitFibreScheme.fieldPoint (k := k)) =
      (⟨RationalIdentity.pointIdeal (counit G), inferInstance⟩ :
        PrimeSpectrum (NaiveOrthogonal.globalRing G)) := by
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro r
    rfl
  exact h.symm.trans hp

/-- Both maps identify the Gamma counit localization with the
group scheme stalk at its unit, with no scalar-action certificate. -/
def unitStalkEquiv : RationalIdentity.PointRing (counit G) ≃+*
    G.left.presheaf.stalk ((unitPoint G).left (UnitFibreScheme.fieldPoint (k := k))) := by
  let x : G.left := (unitPoint G).left (UnitFibreScheme.fieldPoint (k := k))
  let q : PrimeSpectrum (NaiveOrthogonal.globalRing G) :=
    ⟨RationalIdentity.pointIdeal (counit G), inferInstance⟩
  let e := (asIso (G.left.isoSpec.hom.stalkMap x)).commRingCatIsoToRingEquiv
  exact (StructureSheaf.stalkIso (NaiveOrthogonal.globalRing G) q).toRingEquiv.trans
    (((Spec (CommRingCat.of (NaiveOrthogonal.globalRing G))).presheaf.stalkCongr
      (.of_eq (unitGammaPoint G).symm)).commRingCatIsoToRingEquiv.trans e)

/-- Noetherian Γ ring, derived from the finite-type structure. -/
theorem global_noetherian [LocallyOfFiniteType G.hom] :
    IsNoetherianRing (NaiveOrthogonal.globalRing G) := by
  letI := ComponentAffine.globalFiniteType G
  exact Algebra.FiniteType.isNoetherianRing k _

/-- The same Γ counit localization is Noetherian. -/
theorem point_noetherian [LocallyOfFiniteType G.hom] :
    IsNoetherianRing (RationalIdentity.PointRing (counit G)) := by
  letI := global_noetherian G
  infer_instance

variable {G} {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] [IsAffine H.left]
variable (f : G ⟶ H) [IsMonHom f]
variable [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]

/-- Local dimension addition for the whole-kernel unit stalk. Both Γ
rings, localness and flatness are derived from the groups and same f. -/
theorem kernelUnitStalk_dimension_add (hflat : Flat f.left) :
    ringKrullDim (RationalIdentity.PointRing (counit G)) =
      ringKrullDim (RationalIdentity.PointRing (counit H)) +
      ringKrullDim ((kernel f).left.presheaf.stalk
        ((kernelUnit f).left (UnitFibreScheme.fieldPoint (k := k)))) := by
  letI := point_noetherian G
  letI := point_noetherian H
  letI := localComparison_isLocalHom f
  have h := FlatLocalDimension.dimension_add (localComparison f).toRingHom
    (localComparison_flat f hflat)
  have he := ringKrullDim_eq_of_ringEquiv (kernelUnitStalkEquiv f)
  exact h.trans (congrArg (fun d => ringKrullDim
    (RationalIdentity.PointRing (counit H)) + d) he)

/-- All three unit-local dimensions are finite nonnegative numbers,
and their addition holds in ℕ, with the whole kernel retained. -/
theorem kernelUnitStalk_nat_dimensions (hflat : Flat f.left) :
    ∃ g h t : ℕ,
      ringKrullDim (RationalIdentity.PointRing (counit G)) = (g : WithBot ENat) ∧
      ringKrullDim (RationalIdentity.PointRing (counit H)) = (h : WithBot ENat) ∧
      ringKrullDim ((kernel f).left.presheaf.stalk
        ((kernelUnit f).left (UnitFibreScheme.fieldPoint (k := k)))) = (t : WithBot ENat) ∧
      g = h + t := by
  letI := point_noetherian G
  letI := point_noetherian H
  letI := localComparison_isLocalHom f
  obtain ⟨h, g, t, hh, hg, ht, hgt⟩ := FlatLocalDimension.exists_nat_dimensions
    (localComparison f).toRingHom (localComparison_flat f hflat)
  exact ⟨g, h, t, hg, hh, (ringKrullDim_eq_of_ringEquiv
    (kernelUnitStalkEquiv f)).symm.trans ht, hgt⟩
/-- The same additive formula at the units of all three schemes; Gamma localizations are transported by their stalk maps. -/
theorem kernel_nativeUnitStalk_dimension_add (hflat : Flat f.left) :
    ringKrullDim (G.left.presheaf.stalk
        ((unitPoint G).left (UnitFibreScheme.fieldPoint (k := k)))) =
      ringKrullDim (H.left.presheaf.stalk
        ((unitPoint H).left (UnitFibreScheme.fieldPoint (k := k)))) +
      ringKrullDim ((kernel f).left.presheaf.stalk
        ((kernelUnit f).left (UnitFibreScheme.fieldPoint (k := k)))) := by
  have h := kernelUnitStalk_dimension_add f hflat
  rw [ringKrullDim_eq_of_ringEquiv (unitStalkEquiv G),
    ringKrullDim_eq_of_ringEquiv (unitStalkEquiv H)] at h
  exact h

/-- Group-unit and whole kernel-unit dimensions are finite nonnegative
integers with their additive equality, before any subtraction. -/
theorem kernel_nativeUnitStalk_nat_dimensions (hflat : Flat f.left) :
    ∃ g h t : ℕ,
      ringKrullDim (G.left.presheaf.stalk
        ((unitPoint G).left (UnitFibreScheme.fieldPoint (k := k)))) = (g : WithBot ENat) ∧
      ringKrullDim (H.left.presheaf.stalk
        ((unitPoint H).left (UnitFibreScheme.fieldPoint (k := k)))) = (h : WithBot ENat) ∧
      ringKrullDim ((kernel f).left.presheaf.stalk
        ((kernelUnit f).left (UnitFibreScheme.fieldPoint (k := k)))) = (t : WithBot ENat) ∧
      g = h + t := by
  obtain ⟨g, h, t, hg, hh, ht, hgt⟩ := kernelUnitStalk_nat_dimensions f hflat
  exact ⟨g, h, t, (ringKrullDim_eq_of_ringEquiv (unitStalkEquiv G)).symm.trans hg,
    (ringKrullDim_eq_of_ringEquiv (unitStalkEquiv H)).symm.trans hh, ht, hgt⟩

end LocalDensityMass.GroupGammaUnitFibre
