import LocalDensityMass.Foundations.AffineGeometry.Morphisms.SpecialIdentityLocalization

/-! Counit-kernel completions. Krull separation derives injection for
noetherian local source rings without a domain hypothesis. Completion domainhood
and smoothness are not assumed or concluded. -/
noncomputable section
namespace LocalDensityMass.IdentityCompletion
universe u
variable {A R : Type u} [CommRing A] [Nontrivial A] [CommRing R] [Algebra A R]
variable (ε : R →ₐ[A] A)

/-- The augmentation ideal, distinct from the special maximal preimage. -/
def pointIdeal : Ideal R := RingHom.ker ε.toRingHom

abbrev Ring := AdicCompletion (pointIdeal ε) R

/-- The canonical map retains the scalar action. -/
def coefficient : R →ₐ[A] Ring ε := IsScalarTower.toAlgHom A R (Ring ε)

omit [Nontrivial A] in
@[simp] theorem coefficient_apply (r : R) :
    coefficient ε r = AdicCompletion.of (pointIdeal ε) R r := rfl

/-- The completed counit projects through the entire augmentation quotient. -/
def counit : Ring ε →ₐ[A] A :=
  AdicCompletion.kerProj (SpecialIdentity.counit_surjective ε)

omit [Nontrivial A] in
@[simp] theorem counit_coefficient (r : R) : counit ε (coefficient ε r) = ε r :=
  AdicCompletion.kerProj_of _ _

omit [Nontrivial A] in
/-- The entire completed point retains every counit value. -/
theorem point_square : (counit ε).comp (coefficient ε) = ε := by
  ext r
  exact counit_coefficient ε r

/-- Noetherian local Krull separation applies at the counit kernel. -/
theorem hausdorff [IsNoetherianRing R] [IsLocalRing R] :
    IsHausdorff (pointIdeal ε) R := by
  constructor
  intro r hr
  have hx : r ∈ ⨅ n : ℕ, pointIdeal ε ^ n := by
    rw [Submodule.mem_iInf]
    intro n
    simpa [Ideal.smul_top_eq_map] using (SModEq.sub_mem.mp (hr n))
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing (pointIdeal ε) (RingHom.ker_ne_top ε.toRingHom),
    Ideal.mem_bot] at hx

/-- The source-to-completion map is injective before domainhood is known. -/
theorem coefficient_injective [IsNoetherianRing R] [IsLocalRing R] :
    Function.Injective (coefficient ε) := by
  letI := hausdorff ε
  exact AdicCompletion.of_injective (pointIdeal ε) R

/-- All nonzero source elements have nonzero completed coefficients. -/
theorem coefficient_ne_zero [IsNoetherianRing R] [IsLocalRing R]
    {r : R} (hr : r ≠ 0) : coefficient ε r ≠ 0 := by
  intro h
  exact hr ((coefficient_injective ε) (h.trans (map_zero _).symm))

/-- Domainhood of this exact completion would reflect to the local ring.
It is an explicit conditional hypothesis, not a consequence of separation. -/
theorem domain_of_completion [IsNoetherianRing R] [IsLocalRing R] [IsDomain (Ring ε)] :
    IsDomain R :=
  (coefficient_injective ε).isDomain (coefficient ε)

omit [Nontrivial A] in
/-- Formal smoothness lifts every point map to an adic completion,
with equality of the entire first-coordinate map. -/
theorem exists_lift [Algebra.FormallySmooth A R]
    {S : Type u} [CommRing S] [Algebra A S] (I : Ideal S) (f : R →ₐ[A] S ⧸ I) :
    ∃ g : R →ₐ[A] AdicCompletion I S,
      ((AdicCompletion.evalOneₐ I).restrictScalars A).comp g = f :=
  Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq f

end LocalDensityMass.IdentityCompletion
