import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GenericIdentityLocalization
import Mathlib.RingTheory.Localization.Ideal

/-! The whole quotient fibre at a rational identity commutes with localization.
The ideal is retained exactly; neither its radical nor the source maximal ideal
is substituted. Flatness and smoothness are unnecessary for this comparison. -/
noncomputable section
namespace LocalDensityMass.RationalIdentity
universe u
variable {K B C : Type u} [Field K] [CommRing B] [CommRing C]
  [Algebra K B] [Algebra K C]
variable (η : B →ₐ[K] K) (I : Ideal B) (hI : I ≤ pointIdeal η)

/-- The counit on the whole quotient, including all nilpotents. -/
def quotientCounit : B ⧸ I →ₐ[K] K := Ideal.Quotient.liftₐ I η hI

@[simp] theorem quotientCounit_coefficient (b : B) :
    quotientCounit η I hI (Ideal.Quotient.mk I b) = η b := rfl

/-- Every denominator of the quotient point comes from a denominator. -/
theorem quotient_denominators :
    Algebra.algebraMapSubmonoid (B ⧸ I) (pointIdeal η).primeCompl =
      (pointIdeal (quotientCounit η I hI)).primeCompl := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨b, hx, rfl⟩

include hI in
/-- The localized counit kills the mapped whole fibre ideal. -/
theorem localQuotientIdeal_le :
    I.map (algebraMap B (PointRing η)) ≤ pointIdeal (localCounit η) := by
  rw [Ideal.map_le_iff_le_comap]
  intro b hb
  change localCounit η (algebraMap B (PointRing η) b) = 0
  rw [localCounit_algebraMap]
  exact hI hb

/-- The local counit descends through the whole extended ideal. -/
def localQuotientCounit :
    PointRing η ⧸ I.map (algebraMap B (PointRing η)) →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (localCounit η) (localQuotientIdeal_le η I hI)

@[simp] theorem localQuotientCounit_coefficient (z : PointRing η) :
    localQuotientCounit η I hI (Ideal.Quotient.mk _ z) = localCounit η z := rfl

/-- The canonical quotient action retains the base-scalar tower. -/
theorem localQuotient_scalarTower :
    IsScalarTower K (B ⧸ I) (PointRing η ⧸ I.map (algebraMap B (PointRing η))) :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change Ideal.Quotient.mk _ (algebraMap K (PointRing η) a) =
      Ideal.Quotient.mk _ (algebraMap B (PointRing η) (algebraMap K B a))
    rw [IsScalarTower.algebraMap_apply K B (PointRing η)])

attribute [local instance] localQuotient_scalarTower

/-- The entire local ring of the whole quotient fibre; both maps are canonical. -/
def quotientPointEquiv :
    (PointRing η ⧸ I.map (algebraMap B (PointRing η))) ≃ₐ[K]
      PointRing (quotientCounit η I hI) := by
  letI : IsLocalization (pointIdeal (quotientCounit η I hI)).primeCompl
      (PointRing η ⧸ I.map (algebraMap B (PointRing η))) := by
    rw [← quotient_denominators η I hI]
    infer_instance
  exact (IsLocalization.algEquiv (pointIdeal (quotientCounit η I hI)).primeCompl
    (PointRing η ⧸ I.map (algebraMap B (PointRing η)))
    (PointRing (quotientCounit η I hI))).restrictScalars K

/-- Every coefficient is retained by the forward map. -/
@[simp] theorem quotientPointEquiv_coefficient (b : B) :
    quotientPointEquiv η I hI (Ideal.Quotient.mk _ (algebraMap B (PointRing η) b)) =
      algebraMap (B ⧸ I) (PointRing (quotientCounit η I hI)) (Ideal.Quotient.mk I b) := by
  letI : IsLocalization (pointIdeal (quotientCounit η I hI)).primeCompl
      (PointRing η ⧸ I.map (algebraMap B (PointRing η))) := by
    rw [← quotient_denominators η I hI]
    infer_instance
  exact (IsLocalization.algEquiv (pointIdeal (quotientCounit η I hI)).primeCompl
    (PointRing η ⧸ I.map (algebraMap B (PointRing η)))
    (PointRing (quotientCounit η I hI))).commutes (Ideal.Quotient.mk I b)

/-- The inverse retains every coefficient as well. -/
@[simp] theorem quotientPointEquiv_symm_coefficient (b : B) :
    (quotientPointEquiv η I hI).symm
      (algebraMap (B ⧸ I) (PointRing (quotientCounit η I hI)) (Ideal.Quotient.mk I b)) =
        Ideal.Quotient.mk _ (algebraMap B (PointRing η) b) := by
  rw [← quotientPointEquiv_coefficient η I hI b, AlgEquiv.symm_apply_apply]

/-- Fraction numerators and denominators survive the forward comparison. -/
theorem quotientPointEquiv_fraction (b : B) (s : (pointIdeal η).primeCompl) :
    quotientPointEquiv η I hI (Ideal.Quotient.mk _ (IsLocalization.mk' (PointRing η) b s)) *
      algebraMap (B ⧸ I) (PointRing (quotientCounit η I hI)) (Ideal.Quotient.mk I s) =
        algebraMap (B ⧸ I) (PointRing (quotientCounit η I hI)) (Ideal.Quotient.mk I b) := by
  have h := congrArg (fun z : PointRing η =>
    quotientPointEquiv η I hI (Ideal.Quotient.mk _ z))
    (IsLocalization.mk'_spec (PointRing η) b s)
  simpa only [map_mul, quotientPointEquiv_coefficient] using h

/-- The inverse retains the very same fraction numerator and denominator. -/
theorem quotientPointEquiv_symm_fraction (b : B) (s : (pointIdeal η).primeCompl) :
    (quotientPointEquiv η I hI).symm
      (IsLocalization.mk' (PointRing (quotientCounit η I hI)) (Ideal.Quotient.mk I b)
        (⟨Ideal.Quotient.mk I s, s.property⟩ :
          (pointIdeal (quotientCounit η I hI)).primeCompl)) *
      Ideal.Quotient.mk _ (algebraMap B (PointRing η) s) =
        Ideal.Quotient.mk _ (algebraMap B (PointRing η) b) := by
  have h := congrArg (quotientPointEquiv η I hI).symm
    (IsLocalization.mk'_spec (PointRing (quotientCounit η I hI)) (Ideal.Quotient.mk I b)
      (⟨Ideal.Quotient.mk I s, s.property⟩ : (pointIdeal (quotientCounit η I hI)).primeCompl))
  simpa only [map_mul, quotientPointEquiv_symm_coefficient] using h

/-- The forward comparison preserves the entire local counit. -/
theorem quotientPointEquiv_point :
    (localCounit (quotientCounit η I hI)).comp (quotientPointEquiv η I hI).toAlgHom =
      localQuotientCounit η I hI := by
  rw [← AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective K _)]
  apply IsLocalization.algHom_ext (W := (pointIdeal η).primeCompl)
  apply AlgHom.ext
  intro b
  change localCounit (quotientCounit η I hI)
    (quotientPointEquiv η I hI (Ideal.Quotient.mk _ (algebraMap B (PointRing η) b))) =
      localCounit η (algebraMap B (PointRing η) b)
  rw [quotientPointEquiv_coefficient, localCounit_algebraMap, localCounit_algebraMap]
  rfl

/-- The inverse comparison preserves the entire local counit. -/
theorem quotientPointEquiv_symm_point :
    (localQuotientCounit η I hI).comp (quotientPointEquiv η I hI).symm.toAlgHom =
      localCounit (quotientCounit η I hI) := by
  apply AlgHom.ext
  intro z
  have h := DFunLike.congr_fun (quotientPointEquiv_point η I hI)
    ((quotientPointEquiv η I hI).symm z)
  change localCounit (quotientCounit η I hI)
    (quotientPointEquiv η I hI ((quotientPointEquiv η I hI).symm z)) =
      localQuotientCounit η I hI ((quotientPointEquiv η I hI).symm z) at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

variable (ε : C →ₐ[K] K) (f : C →ₐ[K] B) (hf : η.comp f = ε)

include hf in
/-- The fibre ideal is the extended TARGET counit ideal. -/
theorem unitFibreIdeal_le : (pointIdeal ε).map f.toRingHom ≤ pointIdeal η := by
  rw [Ideal.map_le_iff_le_comap, ← pointIdeal_comap ε η f hf]

/-- Extending the target maximal ideal locally gives precisely the localized
whole fibre ideal, rather than the maximal ideal of the source local ring. -/
theorem unitFibre_localIdeal :
    (IsLocalRing.maximalIdeal (PointRing ε)).map (comparison ε η f hf).toRingHom =
      ((pointIdeal ε).map f.toRingHom).map (algebraMap B (PointRing η)) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (pointIdeal ε) (PointRing ε),
    Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro c
  exact comparison_algebraMap ε η f hf c

/-- The whole unit-fibre local ring is the source local ring modulo the
extended TARGET maximal ideal, with the target/comparison. -/
def unitFibreLocalEquiv :
    (PointRing η ⧸ (IsLocalRing.maximalIdeal (PointRing ε)).map
      (comparison ε η f hf).toRingHom) ≃ₐ[K]
      PointRing (quotientCounit η ((pointIdeal ε).map f.toRingHom)
        (unitFibreIdeal_le η ε f hf)) :=
  (Ideal.quotientEquivAlgOfEq K (unitFibre_localIdeal η ε f hf)).trans
    (quotientPointEquiv η ((pointIdeal ε).map f.toRingHom) (unitFibreIdeal_le η ε f hf))

/-- All source coefficients agree under the whole unit-fibre map. -/
@[simp] theorem unitFibreLocalEquiv_coefficient (b : B) :
    unitFibreLocalEquiv η ε f hf (Ideal.Quotient.mk _ (algebraMap B (PointRing η) b)) =
      algebraMap _ _ (Ideal.Quotient.mk ((pointIdeal ε).map f.toRingHom) b) := by
  change quotientPointEquiv η _ _
    (Ideal.quotientEquivAlgOfEq K (unitFibre_localIdeal η ε f hf)
      (Ideal.Quotient.mk _ (algebraMap B (PointRing η) b))) = _
  rw [Ideal.quotientEquivAlgOfEq_mk, quotientPointEquiv_coefficient]

/-- The inverse retains every source coefficient. -/
@[simp] theorem unitFibreLocalEquiv_symm_coefficient (b : B) :
    (unitFibreLocalEquiv η ε f hf).symm
      (algebraMap _ _ (Ideal.Quotient.mk ((pointIdeal ε).map f.toRingHom) b)) =
        Ideal.Quotient.mk _ (algebraMap B (PointRing η) b) := by
  rw [← unitFibreLocalEquiv_coefficient η ε f hf b, AlgEquiv.symm_apply_apply]

/-- The source local counit kills exactly the required extended ideal;
this definition does not replace that ideal by the source maximal ideal. -/
def unitFibreLocalCounit :
    (PointRing η ⧸ (IsLocalRing.maximalIdeal (PointRing ε)).map
      (comparison ε η f hf).toRingHom) →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (localCounit η) (by
    rw [unitFibre_localIdeal η ε f hf]
    exact localQuotientIdeal_le η _ (unitFibreIdeal_le η ε f hf))

/-- The complete local counit square survives the unit-fibre equivalence. -/
theorem unitFibreLocalEquiv_point :
    (localCounit (quotientCounit η ((pointIdeal ε).map f.toRingHom)
      (unitFibreIdeal_le η ε f hf))).comp (unitFibreLocalEquiv η ε f hf).toAlgHom =
        unitFibreLocalCounit η ε f hf := by
  rw [← AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective K _)]
  apply IsLocalization.algHom_ext (W := (pointIdeal η).primeCompl)
  apply AlgHom.ext
  intro b
  change localCounit (quotientCounit η _ _)
    (unitFibreLocalEquiv η ε f hf (Ideal.Quotient.mk _ (algebraMap B (PointRing η) b))) =
      localCounit η (algebraMap B (PointRing η) b)
  rw [unitFibreLocalEquiv_coefficient, localCounit_algebraMap, localCounit_algebraMap]
  rfl

/-- The inverse also retains the complete counit. -/
theorem unitFibreLocalEquiv_symm_point :
    (unitFibreLocalCounit η ε f hf).comp (unitFibreLocalEquiv η ε f hf).symm.toAlgHom =
      localCounit (quotientCounit η ((pointIdeal ε).map f.toRingHom)
        (unitFibreIdeal_le η ε f hf)) := by
  apply AlgHom.ext
  intro z
  have h := DFunLike.congr_fun (unitFibreLocalEquiv_point η ε f hf)
    ((unitFibreLocalEquiv η ε f hf).symm z)
  change localCounit (quotientCounit η _ _)
    (unitFibreLocalEquiv η ε f hf ((unitFibreLocalEquiv η ε f hf).symm z)) =
      unitFibreLocalCounit η ε f hf ((unitFibreLocalEquiv η ε f hf).symm z) at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

section TestAlgebra
variable {T : Type u} [CommRing T] [Algebra K T]

/-- A receiving-algebra point factors through the whole unit fibre iff
its composite with the map is the scalar-valued target unit. -/
theorem unitFibre_condition_iff (g : B →ₐ[K] T) :
    g.comp f = (Algebra.ofId K T).comp ε ↔
      (pointIdeal ε).map f.toRingHom ≤ RingHom.ker g.toRingHom := by
  constructor
  · intro hg
    rw [Ideal.map_le_iff_le_comap]
    intro c hc
    change g (f c) = 0
    have h := DFunLike.congr_fun hg c
    change g (f c) = algebraMap K T (ε c) at h
    change ε c = 0 at hc
    rw [h, hc, map_zero]
  · intro hg
    apply AlgHom.ext
    intro c
    have hc : c - algebraMap K C (ε c) ∈ pointIdeal ε := by
      change ε (c - algebraMap K C (ε c)) = 0
      rw [map_sub, ε.commutes]
      change ε c - ε c = 0
      exact sub_self _
    have h := hg (Ideal.mem_map_of_mem f.toRingHom hc)
    change g (f (c - algebraMap K C (ε c))) = 0 at h
    change g (f c) = algebraMap K T (ε c)
    simpa only [map_sub, AlgHom.commutes, sub_eq_zero] using h

/-- The whole coordinate quotient represents all commutative receiving-algebra
unit-fibre points. No reducedness, field or surjectivity hypothesis is used. -/
def unitFibrePointsEquiv :
    ((B ⧸ (pointIdeal ε).map f.toRingHom) →ₐ[K] T) ≃
      {g : B →ₐ[K] T // g.comp f = (Algebra.ofId K T).comp ε} where
  toFun g := ⟨g.comp (Ideal.Quotient.mkₐ K _),
    (unitFibre_condition_iff ε f _).mpr (by
      intro b hb
      change g (Ideal.Quotient.mk _ b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero])⟩
  invFun g := Ideal.Quotient.liftₐ _ g.val ((unitFibre_condition_iff ε f g.val).mp g.property)
  left_inv g := by
    apply Ideal.Quotient.algHom_ext
    rfl
  right_inv g := by
    apply Subtype.ext
    apply AlgHom.ext
    intro b
    rfl

/-- The forward point map retains every coordinate. -/
@[simp] theorem unitFibrePointsEquiv_apply (g : (B ⧸ (pointIdeal ε).map f.toRingHom) →ₐ[K] T)
    (b : B) : (unitFibrePointsEquiv ε f g).val b = g (Ideal.Quotient.mk _ b) := rfl

/-- The inverse point map retains every coordinate. -/
@[simp] theorem unitFibrePointsEquiv_symm_apply
    (g : {g : B →ₐ[K] T // g.comp f = (Algebra.ofId K T).comp ε}) (b : B) :
    (unitFibrePointsEquiv ε f).symm g (Ideal.Quotient.mk _ b) = g.val b := rfl

end TestAlgebra

end LocalDensityMass.RationalIdentity
