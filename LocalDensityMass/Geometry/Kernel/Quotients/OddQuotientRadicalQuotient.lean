import LocalDensityMass.Geometry.Residual.ResidualImage

/-! The negative-vertex radical map in Proposition 7.3. The map from
the norm image to the residual quadratic space restricts to their polar radicals. -/

noncomputable section

namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)

local instance oddQuotientRadicalQuotientResidualModule : Module κ (L.Residual D i) := L.residualModule D i

local notation "PolarSource" => LinearMap.ker (L.normImagePairing D i)
local notation "PolarTarget" => LinearMap.ker (QuadraticMap.polarBilin (L.residualQuadratic D i))

private theorem normImageToResidual_value (hi : ¬ L.VertexCondition D i)
    (x : L.NormImage D i) :
    L.residualQuadratic D i (L.normImageToResidual D i hi x) =
      L.normImageQuadratic D i hi x := by
  simpa only [normImageRadicalEquivResidual_mk, Quadratic.quotient_mk] using
    L.normImageRadicalEquivResidual_quadratic D i hi (Submodule.Quotient.mk x)

private theorem normImageToResidual_pairing (hi : ¬ L.VertexCondition D i)
    (x y : L.NormImage D i) :
    (L.residualQuadratic D i).polarBilin (L.normImageToResidual D i hi x)
        (L.normImageToResidual D i hi y) = L.normImagePairing D i x y := by
  rw [L.normImagePairing_eq_polar D i hi, QuadraticMap.polarBilin_apply_apply]
  simp only [QuadraticMap.polar, ← map_add, L.normImageToResidual_value D i hi]

private theorem normImageToResidual_mem_polarRadical_iff (hi : ¬ L.VertexCondition D i)
    (x : L.NormImage D i) :
    L.normImageToResidual D i hi x ∈ PolarTarget ↔ x ∈ PolarSource := by
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  constructor
  · intro hx y
    exact (L.normImageToResidual_pairing D i hi x y).symm.trans (hx _)
  · intro hx z
    obtain ⟨y, rfl⟩ := L.normImageToResidual_surjective D i hi z
    exact (L.normImageToResidual_pairing D i hi x y).trans (hx y)

/-- The source restriction to the polar radical of the norm image. -/
def normImagePolarToResidual (hi : ¬ L.VertexCondition D i) : PolarSource →ₗ[κ] PolarTarget :=
  LinearMap.codRestrict PolarTarget ((L.normImageToResidual D i hi).comp (PolarSource).subtype)
    (fun x => (L.normImageToResidual_mem_polarRadical_iff D i hi x).2 x.property)

private theorem normImagePolarToResidual_surjective (hi : ¬ L.VertexCondition D i) :
    Function.Surjective (L.normImagePolarToResidual D i hi) := by
  intro z
  obtain ⟨x, hx⟩ := L.normImageToResidual_surjective D i hi z.val
  refine ⟨⟨x, (L.normImageToResidual_mem_polarRadical_iff D i hi x).1 ?_⟩, Subtype.ext hx⟩
  exact hx.symm ▸ z.property

/-- On the polar radical, the kernel of the restricted map is the
zero set of the restricted quadratic form. -/
theorem normImagePolarToResidual_ker (hi : ¬ L.VertexCondition D i) (x : PolarSource) :
    x ∈ LinearMap.ker (L.normImagePolarToResidual D i hi) ↔
      L.normImageQuadratic D i hi x = 0 := by
  have hf : L.normImagePolarToResidual D i hi x = 0 ↔
      L.normImageToResidual D i hi x = 0 := by
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      apply Subtype.ext
      exact h
  rw [LinearMap.mem_ker, hf, ← LinearMap.mem_ker, L.normImageToResidual_ker D i hi]
  rw [Quadratic.mem_radical]
  refine ⟨And.left, fun hx => ⟨hx, fun y => ?_⟩⟩
  rw [← L.normImagePairing_eq_polar D i hi]
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) y

/-- The kernel of the restriction is the radical of the restricted
quadratic form. -/
theorem normImagePolarToResidual_ker_eq_radical (hi : ¬ L.VertexCondition D i) :
    LinearMap.ker (L.normImagePolarToResidual D i hi) =
      Quadratic.radical (R := κ) (M := ↥PolarSource) (N := κ)
        (QuadraticMap.comp (M := ↥PolarSource) (L.normImageQuadratic D i hi) (PolarSource).subtype) := by
  ext x
  rw [L.normImagePolarToResidual_ker D i hi, Quadratic.mem_radical]
  change L.normImageQuadratic D i hi x = 0 ↔
    L.normImageQuadratic D i hi x = 0 ∧
      ∀ y : PolarSource, QuadraticMap.polar (QuadraticMap.comp (M := ↥PolarSource) (L.normImageQuadratic D i hi) (PolarSource).subtype) x y = 0
  refine ⟨fun hx => ⟨hx, fun y => ?_⟩, And.left⟩
  have hp : QuadraticMap.polar (L.normImageQuadratic D i hi) (x : L.NormImage D i) y = 0 := by
    rw [← L.normImagePairing_eq_polar D i hi]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) (y : L.NormImage D i)
  simpa only [QuadraticMap.polar, QuadraticMap.comp_apply, map_add, Submodule.coe_subtype] using hp

private structure RadicalQuotientPresentation {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (S : Submodule k V) (f : V →ₗ[k] W) where
  map : (V ⧸ S) →ₗ[k] W
  bijective : Function.Bijective map
  map_mk (x : V) : map (Submodule.Quotient.mk x) = f x

private def radicalQuotientPresentation {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (S : Submodule k V) (f : V →ₗ[k] W) (hS : S = f.ker)
    (hf : Function.Surjective f) : RadicalQuotientPresentation S f where
  map := S.liftQ f hS.le
  bijective := by
    constructor
    · exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' S f hS)
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  map_mk _ := rfl

private abbrev normImageRestrictedQuadraticRadical (hi : ¬ L.VertexCondition D i) :
    Submodule κ ↥PolarSource :=
  Quadratic.radical (R := κ) (M := ↥PolarSource) (N := κ)
    (QuadraticMap.comp (M := ↥PolarSource) (L.normImageQuadratic D i hi) (PolarSource).subtype)

set_option maxHeartbeats 800000 in
private def normImagePolarQuotientPresentation (hi : ¬ L.VertexCondition D i) :
    RadicalQuotientPresentation (k := κ) (V := ↥PolarSource) (W := ↥PolarTarget)
      (L.normImageRestrictedQuadraticRadical D i hi) (L.normImagePolarToResidual D i hi) :=
  radicalQuotientPresentation (k := κ) (V := ↥PolarSource) (W := ↥PolarTarget)
    (L.normImageRestrictedQuadraticRadical D i hi) (L.normImagePolarToResidual D i hi)
    (L.normImagePolarToResidual_ker_eq_radical D i hi).symm
    (L.normImagePolarToResidual_surjective D i hi)

/-- The quotient injection, with codomain restricted to its polar-radical image. -/
def normImagePolarQuotientMap (hi : ¬ L.VertexCondition D i) :=
  (L.normImagePolarQuotientPresentation D i hi).map

/-- The quotient map is injective and covers the entire residual polar radical. -/
theorem normImagePolarQuotientMap_bijective (hi : ¬ L.VertexCondition D i) :
    Function.Bijective (L.normImagePolarQuotientMap D i hi) :=
  (L.normImagePolarQuotientPresentation D i hi).bijective

/-- Each class maps to the image of its representative under the restricted map. -/
theorem normImagePolarQuotientMap_mk (hi : ¬ L.VertexCondition D i) (x : PolarSource) :
    L.normImagePolarQuotientMap D i hi (Submodule.Quotient.mk x) =
      L.normImagePolarToResidual D i hi x :=
  (L.normImagePolarQuotientPresentation D i hi).map_mk x

private theorem radicalQuotient_nonzero_iff {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {S : Submodule k V} {f : V →ₗ[k] W} (P : RadicalQuotientPresentation S f)
    (p : V → k) (q : W → k) (h : ∀ x : V, q (f x) = p x) :
    (∃ z : W, q z ≠ 0) ↔ ∃ x : V, p x ≠ 0 := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := P.bijective.surjective z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S w
    rw [P.map_mk] at hw
    exact ⟨x, fun hx => hz (by rw [← hw, h x, hx])⟩
  · rintro ⟨x, hx⟩
    refine ⟨P.map (Submodule.Quotient.mk x), ?_⟩
    rwa [P.map_mk, h x]

set_option maxHeartbeats 800000 in
/-- In the negative vertex branch, the source quadratic value on the polar radical
detects the odd residual dimension through the quotient injection. -/
theorem residualDimension_odd_iff_normImagePolar_nonzero (hi : ¬ L.VertexCondition D i) :
    Odd (L.residualDimension D i) ↔
      ∃ x : PolarSource, L.normImageQuadratic D i hi x ≠ 0 := by
  letI := L.residual_finiteDimensional D i
  calc
    Odd (L.residualDimension D i) ↔
        ∃ z : PolarTarget, L.residualQuadratic D i z ≠ 0 := by
      change Odd (Module.finrank κ (L.Residual D i)) ↔ _
      rw [Quadratic.odd_finrank_iff_polar_witness (L.residualQuadratic D i)
        (L.residual_quadratic_radical_eq_bot D i)]
      constructor
      · rintro ⟨z, hz, hpolar⟩
        have hmem : z ∈ PolarTarget := by
          apply LinearMap.mem_ker.mpr
          ext y
          simpa only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] using hpolar y
        exact ⟨⟨z, hmem⟩, hz⟩
      · rintro ⟨z, hz⟩
        have hpolar := LinearMap.mem_ker.mp z.property
        refine ⟨z.val, hz, fun y => ?_⟩
        simpa only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun hpolar y
    _ ↔ _ :=
      radicalQuotient_nonzero_iff (L.normImagePolarQuotientPresentation D i hi)
        (fun x : PolarSource => L.normImageQuadratic D i hi x)
        (fun z : PolarTarget => L.residualQuadratic D i z)
        (fun x => L.normImageToResidual_value D i hi x)

end LocalDensityMass.BasedLattice
