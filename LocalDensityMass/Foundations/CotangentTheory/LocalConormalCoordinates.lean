import LocalDensityMass.Foundations.CotangentTheory.AdaptedCenterConormal

/-! Selected integral center generators give conormal bases on principal
neighborhoods of center primes. This is a localized conormal basis, not a full
adapted ideal presentation or a smoothness assertion for the divided ambient. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.LocalConormalCoordinates
universe u v
variable {T : Type u} [CommRing T] {M : Type v} [AddCommGroup M] [Module T M]

/-- A linear map which sends one basis onto another is bijective. -/
theorem bijective_of_basis {ι : Type*} (b : Module.Basis ι T M)
    {N : Type*} [AddCommGroup N] [Module T N] (c : Module.Basis ι T N)
    (f : M →ₗ[T] N) (hf : ∀ i, f (b i) = c i) : Function.Bijective f := by
  have he : f = (b.equiv c (Equiv.refl ι)).toLinearMap := by
    apply b.ext
    intro i
    simpa using hf i
  rw [he]
  exact (b.equiv c (Equiv.refl ι)).bijective

/-- The localized generator map is bijective when its vectors form the given basis. -/
theorem localized_generator_map_bijective
    {t d : ℕ} (v : Fin t → M) (a : Fin d ↪ Fin t) (p : Ideal T) [p.IsPrime]
    (bP : Module.Basis (Fin d) (Localization.AtPrime p) (LocalizedModule p.primeCompl M))
    (hbP : ∀ i, bP i = LocalizedModule.mkLinearMap p.primeCompl M (v (a i))) :
    Function.Bijective (LocalizedModule.map p.primeCompl
      (Finsupp.linearCombination T (fun i => v (a i)))) := by
  let L := Localization.AtPrime p
  let j := LocalizedModule.mkLinearMap p.primeCompl M
  let l : (Fin d →₀ T) →ₗ[T] M :=
    Finsupp.linearCombination T (fun i => v (a i))
  let j₀ := LocalizedModule.mkLinearMap p.primeCompl (Fin d →₀ T)
  let bS : Module.Basis (Fin d) L
      (LocalizedModule p.primeCompl (Fin d →₀ T)) :=
    (Finsupp.basisSingleOne : Module.Basis (Fin d) T _).ofIsLocalizedModule
    L p.primeCompl j₀
  let lP : LocalizedModule p.primeCompl (Fin d →₀ T) →ₗ[L] LocalizedModule p.primeCompl M :=
    LocalizedModule.map p.primeCompl l
  have hli (i : Fin d) :
      l ((Finsupp.basisSingleOne : Module.Basis (Fin d) T _) i) = v (a i) := by
    simp only [l, Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single, one_smul]
  have hcoord : ∀ i, lP (bS i) = bP i := by
    intro i
    have hbi : bS i = j₀ ((Finsupp.basisSingleOne :
        Module.Basis (Fin d) T (Fin d →₀ T)) i) :=
      Module.Basis.ofIsLocalizedModule_apply _ _ _ _ i
    have hmap (x : Fin d →₀ T) : lP (j₀ x) = j (l x) := by
      change LocalizedModule.map p.primeCompl l (LocalizedModule.mk x 1) =
        LocalizedModule.mk (l x) 1
      rw [LocalizedModule.map_mk]
    exact (congrArg lP hbi).trans
      ((hmap _).trans ((congrArg j (hli i)).trans (hbP i).symm))
  have hl : Function.Bijective (LocalizedModule.map p.primeCompl l) :=
    bijective_of_basis (T := L)
      (M := LocalizedModule p.primeCompl (Fin d →₀ T)) (N := LocalizedModule p.primeCompl M)
      bS bP lP hcoord
  exact hl

/-- Bijectivity of the same localized generator map gives its coordinate basis. -/
theorem basis_of_localized_generator_map_bijective
    {t d : ℕ} (v : Fin t → M) (a : Fin d ↪ Fin t) (f : T)
    (hf : Function.Bijective (LocalizedModule.map (Submonoid.powers f)
      (Finsupp.linearCombination T (fun i => v (a i))))) :
    ∃ b : Module.Basis (Fin d) (Localization.Away f) (LocalizedModule (Submonoid.powers f) M),
      ∀ i, b i = LocalizedModule.mkLinearMap (Submonoid.powers f) M (v (a i)) := by
  let l : (Fin d →₀ T) →ₗ[T] M := Finsupp.linearCombination T (fun i => v (a i))
  have hlf : Function.Bijective (LocalizedModule.map (Submonoid.powers f) l) := hf
  let bF : Module.Basis (Fin d) (Localization.Away f)
      (LocalizedModule (Submonoid.powers f) (Fin d →₀ T)) :=
    (Finsupp.basisSingleOne : Module.Basis (Fin d) T _).ofIsLocalizedModule
    (Localization.Away f) (Submonoid.powers f)
      (LocalizedModule.mkLinearMap (Submonoid.powers f) (Fin d →₀ T))
  let b : Module.Basis (Fin d) (Localization.Away f)
      (LocalizedModule (Submonoid.powers f) M) :=
    bF.map (LinearEquiv.ofBijective (LocalizedModule.map (Submonoid.powers f) l) hlf)
  refine ⟨b, ?_⟩
  intro i
  simp only [b, Module.Basis.map_apply, LinearEquiv.ofBijective_apply,
    bF, Module.Basis.ofIsLocalizedModule_apply]
  change LocalizedModule.map (Submonoid.powers f) l (LocalizedModule.mk _ 1) =
    LocalizedModule.mk (v (a i)) 1
  rw [LocalizedModule.map_mk]
  have hli : l ((Finsupp.basisSingleOne : Module.Basis (Fin d) T _) i) = v (a i) := by
    simp only [l, Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single, one_smul]
  exact congrArg (fun z : M => LocalizedModule.mk z (1 : Submonoid.powers f)) hli


/-- Spread a basis at the specified prime using the same finite generator coordinates. -/
theorem principal_basis_of_atPrime_basis [Module.FinitePresentation T M]
    {t d : ℕ} (v : Fin t → M) (a : Fin d ↪ Fin t) (p : Ideal T) [p.IsPrime]
    (bP : Module.Basis (Fin d) (Localization.AtPrime p) (LocalizedModule p.primeCompl M))
    (hbP : ∀ i, bP i = LocalizedModule.mkLinearMap p.primeCompl M (v (a i))) :
    ∃ f : T, f ∉ p ∧
      ∃ b : Module.Basis (Fin d) (Localization.Away f) (LocalizedModule (Submonoid.powers f) M),
        ∀ i, b i = LocalizedModule.mkLinearMap (Submonoid.powers f) M (v (a i)) := by
  let j := LocalizedModule.mkLinearMap p.primeCompl M
  let l : (Fin d →₀ T) →ₗ[T] M := Finsupp.linearCombination T (fun i => v (a i))
  let j₀ := LocalizedModule.mkLinearMap p.primeCompl (Fin d →₀ T)
  have hl : Function.Bijective (LocalizedModule.map p.primeCompl l) :=
    localized_generator_map_bijective v a p bP hbP
  have hex : ∃ f : T, f ∉ p ∧ Function.Bijective (LocalizedModule.map (Submonoid.powers f) l) := by
    apply Module.FinitePresentation.exists_notMem_bijective
      (R := T) (M := Fin d →₀ T) (N := M)
      (Mₚ := LocalizedModule p.primeCompl (Fin d →₀ T))
      (Nₚ := LocalizedModule p.primeCompl M) l p j₀ j
    apply (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
      (S := p.primeCompl) (l := l) j₀ j).mpr
    exact hl
  obtain ⟨f, hf, hlf⟩ := hex
  obtain ⟨b, hb⟩ := basis_of_localized_generator_map_bijective v a f hlf
  exact ⟨f, hf, b, hb⟩


/-- Finite projectivity derives a basis selected from the generating
family, on a principal neighborhood of any specified prime. -/
theorem exists_selected_basis [Module.FinitePresentation T M] [Module.Projective T M]
    {t : ℕ} (v : Fin t → M) (hv : Submodule.span T (Set.range v) = ⊤)
    (p : Ideal T) [p.IsPrime] :
    ∃ f : T, f ∉ p ∧ ∃ d : ℕ, ∃ a : Fin d ↪ Fin t,
      ∃ b : Module.Basis (Fin d) (Localization.Away f) (LocalizedModule (Submonoid.powers f) M),
        ∀ i, b i = LocalizedModule.mkLinearMap (Submonoid.powers f) M (v (a i)) := by
  classical
  let L := Localization.AtPrime p
  let MP := LocalizedModule p.primeCompl M
  let j := LocalizedModule.mkLinearMap p.primeCompl M
  letI : Module.Projective L MP := Module.projective_of_isLocalizedModule p.primeCompl j
  letI : Module.FinitePresentation L MP := Module.finitePresentation_of_projective _ _
  have hs : Submodule.span L (Set.range (fun i => j (v i))) = ⊤ := by
    change Submodule.span L (Set.range (j ∘ v)) = ⊤
    rw [Set.range_comp]
    exact span_eq_top_of_isLocalizedModule L p.primeCompl j hv
  obtain ⟨ι, a₀, b₀, hb₀⟩ := Module.exists_basis_of_span_of_flat (fun i => j (v i)) hs
  letI : Finite ι := Module.Finite.finite_basis b₀
  letI : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  have ha₀ : Function.Injective a₀ := by
    intro i k h
    apply b₀.injective
    rw [hb₀ i, hb₀ k, h]
  let a : Fin (Fintype.card ι) ↪ Fin t :=
    ⟨fun i => a₀ (e.symm i), fun _ _ h => e.symm.injective (ha₀ h)⟩
  let bP : Module.Basis (Fin (Fintype.card ι)) L MP := b₀.reindex e
  have hbP : ∀ i, bP i = j (v (a i)) := by
    intro i
    have hbi : bP i = b₀ (e.symm i) := b₀.reindex_apply e i
    have hai : a i = a₀ (e.symm i) := rfl
    exact hbi.trans ((hb₀ (e.symm i)).trans (congrArg (fun z => j (v z)) hai.symm))
  obtain ⟨f, hf, b, hb⟩ := principal_basis_of_atPrime_basis v a p bP hbP
  exact ⟨f, hf, Fintype.card ι, a, b, hb⟩

end LocalDensityMass.LocalConormalCoordinates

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
@[reducible] def coordinateClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def coordinateClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def coordinateClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def coordinateClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance coordinateClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def coordinateQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def coordinateAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def coordinateCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def coordinateCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def coordinateCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def coordinateCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

/-- Coordinates lift the new center-localizing element to the same integral chart. -/
theorem ambientCoordinates_surjective (hk : Function.Surjective (algebraMap A k)) :
    Function.Surjective (ambientCoordinates G a c k (AlgebraicClosure k)) :=
  ambientPoint_surjective G a c k (AlgebraicClosure k) hk

/-- The integral generators selected below remain elements of the same center ideal. -/
theorem centerGenerator_mem (i : Fin (centerGeneratorCount G a c k)) :
    centerGenerators G a c k i ∈ integralIdeal G a c k (AlgebraicClosure k) := by
  rw [← centerGenerators_span G a c k]
  exact Ideal.subset_span ⟨i, rfl⟩

abbrev CoordinateAmbient (u : Ambient G a c) := Localization.Away u

section CanonicalCoordinate
/-- Canonical ring structure of a coordinate localization (as in `IdentityJacobianChart.Canonical`). -/
@[reducible] def canonicalCoordinateRing (u : Ambient G a c) :
    CommRing (CoordinateAmbient G a c u) :=
  inferInstanceAs (CommRing (Localization.Away u))
attribute [local instance] canonicalCoordinateRing
/-- Canonical ambient algebra structure of a coordinate localization. -/
@[reducible] def canonicalCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (CoordinateAmbient G a c u) :=
  inferInstanceAs (Algebra (Ambient G a c) (Localization.Away u))
attribute [local instance] canonicalCoordinateAmbientAlgebra
/-- Canonical base algebra structure of a coordinate localization. -/
@[reducible] def canonicalCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (CoordinateAmbient G a c u) :=
  inferInstanceAs (Algebra A (Localization.Away u))
end CanonicalCoordinate
abbrev CoordinateCenter (u : Ambient G a c) :=
  Localization.Away (ambientCoordinates G a c k (AlgebraicClosure k) u)

/-- The additional ambient/center localizations retain the point. -/
def localCoordinates (u : Ambient G a c) :
    CoordinateAmbient G a c u →ₐ[A] CoordinateCenter G a c k u :=
  IsLocalization.Away.mapₐ _ _ (ambientCoordinates G a c k (AlgebraicClosure k)) u

theorem localCoordinates_apply (u x : Ambient G a c) :
    localCoordinates G a c k u (algebraMap (Ambient G a c) (CoordinateAmbient G a c u) x) =
      algebraMap (Localized G a c k (AlgebraicClosure k)) (CoordinateCenter G a c k u)
        (ambientCoordinates G a c k (AlgebraicClosure k) x) := by
  change IsLocalization.Away.map (CoordinateAmbient G a c u) (CoordinateCenter G a c k u)
    (ambientCoordinates G a c k (AlgebraicClosure k)).toRingHom u
    (algebraMap (Ambient G a c) (CoordinateAmbient G a c u) x) = _
  simp only [IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

theorem localCoordinates_surjective (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    Function.Surjective (localCoordinates G a c k u) :=
  IsLocalization.Away.mapₐ_surjective_of_surjective u (ambientCoordinates_surjective G a c k hk)

omit [CategoryTheory.GrpObj (affine (A := A) B)] in
/-- The further localization of the old ambient is smooth; this is not the divided ambient. -/
theorem coordinateAmbient_smooth (u : Ambient G a c) : Algebra.Smooth A (CoordinateAmbient G a c u) := by
  letI := ambient_smooth G a c
  letI : Algebra.Smooth (Ambient G a c) (CoordinateAmbient G a c u) :=
    Algebra.Smooth.of_isLocalization_Away u
  exact Algebra.Smooth.comp A (Ambient G a c) (CoordinateAmbient G a c u)

variable [Algebra.FiniteType A B] [Fintype k]

theorem coordinateCenter_smooth (u : Ambient G a c) : Algebra.Smooth k (CoordinateCenter G a c k u) := by
  letI := localizedCenter_smooth G a c k (AlgebraicClosure k)
  letI : Algebra.Smooth (Localized G a c k (AlgebraicClosure k)) (CoordinateCenter G a c k u) :=
    Algebra.Smooth.of_isLocalization_Away (ambientCoordinates G a c k (AlgebraicClosure k) u)
  exact Algebra.Smooth.comp k (Localized G a c k (AlgebraicClosure k)) (CoordinateCenter G a c k u)

/-- Every prime of the same open center has integral center generators
whose first-order classes are a basis on a principal neighborhood. -/
theorem localConormal_basis (hk : Function.Surjective (algebraMap A k))
    (p : Ideal (Localized G a c k (AlgebraicClosure k))) [p.IsPrime] :
    ∃ u : Ambient G a c, ambientCoordinates G a c k (AlgebraicClosure k) u ∉ p ∧
      ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
      ∃ b : Module.Basis (Fin d) (CoordinateCenter G a c k u)
        (LocalizedModule (Submonoid.powers (ambientCoordinates G a c k (AlgebraicClosure k) u))
          (residueCenterExtension G a c k hk).Cotangent),
        ∀ i, centerGenerators G a c k (j i) ∈ integralIdeal G a c k (AlgebraicClosure k) ∧
          b i = LocalizedModule.mkLinearMap
            (Submonoid.powers (ambientCoordinates G a c k (AlgebraicClosure k) u))
            (residueCenterExtension G a c k hk).Cotangent (residueConormalGenerators G a c k hk (j i)) := by
  letI := residueConormal_projective G a c k hk
  letI := residueConormal_finitePresentation G a c k hk
  obtain ⟨f, hf, d, j, b, hb⟩ := LocalConormalCoordinates.exists_selected_basis
    (residueConormalGenerators G a c k hk) (residueConormalGenerators_span G a c k hk) p
  obtain ⟨u, hu⟩ := ambientCoordinates_surjective G a c k hk f
  subst f
  exact ⟨u, hf, d, j, b, fun i => ⟨centerGenerator_mem G a c k (j i), hb i⟩⟩

omit [Algebra.FiniteType A B] [Fintype k] in
/-- Localization of the conormal differential retains each integral generator. -/
theorem localConormal_differential (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (i : Fin (centerGeneratorCount G a c k)) :
    let P := residueCenterExtension G a c k hk
    letI : Algebra P.Ring (Localized G a c k (AlgebraicClosure k)) := P.algebra₂
    letI : Module P.Ring (Localized G a c k (AlgebraicClosure k)) := Algebra.toModule
    let S := Submonoid.powers (ambientCoordinates G a c k (AlgebraicClosure k) u)
    LocalizedModule.map S P.cotangentComplex
        (LocalizedModule.mkLinearMap S P.Cotangent (residueConormalGenerators G a c k hk i)) =
      LocalizedModule.mkLinearMap S P.CotangentSpace
        (1 ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring (residueCenterGenerators G a c k i)) := by
  dsimp only
  rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk]
  rw [residueConormalGenerators_differential G a c k hk i]
  rfl

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every stage derives selected integral-generator conormal bases
on principal neighborhoods of primes of its same already-open center. The further
old ambient and center localizations are smooth and retain surjective coordinates. -/
theorem geometricDilatationStage_localConormalCoordinates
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
      ∀ p : Ideal C, p.IsPrime →
        ∃ u : Ambient G a c, Center.ambientCoordinates G a c κ (AlgebraicClosure κ) u ∉ p ∧
          Algebra.Smooth A (Center.CoordinateAmbient G a c u) ∧
          Algebra.Smooth κ (Center.CoordinateCenter G a c κ u) ∧
          Function.Surjective (Center.localCoordinates G a c κ u) ∧
          ∃ d : ℕ, ∃ j : Fin d ↪ Fin (Center.centerGeneratorCount G a c κ),
          ∃ b : Module.Basis (Fin d) (Center.CoordinateCenter G a c κ u)
            (LocalizedModule (Submonoid.powers
              (Center.ambientCoordinates G a c κ (AlgebraicClosure κ) u)) P.Cotangent),
            ∀ i, Center.centerGenerators G a c κ (j i) ∈
                Center.integralIdeal G a c κ (AlgebraicClosure κ) ∧
              b i = LocalizedModule.mkLinearMap (Submonoid.powers
                (Center.ambientCoordinates G a c κ (AlgebraicClosure κ) u)) P.Cotangent
                  (Center.residueConormalGenerators G a c κ D.reduction_surjective (j i)) := by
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
  refine ⟨r, a, c, hu, ?_⟩
  dsimp only
  intro p hp
  letI := hp
  obtain ⟨u, h, d, j, b, hb⟩ := Center.localConormal_basis G a c κ D.reduction_surjective p
  exact ⟨u, h, Center.coordinateAmbient_smooth G a c u,
    Center.coordinateCenter_smooth G a c κ u,
    Center.localCoordinates_surjective G a c κ D.reduction_surjective u, d, j, b, hb⟩

end LocalDensityMass.BasedLattice
