import LocalDensityMass.Geometry.Smoothening.FullCenterDilatation

/-! Whole integral-point preservation at the same full geometric center.
Residue embeddings are constructed from finite étale residue extensions;
no chosen field reduction or point-division certificate is an input. -/
noncomputable section
namespace LocalDensityMass.LocalEtaleResidue
open IsLocalRing
universe u
variable {A O k : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
  [Field k] [Algebra A k]
variable (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)

local instance closureScalarLocalHom : IsLocalHom (algebraMap A O) := scalarLocalHom

/-- The scalar reduction gives the ambient closure its canonical base-residue scalars. -/
def closureResidueAlgebra : Algebra (ResidueField A) (AlgebraicClosure k) :=
  (Ideal.Quotient.lift (maximalIdeal A)
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k))
    (fun a ha => by
      have hz : algebraMap A k a = 0 := by
        change a ∈ RingHom.ker (algebraMap A k)
        rwa [hk]
      simp only [RingHom.comp_apply, hz, map_zero])).toAlgebra

/-- A finite residue extension embeds into the algebraic closure of the base residue. -/
def closureResidueEmbedding :
    letI := closureResidueAlgebra hk
    ResidueField O →ₐ[ResidueField A] AlgebraicClosure k := by
  letI := closureResidueAlgebra hk
  letI : Module.Finite (ResidueField A) (ResidueField O) := residueFinite
  exact IsAlgClosed.lift

/-- Composition with canonical reduction supplies the field evaluation used by the full family. -/
def closureReduction :
    letI : Algebra A (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    O →ₐ[A] AlgebraicClosure k := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI := closureResidueAlgebra hk
  refine { (closureResidueEmbedding hk).toRingHom.comp (residue O) with
    commutes' := ?_ }
  intro a
  change closureResidueEmbedding hk (residue O (algebraMap A O a)) = _
  rw [← ResidueField.algebraMap_residue, AlgHom.commutes]
  rfl

/-- The constructed evaluation is literally reduction followed by a residue embedding. -/
theorem closureReduction_residue (x : O) :
    letI : Algebra A (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    closureReduction hk x = closureResidueEmbedding hk (residue O x) := rfl

end LocalDensityMass.LocalEtaleResidue

namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
open IsLocalRing
universe u
variable {A O k : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
  [Field k] [Algebra A k]
variable {n : ℕ} (H : Matrix (Fin n) (Fin n) A)
  (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

/-- Every local finite étale target has all its h points preserved,
without a supplied reduction embedding. -/
def localIntegralPointsEquiv (π : A) (hπ : Irreducible π)
    (hk : RingHom.ker (algebraMap A k) = maximalIdeal A) :
    letI : Algebra A (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
    letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower A k (AlgebraicClosure k) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
    (Ring H F k (AlgebraicClosure k) π →ₐ[A] O) ≃ NaiveOrthogonal.Point H O := by
  letI : Algebra A (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
  letI : SMul A (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : IsScalarTower A k (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)
  have hz : algebraMap A (AlgebraicClosure k) π = 0 := by
    have h : algebraMap A k π = 0 := by
      change π ∈ RingHom.ker (algebraMap A k)
      rw [hk, hπ.maximalIdeal_eq]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap k (AlgebraicClosure k) (algebraMap A k π) = 0
    rw [h, map_zero]
  exact localEtalePointsEquiv H F k (AlgebraicClosure k) π
    (LocalEtaleResidue.closureReduction hk) hπ hz

local instance wholePointAmbientAlgebra : Algebra A (AlgebraicClosure k) :=
  ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
local instance wholePointAmbientAction : SMul A (AlgebraicClosure k) := Algebra.toSMul
local instance wholePointResidueAction : SMul k (AlgebraicClosure k) := Algebra.toSMul
local instance wholePointAmbientTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (R := A) (S := k) (A := AlgebraicClosure k) (fun _ => rfl)

/-- The equivalence is the closure comparison followed by the h matrix map. -/
theorem localIntegralPointsEquiv_apply (π : A) (hπ : Irreducible π)
    (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)
    (f : Ring H F k (AlgebraicClosure k) π →ₐ[A] O) :
    localIntegralPointsEquiv H F π hπ hk f =
      Point.naive H F ⟨f.comp (AffineDilatation.comparison A F _ π (generators H F k (AlgebraicClosure k)))⟩ := rfl

/-- Both the forward map and its unique inverse are independent of the residue embedding chosen. -/
theorem localIntegralPointsEquiv_eq (π : A) (hπ : Irreducible π)
    (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)
    (ρ : O →ₐ[A] AlgebraicClosure k) (hz : algebraMap A (AlgebraicClosure k) π = 0) :
    localIntegralPointsEquiv H F π hπ hk =
      localEtalePointsEquiv H F k (AlgebraicClosure k) π ρ hπ hz := by
  apply Equiv.ext
  intro f
  rfl

/-- Whole integral-point comparison is natural along every map of local finite étale targets. -/
theorem localIntegralPointsEquiv_natural {U : Type u} [CommRing U] [Algebra A U]
    [IsLocalRing U] [Module.Finite A U] [Algebra.Etale A U]
    (π : A) (hπ : Irreducible π) (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)
    (φ : O →ₐ[A] U) (f : Ring H F k (AlgebraicClosure k) π →ₐ[A] O) :
    localIntegralPointsEquiv H F π hπ hk (φ.comp f) =
      NaiveOrthogonal.Point.mapHom H φ (localIntegralPointsEquiv H F π hπ hk f) := by
  let x : Point H F O := ⟨f.comp (AffineDilatation.comparison A F _ π (generators H F k (AlgebraicClosure k)))⟩
  change (Point.map H F φ x).naive H F = _
  exact Point.naive_map H F φ x

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation

namespace LocalDensityMass.UnramifiedField
open IsLocalRing NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable (F E : Type u) [Field F] [Field E]
  [Algebra ℚ_[2] F] [Algebra ℚ_[2] E] [Algebra F E]
  [IsScalarTower ℚ_[2] F E]
  [FiniteDimensional ℚ_[2] F] [FiniteDimensional ℚ_[2] E]
local instance integralPointIntegerAlgebra : Algebra (FiniteExtension.Integers F) (FiniteExtension.Integers E) := integerAlgebra F E
local instance integralPointBaseDVR : IsDiscreteValuationRing (FiniteExtension.Integers F) := (FiniteExtension.integer_facts F).2.1
local instance integralPointExtensionDVR : IsDiscreteValuationRing (FiniteExtension.Integers E) := (FiniteExtension.integer_facts E).2.1
local instance integralPointFractionRing : IsFractionRing (FiniteExtension.Integers F) F := FiniteExtension.integer_fractionRing F
variable {n : ℕ} (H : Matrix (Fin n) (Fin n) (FiniteExtension.Integers F))

/-- All canonical unramified integer points are preserved. The target residue
embedding is derived, rather than part of the field-extension data. -/
def fullCenterIntegerPointsEquiv
    (he : Ideal.ramificationIdx'
      (maximalIdeal (FiniteExtension.Integers F)) (maximalIdeal (FiniteExtension.Integers E)) = 1)
    (π : FiniteExtension.Integers F) (hπ : Irreducible π) :
    let k := FiniteExtension.Residue F
    letI : Algebra (FiniteExtension.Integers F) (AlgebraicClosure k) :=
      ((algebraMap k (AlgebraicClosure k)).comp (residue (FiniteExtension.Integers F))).toAlgebra
    letI : SMul (FiniteExtension.Integers F) (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : IsScalarTower (FiniteExtension.Integers F) k (AlgebraicClosure k) :=
      IsScalarTower.of_algebraMap_eq (R := FiniteExtension.Integers F) (S := k)
        (A := AlgebraicClosure k) (fun _ => rfl)
    (FullDilatation.Ring H F k (AlgebraicClosure k) π →ₐ[FiniteExtension.Integers F]
      FiniteExtension.Integers E) ≃ NaiveOrthogonal.Point H (FiniteExtension.Integers E) := by
  letI : Module.Finite (FiniteExtension.Integers F) (FiniteExtension.Integers E) := integerFinite F E
  letI : Algebra.Etale (FiniteExtension.Integers F) (FiniteExtension.Integers E) := integerEtale_of_index_one F E he
  exact FullDilatation.localIntegralPointsEquiv H F π hπ (ker_residue)

end LocalDensityMass.UnramifiedField

namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
variable {n : ℕ}

/-- Data preserve the whole local finite étale integer-point set at the
same geometric-center group step, with no supplied residue embedding. -/
def geometricFullCenterIntegralPointsEquiv (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer →ₐ[A] O) ≃
      NaiveOrthogonal.Point L.gram O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact FullDilatation.localIntegralPointsEquiv L.gram F D.uniformizer
    D.uniformizer_irreducible (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm)

end LocalDensityMass.BasedLattice
