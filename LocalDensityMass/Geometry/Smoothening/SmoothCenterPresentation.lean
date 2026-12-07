import LocalDensityMass.Foundations.GroupCentres.PermissibleCenterRelations

/-! Finite polynomial presentations of the smooth residue centers.
Smoothness supplies a conormal retraction and a section of the first-order
thickening. Differential vanishing detects exactly the square relations.
These are residue presentations. No adapted smooth ambient algebra over A
or differential defect decrease is asserted. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.SmoothCenterPresentation
universe u v w
variable {k : Type u} [CommRing k] {C : Type v} [CommRing C] [Algebra k C]
section Conormal
variable (P : Algebra.Extension.{w} k C)
variable [Algebra.FormallySmooth k P.Ring] [Algebra.FormallySmooth k C]

/-- Smoothness constructs a left inverse of the conormal differential. -/
def conormalRetraction : P.CotangentSpace →ₗ[C] P.Cotangent :=
  (P.formallySmooth_iff_split_injection.mp inferInstance).choose

/-- The constructed retraction acts on the same conormal map. -/
theorem conormalRetraction_comp :
    (conormalRetraction P).comp P.cotangentComplex = LinearMap.id :=
  (P.formallySmooth_iff_split_injection.mp inferInstance).choose_spec

/-- In particular, the conormal map is injective. -/
theorem conormal_injective : Function.Injective P.cotangentComplex := by
  intro x y h
  have hx := LinearMap.congr_fun (conormalRetraction_comp P) x
  have hy := LinearMap.congr_fun (conormalRetraction_comp P) y
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
    hx.symm.trans ((congrArg (conormalRetraction P) h).trans hy)

/-- On a defining equation the retraction returns its literal class modulo square. -/
theorem conormalRetraction_d (f : P.ker) :
    conormalRetraction P (1 ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring f.val) =
      Algebra.Extension.Cotangent.mk f := by
  simpa only [LinearMap.comp_apply, LinearMap.id_apply,
    Algebra.Extension.cotangentComplex_mk] using
    LinearMap.congr_fun (conormalRetraction_comp P) (Algebra.Extension.Cotangent.mk f)

/-- All defining equations have an exact differential test for square membership. -/
theorem differential_zero_iff_square (f : P.ker) :
    (1 ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring f.val : P.CotangentSpace) = 0 ↔
      f.val ∈ P.ker ^ 2 := by
  rw [← Algebra.Extension.cotangentComplex_mk,
    ← Algebra.Extension.Cotangent.mk_eq_zero_iff]
  exact ⟨fun h => conormal_injective P (h.trans (P.cotangentComplex.map_zero).symm),
    fun h => h ▸ P.cotangentComplex.map_zero⟩

end Conormal

variable (k C) [Algebra.FiniteType k C]
/-- Choose finite algebra generators, rather than a supplied presentation. -/
def finiteGenerators : Σ n : ℕ, Algebra.Generators k C (Fin n) := by
  let h := (Algebra.FiniteType.iff_exists_generators (R := k) (S := C)).mp inferInstance
  exact ⟨h.choose, Classical.choice h.choose_spec⟩

/-- The finite polynomial algebra maps surjectively onto the center. -/
def presentation : Algebra.Extension k C := (finiteGenerators k C).2.toExtension

instance presentation_formallySmooth : Algebra.FormallySmooth k (presentation k C).Ring :=
  inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial (Fin (finiteGenerators k C).1) k))

/-- A Noetherian base also derives finitely many defining relations. -/
theorem presentation_kernel_fg [IsNoetherianRing k] : (presentation k C).ker.FG := by
  letI : IsNoetherianRing (presentation k C).Ring := inferInstanceAs
    (IsNoetherianRing (MvPolynomial (Fin (finiteGenerators k C).1) k))
  exact IsNoetherian.noetherian _

/-- Smoothness constructs a section of the literal first-order polynomial thickening. -/
def squareSection [Algebra.FormallySmooth k C] :
    C →ₐ[k] (presentation k C).Ring ⧸ (presentation k C).ker ^ 2 :=
  (Algebra.FormallySmooth.iff_split_surjection
    (IsScalarTower.toAlgHom k (presentation k C).Ring C)
    (presentation k C).algebraMap_surjective).mp inferInstance |>.choose

/-- The section projects to the identity on the same center. -/
theorem squareSection_comp [Algebra.FormallySmooth k C] :
    (IsScalarTower.toAlgHom k (presentation k C).Ring C).kerSquareLift.comp
      (squareSection k C) = AlgHom.id k C :=
  (Algebra.FormallySmooth.iff_split_surjection
    (IsScalarTower.toAlgHom k (presentation k C).Ring C)
    (presentation k C).algebraMap_surjective).mp inferInstance |>.choose_spec

end LocalDensityMass.SmoothCenterPresentation

namespace LocalDensityMass.AffineEtaleReduction.Descended.CenterGroup
open CategoryTheory AlgebraicGeometry
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
  [Algebra.FiniteType A R] [IsAlgClosed K]
local instance presentationContractedCommRing :
    CommRing (DescendedCenterRing (A := A) R k K) := Ideal.Quotient.commRing _

/-- The smooth contracted center derives its finite-presentation conormal splitting. -/
theorem presentation_conormal_split :
    let C := DescendedCenterRing (A := A) R k K
    let P := SmoothCenterPresentation.presentation k C
    ∃ l : P.CotangentSpace →ₗ[C] P.Cotangent,
      l.comp P.cotangentComplex = LinearMap.id := by
  letI := algebra_smooth (A := A) R k K
  exact ⟨SmoothCenterPresentation.conormalRetraction _,
    SmoothCenterPresentation.conormalRetraction_comp _⟩

/-- Every defining equation of the finite residue presentation has the square test. -/
theorem presentation_differential_zero_iff_square :
    let C := DescendedCenterRing (A := A) R k K
    let P := SmoothCenterPresentation.presentation k C
    ∀ f : P.ker,
      (1 ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring f.val : P.CotangentSpace) = 0 ↔
        f.val ∈ P.ker ^ 2 := by
  letI := algebra_smooth (A := A) R k K
  exact SmoothCenterPresentation.differential_zero_iff_square _

/-- The center has a section of its finite polynomial first-order thickening. -/
theorem presentation_squareSection :
    let C := DescendedCenterRing (A := A) R k K
    let P := SmoothCenterPresentation.presentation k C
    ∃ s : C →ₐ[k] P.Ring ⧸ P.ker ^ 2,
      (IsScalarTower.toAlgHom k P.Ring C).kerSquareLift.comp s = AlgHom.id k C := by
  letI := algebra_smooth (A := A) R k K
  exact ⟨SmoothCenterPresentation.squareSection k _,
    SmoothCenterPresentation.squareSection_comp k _⟩
end LocalDensityMass.AffineEtaleReduction.Descended.CenterGroup

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Every same stage internally derives the finite residue conormal splitting. -/
theorem geometricDilatationStage_centerConormal_split
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    let C := DescendedCenterRing (A := A) G.carrier κ (AlgebraicClosure κ)
    letI : CommRing C := Ideal.Quotient.commRing _
    let P := SmoothCenterPresentation.presentation κ C
    ∃ l : P.CotangentSpace →ₗ[C] P.Cotangent,
      l.comp P.cotangentComplex = LinearMap.id := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Descended.CenterGroup.presentation_conormal_split (A := A)
    (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ)
/-- Every same stage derives a section of its finite residue first-order thickening. -/
theorem geometricDilatationStage_centerPresentation_squareSection
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    let C := DescendedCenterRing (A := A) G.carrier κ (AlgebraicClosure κ)
    letI : CommRing C := Ideal.Quotient.commRing _
    let P := SmoothCenterPresentation.presentation κ C
    ∃ t : C →ₐ[κ] P.Ring ⧸ P.ker ^ 2,
      (IsScalarTower.toAlgHom κ P.Ring C).kerSquareLift.comp t = AlgHom.id κ C := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Descended.CenterGroup.presentation_squareSection (A := A)
    (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ)
/-- Every same stage derives the exact differential test for all residue equations. -/
theorem geometricDilatationStage_centerPresentation_squareCriterion
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    let C := DescendedCenterRing (A := A) G.carrier κ (AlgebraicClosure κ)
    letI : CommRing C := Ideal.Quotient.commRing _
    let P := SmoothCenterPresentation.presentation κ C
    ∀ f : P.ker,
      (1 ⊗ₜ[P.Ring] KaehlerDifferential.D κ P.Ring f.val : P.CotangentSpace) = 0 ↔
        f.val ∈ P.ker ^ 2 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Descended.CenterGroup.presentation_differential_zero_iff_square (A := A)
    (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ)
end LocalDensityMass.BasedLattice
