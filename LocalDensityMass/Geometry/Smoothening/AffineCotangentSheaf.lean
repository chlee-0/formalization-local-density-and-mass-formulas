import LocalDensityMass.Foundations.FlatDescent.AffineTildePullback
import LocalDensityMass.Foundations.CotangentTheory.AffineInvariantDifferential

/-! Module sheaves for the invariant differential frame and its residue
restrictions. Finite residue identity bases give globally free sheaf frames;
no local-freeness or permissibility witness is supplied. The categorical
pullback is identified through the universal-point coordinate map. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]

/-- The literal tilde sheaf of ambient relative Kähler differentials. -/
def ambientDifferentialSheaf : (Spec (CommRingCat.of R)).Modules :=
  tilde (ModuleCat.of R Ω[R⁄A])

/-- The invariant frame as an isomorphism of module sheaves. -/
def invariantDifferentialSheafIso : ambientDifferentialSheaf (A := A) R ≅
    tilde (ModuleCat.of R (R ⊗[A] identityDifferential (A := A) R)) :=
  (tilde.functor (CommRingCat.of R)).mapIso (invariantDifferentialEquiv R).toModuleIso

variable (k : Type u) [Field k] [Algebra A k]

/-- Basis indices of the residue identity vector space. -/
abbrev residueIdentityIndex :=
  _root_.Module.Free.ChooseBasisIndex k (k ⊗[A] identityDifferential (A := A) R)

/-- Finite type derives finiteness of this vector-space basis. -/
instance residueIdentityIndex_fintype [Algebra.FiniteType A R] :
    Fintype (residueIdentityIndex (A := A) R k) := inferInstance

variable (C : Type u) [CommRing C] [Algebra A C] [Algebra R C]
    [IsScalarTower A R C] [Algebra k C] [IsScalarTower A k C]

/-- The residue identity basis, transported through the same invariant frame. -/
def residueDifferentialBasis : _root_.Module.Basis (residueIdentityIndex (A := A) R k) C (C ⊗[R] Ω[R⁄A]) :=
  ((_root_.Module.Free.chooseBasis k (k ⊗[A] identityDifferential (A := A) R)).baseChange C).map
    (residueDifferentialEquiv R k C).symm

/-- The literal sheaf of the scalar-restricted ambient differential module. -/
def residueDifferentialSheaf : (Spec (CommRingCat.of C)).Modules :=
  tilde (ModuleCat.of C (C ⊗[R] Ω[R⁄A]))

/-- A global free sheaf frame, constructed from residue identity coordinates. -/
def residueDifferentialSheafIso : residueDifferentialSheaf (A := A) R C ≅
    SheafOfModules.free (R := (Spec (CommRingCat.of C)).ringCatSheaf)
      (residueIdentityIndex (A := A) R k) :=
  (tilde.functor (CommRingCat.of C)).mapIso (residueDifferentialBasis R k C).repr.toModuleIso ≪≫
    tildeFinsupp (residueIdentityIndex (A := A) R k)

include k in
/-- The restriction sheaf is globally free on a finite index set. -/
theorem residueDifferentialSheaf_finiteFree [Algebra.FiniteType A R] :
    ∃ I : Type u, Finite I ∧ Nonempty (residueDifferentialSheaf (A := A) R C ≅
      SheafOfModules.free (R := (Spec (CommRingCat.of C)).ringCatSheaf) I) :=
  ⟨residueIdentityIndex R k, inferInstance, ⟨residueDifferentialSheafIso R k C⟩⟩

variable (K : Type u) [Field K] [Algebra A K] [Algebra k K] [IsScalarTower A k K]
local instance cotangentDescendedCommRing : CommRing (DescendedCenterRing (A := A) R k K) :=
  Ideal.Quotient.commRing _

/-- The contracted center sheaf uses its already constructed tensor module. -/
def descendedDifferentialSheaf :
    (Spec (CommRingCat.of (DescendedCenterRing (A := A) R k K))).Modules :=
  tilde (ModuleCat.of (DescendedCenterRing (A := A) R k K)
    (descendedDifferentialModule (A := A) R k K))

/-- The same center's universal point derives its ambient action and finite free sheaf frame. -/
theorem descendedDifferentialSheaf_finiteFree [Algebra.FiniteType A R] :
    ∃ I : Type u, Finite I ∧ Nonempty (descendedDifferentialSheaf (A := A) R k K ≅
      SheafOfModules.free (R := (Spec (CommRingCat.of
        (DescendedCenterRing (A := A) R k K))).ringCatSheaf) I) := by
  let f := coordinates R (Descended.universalPoint (A := A) R k K)
  letI := f.toAlgebra
  letI : IsScalarTower A R (DescendedCenterRing (A := A) R k K) := IsScalarTower.of_algHom f
  change ∃ I : Type u, Finite I ∧ Nonempty
    (residueDifferentialSheaf (A := A) R (DescendedCenterRing (A := A) R k K) ≅ _)
  exact residueDifferentialSheaf_finiteFree R k (DescendedCenterRing (A := A) R k K)

/-- The same contracted universal-point coordinates define the ambient morphism. -/
def descendedAmbientMorphism :
    Spec (CommRingCat.of (DescendedCenterRing (A := A) R k K)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (coordinates R
    (Descended.universalPoint (A := A) R k K)).toRingHom)

/-- This is precisely the universal center morphism. -/
theorem descendedAmbientMorphism_eq_universalPoint : descendedAmbientMorphism R k K =
    (Descended.universalPoint (A := A) R k K).left := by
  exact congrArg (fun g : affine (A := A) (DescendedCenterRing (A := A) R k K) ⟶
    affine (A := A) R => g.left)
      (affineMap_coordinates R (Descended.universalPoint (A := A) R k K))

/-- The coordinate restriction uses the same existing contracted-center comparison. -/
theorem descendedAmbientMorphism_eq_centerMorphism [Fintype k] [Algebra.IsAlgebraic k K] :
    descendedAmbientMorphism R k K = Descended.CenterGroup.centerMorphism (A := A) R k K :=
  descendedAmbientMorphism_eq_universalPoint R k K

/-- Categorical pullback is the associated same center tensor module sheaf. -/
def descendedDifferentialPullbackIso :
    (Scheme.Modules.pullback (descendedAmbientMorphism R k K)).obj
      (ambientDifferentialSheaf (A := A) R) ≅ descendedDifferentialSheaf (A := A) R k K := by
  let f := coordinates R (Descended.universalPoint (A := A) R k K)
  letI := f.toAlgebra
  exact affineTildePullbackObjIso (CommRingCat.ofHom f.toRingHom) (ModuleCat.of R Ω[R⁄A])

/-- The categorical center restriction is globally free on a finite index set. -/
theorem descendedDifferentialPullback_finiteFree [Algebra.FiniteType A R] :
    ∃ I : Type u, Finite I ∧ Nonempty
      ((Scheme.Modules.pullback (descendedAmbientMorphism R k K)).obj
          (ambientDifferentialSheaf (A := A) R) ≅
        SheafOfModules.free (R := (Spec (CommRingCat.of
          (DescendedCenterRing (A := A) R k K))).ringCatSheaf) I) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := descendedDifferentialSheaf_finiteFree (A := A) R k K
  exact ⟨I, hI, ⟨descendedDifferentialPullbackIso R k K ≪≫ e⟩⟩

/-- A bundled group supplies the same center's finite free module sheaf. -/
theorem GroupAlgebra.descendedDifferentialSheaf_finiteFree (G : GroupAlgebra A) :
    ∃ I : Type u, Finite I ∧ Nonempty (descendedDifferentialSheaf (A := A) G.carrier k K ≅
      SheafOfModules.free (R := (Spec (CommRingCat.of
        (DescendedCenterRing (A := A) G.carrier k K))).ringCatSheaf) I) :=
  AffineEtaleReduction.descendedDifferentialSheaf_finiteFree G.carrier k K

/-- Bundled groups derive globally finite free categorical center restrictions. -/
theorem GroupAlgebra.descendedDifferentialPullback_finiteFree (G : GroupAlgebra A) :
    ∃ I : Type u, Finite I ∧ Nonempty
      ((Scheme.Modules.pullback (descendedAmbientMorphism G.carrier k K)).obj
          (ambientDifferentialSheaf (A := A) G.carrier) ≅
        SheafOfModules.free (R := (Spec (CommRingCat.of
          (DescendedCenterRing (A := A) G.carrier k K))).ringCatSheaf) I) :=
  AffineEtaleReduction.descendedDifferentialPullback_finiteFree G.carrier k K

end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- Stage scalars/groups derive globally finite free contracted center sheaves. -/
theorem geometricDilatationStage_descendedDifferentialSheaf_finiteFree
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    let C := AffineEtaleReduction.DescendedCenterRing (A := A) G.carrier κ (AlgebraicClosure κ)
    ∃ I : Type u, Finite I ∧ Nonempty
      (AffineEtaleReduction.descendedDifferentialSheaf (A := A) G.carrier κ (AlgebraicClosure κ) ≅
        SheafOfModules.free (R := (Spec (CommRingCat.of C)).ringCatSheaf) I) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact (L.geometricDilatationStage D m).descendedDifferentialSheaf_finiteFree κ (AlgebraicClosure κ)

/-- Stage scalars/groups derive globally finite free categorical center restrictions. -/
theorem geometricDilatationStage_descendedDifferentialPullback_finiteFree
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    let C := AffineEtaleReduction.DescendedCenterRing (A := A) G.carrier κ (AlgebraicClosure κ)
    ∃ I : Type u, Finite I ∧ Nonempty
      ((Scheme.Modules.pullback (AffineEtaleReduction.descendedAmbientMorphism G.carrier κ
          (AlgebraicClosure κ))).obj
          (AffineEtaleReduction.ambientDifferentialSheaf (A := A) G.carrier) ≅
        SheafOfModules.free (R := (Spec (CommRingCat.of C)).ringCatSheaf) I) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact (L.geometricDilatationStage D m).descendedDifferentialPullback_finiteFree κ (AlgebraicClosure κ)

end LocalDensityMass.BasedLattice
