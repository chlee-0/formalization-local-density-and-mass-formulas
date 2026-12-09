import LocalDensityMass.Geometry.Smoothening.AffineDilatationCenterSmooth
import LocalDensityMass.Foundations.CotangentTheory.AffineInvariantDifferential

/-! Geometric base change of the contracted full-family center. The
quotient equivalence identifies the pullback over Spec K, including its
both projections. Smooth scalar extensions are over K. The residue-base
criterion retains the first cotangent homology obstruction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct
namespace LocalDensityMass
universe u
attribute [local instance] Over.cartesianMonoidalCategory
/-- Contravariant Spec transport of an algebra equivalence keeps its structure map. -/
theorem specAlgebraEquiv_projection {k T B : Type u} [CommRing k] [CommRing T]
    [CommRing B] [Algebra k T] [Algebra k B] (e : T ≃ₐ[k] B) :
    (Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap k B)) =
      Spec.map (CommRingCat.ofHom (algebraMap k T)) := by
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact e.symm.commutes a
/-- Typed composition avoids inference through dependent quotient tensor carriers. -/
def algebraEquivRingComp {k T B C : Type u} [CommRing k] [CommRing T]
    [CommRing B] [CommRing C] [Algebra k T] [Algebra k B]
    (e : T ≃ₐ[k] B) (f : C →+* T) : C →+* B := e.toRingHom.comp f

/-- Spec transport also retains a coordinate-ring map. -/
theorem specAlgebraEquiv_comp {k T B C : Type u} [CommRing k] [CommRing T]
    [CommRing B] [CommRing C] [Algebra k T] [Algebra k B]
    (e : T ≃ₐ[k] B) (f : C →+* T) :
    (Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op).hom ≫
      Spec.map (CommRingCat.ofHom (algebraEquivRingComp e f)) =
      Spec.map (CommRingCat.ofHom f) := by
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact e.symm_apply_apply (f a)
/-- Over a field the invariant identity vector space makes every affine group's module of differentials free, without smoothness. -/
theorem affineGroupKaehler_free {k : Type u} [Field k] (R : Type u) [CommRing R]
    [Algebra k R] [GrpObj (AffineEtaleReduction.affine (A := k) R)] :
    _root_.Module.Free R Ω[R⁄k] := by
  letI : _root_.Module.Free k (AffineEtaleReduction.identityDifferential (A := k) R) :=
    inferInstance
  exact _root_.Module.Free.of_equiv
    (AffineEtaleReduction.invariantDifferentialEquiv (A := k) R).symm

end LocalDensityMass
namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A]
attribute [local instance] Over.cartesianMonoidalCategory
variable (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
local instance baseChangeContractedCommRing : CommRing (DescendedCenterRing (A := A) R k K) :=
  Ideal.Quotient.commRing _
local instance baseChangeGeometricCommRing : CommRing (CenterRing (A := A) R K) :=
  Ideal.Quotient.commRing _

namespace Descended.CenterGroup
local instance contractedTensorCommRing : CommRing (DescendedCenterRing (A := A) R k K ⊗[k] K) :=
  Algebra.TensorProduct.instCommRing
local instance contractedTensorKAlgebra : Algebra K (DescendedCenterRing (A := A) R k K ⊗[k] K) :=
  Algebra.TensorProduct.rightAlgebra
/-- The contracted-center pullback, with no independently supplied model. -/
abbrev geometricBaseChange : Scheme :=
  pullback (centerObject (A := A) R k K).hom
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- Quotient descent with the right tensor K-scalars used by the literal pullback. -/
def baseChangeAlgebraEquiv :
    letI : Algebra K (DescendedCenterRing (A := A) R k K ⊗[k] K) :=
      Algebra.TensorProduct.rightAlgebra
    DescendedCenterRing (A := A) R k K ⊗[k] K ≃ₐ[K] CenterRing (A := A) R K := by
  letI : Algebra K (DescendedCenterRing (A := A) R k K ⊗[k] K) :=
    Algebra.TensorProduct.rightAlgebra
  let e : DescendedCenterRing (A := A) R k K ⊗[k] K ≃ₐ[K]
      K ⊗[k] DescendedCenterRing (A := A) R k K :=
    { __ := Algebra.TensorProduct.comm k _ _, commutes' := fun _ => rfl }
  exact e.trans (descendedCenterBaseChangeEquiv (A := A) R k K)

/-- Same geometric quotient as the contracted-center pullback. -/
def baseChangeSchemeIso : geometricBaseChange (A := A) R k K ≅
    (GeometricGroup.centerObject (A := A) R K).left :=
  pullbackSpecIso k (DescendedCenterRing (A := A) R k K) K ≪≫
    Scheme.Spec.mapIso (baseChangeAlgebraEquiv (A := A) R k K).symm.toRingEquiv.toCommRingCatIso.op

/-- The isomorphism preserves the literal K-projection. -/
theorem baseChangeSchemeIso_hom_snd :
    (baseChangeSchemeIso (A := A) R k K).hom ≫
      (GeometricGroup.centerObject (A := A) R K).hom =
    pullback.snd (centerObject (A := A) R k K).hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  change ((pullbackSpecIso k (DescendedCenterRing (A := A) R k K) K).hom ≫
    (Scheme.Spec.mapIso (baseChangeAlgebraEquiv (A := A) R k K).symm.toRingEquiv.toCommRingCatIso.op).hom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (CenterRing (A := A) R K))) = _
  have h := congrArg
    (fun f => (pullbackSpecIso k (DescendedCenterRing (A := A) R k K) K).hom ≫ f)
    (specAlgebraEquiv_projection (baseChangeAlgebraEquiv (A := A) R k K))
  exact (Category.assoc _ _ _).trans
    (h.trans (pullbackSpecIso_hom_snd k (DescendedCenterRing (A := A) R k K) K))

/-- Contracted coordinates inside the geometric quotient, from same descent. -/
def baseChangeCoordinateMap : DescendedCenterRing (A := A) R k K →+*
    CenterRing (A := A) R K :=
by
  let C := DescendedCenterRing (A := A) R k K
  let B := CenterRing (A := A) R K
  letI : CommRing C := Ideal.Quotient.commRing _
  letI : CommRing B := Ideal.Quotient.commRing _
  let T := C ⊗[k] K
  letI : CommRing T := Algebra.TensorProduct.instCommRing
  letI : Algebra K T := Algebra.TensorProduct.rightAlgebra
  let e : T ≃ₐ[K] B := baseChangeAlgebraEquiv (A := A) R k K
  let f : C →+* T := Algebra.TensorProduct.includeLeftRingHom
  exact algebraEquivRingComp e f

/-- The other pullback projection is exactly the map of these quotient coordinates. -/
theorem baseChangeSchemeIso_hom_fst :
    (baseChangeSchemeIso (A := A) R k K).hom ≫
      Spec.map (CommRingCat.ofHom (baseChangeCoordinateMap (A := A) R k K)) =
    pullback.fst (centerObject (A := A) R k K).hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  change ((pullbackSpecIso k (DescendedCenterRing (A := A) R k K) K).hom ≫
    (Scheme.Spec.mapIso (baseChangeAlgebraEquiv (A := A) R k K).symm.toRingEquiv.toCommRingCatIso.op).hom) ≫
      Spec.map (CommRingCat.ofHom (algebraEquivRingComp
        (baseChangeAlgebraEquiv (A := A) R k K) Algebra.TensorProduct.includeLeftRingHom)) = _
  have h := congrArg
    (fun f => (pullbackSpecIso k (DescendedCenterRing (A := A) R k K) K).hom ≫ f)
    (specAlgebraEquiv_comp (baseChangeAlgebraEquiv (A := A) R k K)
      Algebra.TensorProduct.includeLeftRingHom)
  exact (Category.assoc _ _ _).trans
    (h.trans (pullbackSpecIso_hom_fst k (DescendedCenterRing (A := A) R k K) K))

/-- The same isomorphism over Spec K, retaining the scalar maps. -/
def baseChangeOverIso :
    Over.mk (pullback.snd (centerObject (A := A) R k K).hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ≅
    GeometricGroup.centerObject (A := A) R K :=
  Over.isoMk (baseChangeSchemeIso (A := A) R k K)
    (baseChangeSchemeIso_hom_snd (A := A) R k K)

/-- Geometric smoothness transports to the same scalar-extended quotient algebra. -/
theorem baseChange_algebra_smooth [Algebra.FiniteType A R] [IsAlgClosed K] :
    Algebra.Smooth K (K ⊗[k] DescendedCenterRing (A := A) R k K) := by
  have hs := GeometricGroup.projection_smooth (A := A) R K
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (CenterRing (A := A) R K)))) at hs
  haveI : Algebra.Smooth K (CenterRing (A := A) R K) :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  exact Algebra.Smooth.of_equiv (descendedCenterBaseChangeEquiv (A := A) R k K).symm

/-- The literal contracted-center pullback projection is smooth over K. -/
theorem baseChange_projection_smooth [Algebra.FiniteType A R] [IsAlgClosed K] :
    Smooth (pullback.snd (centerObject (A := A) R k K).hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  rw [← baseChangeSchemeIso_hom_snd (A := A) R k K]
  exact MorphismProperty.comp_mem @Smooth _ _
    (SmoothOfRelativeDimension.smooth 0 (baseChangeSchemeIso (A := A) R k K).hom)
    (GeometricGroup.projection_smooth (A := A) R K)
/-- The contracted group's residue-base differential module is free. This
is distinct from restricting the group's ambient differentials. -/
theorem kaehler_free : _root_.Module.Free (DescendedCenterRing (A := A) R k K)
    Ω[DescendedCenterRing (A := A) R k K⁄k] := by
  let C := DescendedCenterRing (A := A) R k K
  letI : CommRing C := Ideal.Quotient.commRing _
  letI : GrpObj (affine (A := k) C) := groupObject (A := A) R k K
  exact affineGroupKaehler_free (k := k) C

/-- With group freeness and finite presentation derived, residue-base
smoothness is exactly vanishing of its first cotangent homology. -/
theorem smooth_iff_h1 [Algebra.FiniteType A R] :
    Algebra.Smooth k (DescendedCenterRing (A := A) R k K) ↔
      Subsingleton (Algebra.H1Cotangent k (DescendedCenterRing (A := A) R k K)) := by
  let C := DescendedCenterRing (A := A) R k K
  letI : CommRing C := Ideal.Quotient.commRing _
  letI : _root_.Module.Free C Ω[C⁄k] := kaehler_free (A := A) R k K
  letI : Algebra.FinitePresentation k C :=
    Algebra.FinitePresentation.of_finiteType (R := k) (A := C) |>.mp inferInstance
  constructor
  · intro h
    letI := h
    exact inferInstance
  · intro h
    letI := h
    letI : Algebra.FormallySmooth k C := ⟨inferInstance, inferInstance⟩
    exact ⟨inferInstance, inferInstance⟩

end Descended.CenterGroup
end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] Over.cartesianMonoidalCategory

/-- Every stage derives the contracted-center pullback isomorphism. -/
def geometricDilatationStage_descendedCenterBaseChangeIso
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    Descended.CenterGroup.geometricBaseChange (A := A) G.carrier κ (AlgebraicClosure κ) ≅
      (GeometricGroup.centerObject (A := A) G.carrier (AlgebraicClosure κ)).left := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Descended.CenterGroup.baseChangeSchemeIso (A := A)
    (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ)

/-- Smoothness over the algebraic closure on the same contracted-center pullback. -/
theorem geometricDilatationStage_descendedCenterBaseChange_smooth
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let G := L.geometricDilatationStage D m
    Smooth (pullback.snd (Descended.CenterGroup.centerObject (A := A) G.carrier κ
      (AlgebraicClosure κ)).hom (Spec.map (CommRingCat.ofHom
        (algebraMap κ (AlgebraicClosure κ))))) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Descended.CenterGroup.baseChange_projection_smooth (A := A)
    (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ)

/-- Scalar-extended contracted coordinate algebra is smooth at every stage. -/
theorem geometricDilatationStage_descendedCenterTensor_smooth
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
    Algebra.Smooth (AlgebraicClosure κ) (AlgebraicClosure κ ⊗[κ] C) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Descended.CenterGroup.baseChange_algebra_smooth (A := A)
    (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ)

/-- Data derives the exact residue-center smoothness criterion; first cotangent homology vanishing is still a proof obligation. -/
theorem geometricDilatationStage_descendedCenter_smooth_iff_h1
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
    Algebra.Smooth κ C ↔ Subsingleton (Algebra.H1Cotangent κ C) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Descended.CenterGroup.smooth_iff_h1 (A := A)
    (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ)

end LocalDensityMass.BasedLattice
