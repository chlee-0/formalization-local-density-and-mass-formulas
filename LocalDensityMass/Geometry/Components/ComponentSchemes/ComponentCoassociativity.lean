import LocalDensityMass.Geometry.Components.RationalDescent.ComponentMixedScalarRecovery
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentCounitAntipode

/-! Triple scalar recovery and entire coassociativity of same δ. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
open IsLocalRing
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Associativity on same old component classes. -/
theorem componentMulClass_assoc (m : ℕ) (c d t : L.geometricComponents D m) :
    L.componentMulClass D m (L.componentMulClass D m c d) t =
      L.componentMulClass D m c (L.componentMulClass D m d t) := by
  letI := L.geometricGroupObject D m
  obtain ⟨g,rfl⟩ := (L.componentClassesEquiv D m).surjective c
  obtain ⟨h,rfl⟩ := (L.componentClassesEquiv D m).surjective d
  obtain ⟨i,rfl⟩ := (L.componentClassesEquiv D m).surjective t
  simp only [componentMulClass, Equiv.symm_apply_apply, mul_assoc]

local instance componentPairCommRing (m : ℕ) : CommRing
    (L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m) :=
  Algebra.TensorProduct.instCommRing

local instance componentPairAlgebra (m : ℕ) : Algebra κ
    (L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m) :=
  Algebra.TensorProduct.instAlgebra

local instance componentTripleCommRing (m : ℕ) : CommRing
    ((L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m) ⊗[κ]
      L.invariantComponentAlgebra D m) := Algebra.TensorProduct.instCommRing

local instance componentTripleAlgebra (m : ℕ) : Algebra κ
    ((L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m) ⊗[κ]
      L.invariantComponentAlgebra D m) := Algebra.TensorProduct.instAlgebra

/-- K-linear triple recovery from two- and one-factor maps. -/
def componentTripleScalarEquiv (m : ℕ) :
    AlgebraicClosure κ ⊗[κ] ((L.invariantComponentAlgebra D m ⊗[κ]
      L.invariantComponentAlgebra D m) ⊗[κ] L.invariantComponentAlgebra D m) ≃ₐ[AlgebraicClosure κ]
        ((L.geometricComponents D m × L.geometricComponents D m) ×
          L.geometricComponents D m → AlgebraicClosure κ) := by
  classical
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  exact ComponentMixedScalar.fieldEquiv (L.componentProductScalarEquiv D m)
    (L.invariantScalarExtensionEquiv D m)

/-- Every triple pure-tensor coefficient retains the factor maps. -/
theorem componentTripleScalarEquiv_tmul (m : ℕ) (a : AlgebraicClosure κ)
    (w : L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m)
    (f : L.invariantComponentAlgebra D m) (c d t : L.geometricComponents D m) :
    L.componentTripleScalarEquiv D m (a ⊗ₜ[κ] (w ⊗ₜ[κ] f)) ((c,d),t) =
      L.componentProductScalarEquiv D m (a ⊗ₜ[κ] w) (c,d) * f.val t := by
  classical
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  change ComponentMixedScalar.equiv (L.componentProductScalarEquiv D m)
    (L.invariantScalarExtensionEquiv D m) (a ⊗ₜ[κ] (w ⊗ₜ[κ] f)) ((c,d),t) = _
  rw [ComponentMixedScalar.equiv_tmul, invariantScalarExtensionEquiv_tmul, one_mul]

/-- Constructed whole triple coordinate inclusion. -/
def componentTripleCoordinateMap (m : ℕ) :
    ((L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m) ⊗[κ]
      L.invariantComponentAlgebra D m) →ₐ[κ]
        ((L.geometricComponents D m × L.geometricComponents D m) ×
          L.geometricComponents D m → AlgebraicClosure κ) :=
  ComponentMixedScalar.coordinateMap (L.componentTripleScalarEquiv D m)

theorem componentTripleCoordinateMap_injective (m : ℕ) :
    Function.Injective (L.componentTripleCoordinateMap D m) :=
  ComponentMixedScalar.coordinateMap_injective (L.componentTripleScalarEquiv D m)

theorem componentTripleCoordinateMap_tmul (m : ℕ)
    (w : L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m)
    (f : L.invariantComponentAlgebra D m) (c d t : L.geometricComponents D m) :
    L.componentTripleCoordinateMap D m (w ⊗ₜ[κ] f) ((c,d),t) =
      L.componentProductCoordinateMap D m w (c,d) * f.val t := by
  change L.componentTripleScalarEquiv D m (1 ⊗ₜ[κ] (w ⊗ₜ[κ] f)) ((c,d),t) = _
  exact L.componentTripleScalarEquiv_tmul D m 1 w f c d t

/-- Entire left-iterated comultiplication tensor coordinates. -/
theorem componentTripleCoordinate_left (m : ℕ)
    (w : L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m)
    (c d t : L.geometricComponents D m) :
    L.componentTripleCoordinateMap D m
      (Algebra.TensorProduct.map (L.invariantComponentComultiplication D m)
        (AlgHom.id κ (L.invariantComponentAlgebra D m)) w) ((c,d),t) =
      L.componentProductCoordinateMap D m w (L.componentMulClass D m c d,t) := by
  apply ComponentCoordinate.tensorMap_coordinate (L.invariantComponentAlgebra D m).val
    (L.componentProductCoordinateMap D m) (L.invariantComponentAlgebra D m).val
    (L.componentProductCoordinateMap D m) (L.componentTripleCoordinateMap D m)
    (L.componentProductCoordinateMap_tmul D m) _
    (L.invariantComponentComultiplication D m) (AlgHom.id κ (L.invariantComponentAlgebra D m))
    (fun p => L.componentMulClass D m p.1 p.2) id _ (fun _ _ => rfl) w (c,d) t
  · intro w f p t
    rcases p with ⟨c,d⟩
    exact L.componentTripleCoordinateMap_tmul D m w f c d t
  · intro f p
    rcases p with ⟨c,d⟩
    exact L.invariantComponentComultiplication_coefficient D m f c d

/-- Entire right-iterated comultiplication after associator inverse. -/
theorem componentTripleCoordinate_right (m : ℕ)
    (w : L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m)
    (c d t : L.geometricComponents D m) :
    L.componentTripleCoordinateMap D m
      ((Algebra.TensorProduct.assoc κ κ κ (L.invariantComponentAlgebra D m)
        (L.invariantComponentAlgebra D m) (L.invariantComponentAlgebra D m)).symm
        (Algebra.TensorProduct.map (AlgHom.id κ (L.invariantComponentAlgebra D m))
          (L.invariantComponentComultiplication D m) w)) ((c,d),t) =
    L.componentProductCoordinateMap D m w (c,L.componentMulClass D m d t) :=
  ComponentCoordinate.rightIterate_coordinate (L.invariantComponentAlgebra D m).val
    (L.componentProductCoordinateMap D m) (L.componentTripleCoordinateMap D m)
    (L.componentProductCoordinateMap_tmul D m) (L.componentTripleCoordinateMap_tmul D m)
    (L.invariantComponentComultiplication D m) (L.componentMulClass D m)
    (L.invariantComponentComultiplication_coefficient D m) w c d t

/-- Entire κ-comultiplication is coassociative, on the triple
ring and same tensor associator, without a coassociativity certificate. -/
theorem invariantComponentComultiplication_coassoc (m : ℕ) :
    (Algebra.TensorProduct.map (L.invariantComponentComultiplication D m)
      (AlgHom.id κ (L.invariantComponentAlgebra D m))).comp
        (L.invariantComponentComultiplication D m) =
    (Algebra.TensorProduct.assoc κ κ κ (L.invariantComponentAlgebra D m)
      (L.invariantComponentAlgebra D m) (L.invariantComponentAlgebra D m)).symm.toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id κ (L.invariantComponentAlgebra D m))
        (L.invariantComponentComultiplication D m)).comp
          (L.invariantComponentComultiplication D m)) := by
  apply AlgHom.ext
  intro f
  apply L.componentTripleCoordinateMap_injective D m
  funext p
  rcases p with ⟨⟨c,d⟩,t⟩
  change L.componentTripleCoordinateMap D m
      (Algebra.TensorProduct.map (L.invariantComponentComultiplication D m)
        (AlgHom.id κ (L.invariantComponentAlgebra D m))
          (L.invariantComponentComultiplication D m f)) ((c,d),t) =
    L.componentTripleCoordinateMap D m
      ((Algebra.TensorProduct.assoc κ κ κ (L.invariantComponentAlgebra D m)
        (L.invariantComponentAlgebra D m) (L.invariantComponentAlgebra D m)).symm
        (Algebra.TensorProduct.map (AlgHom.id κ (L.invariantComponentAlgebra D m))
          (L.invariantComponentComultiplication D m)
            (L.invariantComponentComultiplication D m f))) ((c,d),t)
  rw [componentTripleCoordinate_left, componentTripleCoordinate_right,
    invariantComponentComultiplication_coefficient, invariantComponentComultiplication_coefficient,
    componentMulClass_assoc]

end LocalDensityMass.BasedLattice
