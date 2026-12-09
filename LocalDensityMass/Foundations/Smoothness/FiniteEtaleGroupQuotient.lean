import LocalDensityMass.Geometry.Components.RationalDescent.FiniteEtaleComponentQuotient
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroupMorphism

/-! Unique group factors for finite-etale affine targets.
The factor group laws are derived from full comparison injection. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ComponentAffine
universe u
variable {k B S T : Type u} [Field k] [CommRing B] [CommRing S] [CommRing T]
  [Algebra k B] [Algebra k S] [Algebra k T]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Whole coordinate injection cancels affine precomposition. -/
theorem precompose_cancel (θ : B →ₐ[k] S) (hθ : Function.Injective θ)
    (f g : AffineEtaleReduction.affine (A := k) B ⟶ AffineEtaleReduction.affine (A := k) T)
    (h : AffineEtaleReduction.affineMap θ ≫ f = AffineEtaleReduction.affineMap θ ≫ g) : f = g := by
  apply (AffineEtaleReduction.coordinatesEquiv (A := k) (R := T) (T := B)).injective
  have hc := congrArg (AffineEtaleReduction.coordinates T) h
  rw [AffineEtaleReduction.coordinates_comp, AffineEtaleReduction.coordinates_comp] at hc
  apply AlgHom.ext
  intro t
  exact hθ (AlgHom.congr_fun hc t)

/-- Both full coordinate factors are faithfully reflected over ordinary field
scalars. No tensor-injection or group hypothesis is an input. -/
theorem tensor_map_injective (θ : B →ₐ[k] S) (hθ : Function.Injective θ) :
    Function.Injective (Algebra.TensorProduct.map θ θ) := by
  change Function.Injective (TensorProduct.map θ.toLinearMap θ.toLinearMap)
  exact TensorProduct.map_injective_of_flat_flat θ.toLinearMap θ.toLinearMap hθ hθ

/-- A group map that factors through same group comparison has a
real group factor; full tensor injection reflects its multiplication diagram. -/
theorem factor_isMonHom [GrpObj (AffineEtaleReduction.affine (A := k) B)]
    [GrpObj (AffineEtaleReduction.affine (A := k) S)]
    [GrpObj (AffineEtaleReduction.affine (A := k) T)]
    (θ : B →ₐ[k] S) (hθ : Function.Injective θ) (ψ : T →ₐ[k] B) (φ : T →ₐ[k] S)
    [IsMonHom (AffineEtaleReduction.affineMap θ)] [IsMonHom (AffineEtaleReduction.affineMap φ)]
    (h : θ.comp ψ = φ) : IsMonHom (AffineEtaleReduction.affineMap ψ) where
  one_hom := by
    have hf : AffineEtaleReduction.affineMap θ ≫ AffineEtaleReduction.affineMap ψ =
        AffineEtaleReduction.affineMap φ := by rw [← AffineEtaleReduction.affineMap_comp, h]
    rw [← IsMonHom.one_hom (AffineEtaleReduction.affineMap θ), Category.assoc, hf, IsMonHom.one_hom]
  mul_hom := by
    let G := AffineEtaleReduction.affine (A := k) B
    let H := AffineEtaleReduction.affine (A := k) S
    let E := AffineEtaleReduction.affine (A := k) T
    let p := AffineEtaleReduction.affineMap θ
    let f := AffineEtaleReduction.affineMap ψ
    let a := AffineEtaleReduction.affineMap φ
    have hf : p ≫ f = a := by rw [← AffineEtaleReduction.affineMap_comp, h]
    have hp : (p ⊗ₘ p) ≫ μ[G] ≫ f = (p ⊗ₘ p) ≫ (f ⊗ₘ f) ≫ μ[E] := by
      calc
        (p ⊗ₘ p) ≫ μ[G] ≫ f = μ[H] ≫ p ≫ f := by
          rw [← Category.assoc, ← IsMonHom.mul_hom p, Category.assoc]
        _ = μ[H] ≫ a := by rw [hf]
        _ = (a ⊗ₘ a) ≫ μ[E] := IsMonHom.mul_hom a
        _ = (p ⊗ₘ p) ≫ (f ⊗ₘ f) ≫ μ[E] := by
          rw [← Category.assoc, tensorHom_comp_tensorHom, hf]
    have hc := congrArg (fun z => tensorComparison S ≫ z) hp
    simp only [← Category.assoc] at hc
    rw [tensorComparison_natural] at hc
    have hd : tensorComparison B ≫ μ[G] ≫ f = tensorComparison B ≫ (f ⊗ₘ f) ≫ μ[E] := by
      apply precompose_cancel (Algebra.TensorProduct.map θ θ) (tensor_map_injective θ hθ)
      simpa only [Category.assoc] using hc
    apply Over.OverMorphism.ext
    apply (cancel_epi (pullbackSpecIso k B B).inv).mp
    exact congrArg (fun z => z.left) hd

end LocalDensityMass.ComponentAffine

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Every finite-etale affine group morphism has a group factor.
The only morphism input is the target map being universally factored. -/
theorem residueFiniteEtaleFactor_isMonHom (m : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    [GrpObj (AffineEtaleReduction.affine (A := κ) T)]
    (φ : letI := L.componentResidueRingAlgebra D m
      T →ₐ[κ] L.componentResidueRing D m)
    (hφ : letI := L.componentResidueRingAlgebra D m
      letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
        L.componentResidueGroupObject D m
      IsMonHom (AffineEtaleReduction.affineMap φ)) :
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
      L.componentTargetGroup D m
    IsMonHom (AffineEtaleReduction.affineMap (L.residueFiniteEtaleFactor D m T φ)) := by
  letI := L.componentResidueRingAlgebra D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
    L.componentTargetGroup D m
  letI : IsMonHom (AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m)) :=
    L.residueComponentGroupMap_isMonHom D m
  letI : IsMonHom (AffineEtaleReduction.affineMap φ) := hφ
  exact ComponentAffine.factor_isMonHom (L.residueComponentCoordinateMap D m)
    (L.residueComponentCoordinateMap_injective D m) (L.residueFiniteEtaleFactor D m T φ) φ
    (L.residueFiniteEtaleFactor_comp D m T φ)

/-- Unique entire group-coordinate factor to every finite-etale affine
κ-group. No quotient/factor group structure certificate is supplied. -/
theorem residueFiniteEtale_group_existsUnique (m : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    [GrpObj (AffineEtaleReduction.affine (A := κ) T)]
    (φ : letI := L.componentResidueRingAlgebra D m
      T →ₐ[κ] L.componentResidueRing D m)
    (hφ : letI := L.componentResidueRingAlgebra D m
      letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
        L.componentResidueGroupObject D m
      IsMonHom (AffineEtaleReduction.affineMap φ)) :
    letI := L.componentResidueRingAlgebra D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
      L.componentTargetGroup D m
    ∃! ψ : T →ₐ[κ] L.invariantComponentAlgebra D m,
      (L.residueComponentCoordinateMap D m).comp ψ = φ ∧ IsMonHom (AffineEtaleReduction.affineMap ψ) := by
  letI := L.componentResidueRingAlgebra D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
    L.componentTargetGroup D m
  obtain ⟨ψ, hψ, hu⟩ := L.residueFiniteEtale_existsUnique D m T φ
  refine ⟨L.residueFiniteEtaleFactor D m T φ,
    ⟨L.residueFiniteEtaleFactor_comp D m T φ, L.residueFiniteEtaleFactor_isMonHom D m T φ hφ⟩, ?_⟩
  intro χ hχ
  exact (hu χ hχ.1).trans (hu (L.residueFiniteEtaleFactor D m T φ)
    (L.residueFiniteEtaleFactor_comp D m T φ)).symm

/-- Scheme quotient universal property for every finite-etale
affine group target, retaining same comparison and κ structure. -/
theorem residueFiniteEtale_scheme_existsUnique (m : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    [GrpObj (AffineEtaleReduction.affine (A := κ) T)]
    (φ : letI := L.componentResidueRingAlgebra D m
      T →ₐ[κ] L.componentResidueRing D m)
    (hφ : letI := L.componentResidueRingAlgebra D m
      letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
        L.componentResidueGroupObject D m
      IsMonHom (AffineEtaleReduction.affineMap φ)) :
    letI := L.componentResidueGroupObject D m
    letI := L.componentTargetGroup D m
    ∃! f : L.componentTargetObject D m ⟶ AffineEtaleReduction.affine (A := κ) T,
      L.residueComponentGroupMap D m ≫ f = AffineEtaleReduction.affineMap φ ∧ IsMonHom f := by
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI := L.componentTargetGroup D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
    L.componentTargetGroup D m
  let ψ := L.residueFiniteEtaleFactor D m T φ
  refine ⟨AffineEtaleReduction.affineMap ψ, ⟨?_, L.residueFiniteEtaleFactor_isMonHom D m T φ hφ⟩, ?_⟩
  · change AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m) ≫
      AffineEtaleReduction.affineMap ψ = _
    rw [← AffineEtaleReduction.affineMap_comp, residueFiniteEtaleFactor_comp]
  · intro f hf
    apply (AffineEtaleReduction.coordinatesEquiv (A := κ) (R := T)
      (T := L.invariantComponentAlgebra D m)).injective
    change AffineEtaleReduction.coordinates T f =
      AffineEtaleReduction.coordinates T (AffineEtaleReduction.affineMap ψ)
    rw [AffineEtaleReduction.coordinates_affineMap]
    have hc := congrArg (AffineEtaleReduction.coordinates T) hf.1
    change AffineEtaleReduction.coordinates T
      (AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m) ≫ f) = _ at hc
    have hd := (AffineEtaleReduction.coordinates_comp T
      (L.residueComponentCoordinateMap D m) f).symm.trans hc
    have he := hd.trans (AffineEtaleReduction.coordinates_affineMap T φ)
    apply AlgHom.ext
    intro t
    apply L.residueComponentCoordinateMap_injective D m
    exact (AlgHom.congr_fun he t).trans
      (AlgHom.congr_fun (L.residueFiniteEtaleFactor_comp D m T φ) t).symm

/-- Every group-scheme morphism to a finite-etale affine target factors
uniquely as a group morphism through same Π comparison. -/
theorem residueFiniteEtale_groupHom_existsUnique (m : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    [GrpObj (AffineEtaleReduction.affine (A := κ) T)]
    (χ : L.componentResidueObject D m ⟶ AffineEtaleReduction.affine (A := κ) T)
    (hχ : letI := L.componentResidueGroupObject D m
      IsMonHom χ) :
    letI := L.componentResidueGroupObject D m
    letI := L.componentTargetGroup D m
    ∃! f : L.componentTargetObject D m ⟶ AffineEtaleReduction.affine (A := κ) T,
      L.residueComponentGroupMap D m ≫ f = χ ∧ IsMonHom f := by
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI := L.componentTargetGroup D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  let φ := AffineEtaleReduction.coordinates T χ
  have he : AffineEtaleReduction.affineMap φ = χ :=
    AffineEtaleReduction.affineMap_coordinates T χ
  have hφ : IsMonHom (AffineEtaleReduction.affineMap φ) := he.symm ▸ hχ
  have h := L.residueFiniteEtale_scheme_existsUnique D m T φ hφ
  obtain ⟨f, hf, hu⟩ := h
  refine ⟨f, ⟨hf.1.trans he, hf.2⟩, ?_⟩
  intro g hg
  exact hu g ⟨hg.1.trans he.symm, hg.2⟩

end LocalDensityMass.BasedLattice
