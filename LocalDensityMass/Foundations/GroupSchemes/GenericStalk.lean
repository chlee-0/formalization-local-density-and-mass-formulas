import LocalDensityMass.Foundations.LocalFields.GenericLocalDVR
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueGroup
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.EssentialFiniteness

/-! The special-fibre component and its source stalk.
All comparisons use the reduction, the same pulled-back prime and
existing library isomorphisms. Norm conclusions are not supplied as inputs. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

attribute [local instance] specialPrime_prime

/-- A minimal prime is the generic point of a source fibre component. -/
theorem specialGenericPoint_component
    (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
    (hq : q ∈ minimalPrimes (L.componentResidueRing D m)) :
    closure ({(⟨q, inferInstance⟩ : PrimeSpectrum (L.componentResidueRing D m))} :
      Set (PrimeSpectrum (L.componentResidueRing D m))) ∈
        irreducibleComponents (PrimeSpectrum (L.componentResidueRing D m)) := by
  rw [PrimeSpectrum.closure_singleton, ← PrimeSpectrum.zeroLocus_minimalPrimes]
  exact ⟨q, hq, rfl⟩

/-- The special-fibre inclusion is closed, by reduction surjectivity. -/
theorem specialFiberInclusion_closed :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := (L.geometricDilatationStage D m).carrier
    IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[A] κ ⊗[A] B).toRingHom)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact IsClosedImmersion.spec_of_surjective _ (L.specialFiberMap_surjective D m)

/-- The same fibre prime maps to the same source prime. -/
theorem specialFiberInclusion_point
    (q : Ideal (L.componentResidueRing D m)) [q.IsPrime] :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := (L.geometricDilatationStage D m).carrier
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[A] κ ⊗[A] B).toRingHom)
      (⟨q, inferInstance⟩ : PrimeSpectrum (L.componentResidueRing D m)) =
        (⟨L.specialPrime D m q, inferInstance⟩ : PrimeSpectrum B) := by
  rfl

/-- The inverse of the fibre isomorphism retains the whole B projection. -/
theorem specialFiberIso_inv_fst :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := (L.geometricDilatationStage D m).carrier
    (L.componentResidueGroupIso D m).inv.left ≫
      pullback.fst (affine (A := A) B).hom (Spec.map (CommRingCat.ofHom D.reduction)) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : B →ₐ[A] κ ⊗[A] B).toRingHom) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let B := (L.geometricDilatationStage D m).carrier
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra κ (B ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
  change (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.commRight A κ B).symm.toRingHom) ≫
      (pullbackSpecIso A B κ).inv) ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (Spec.map (CommRingCat.ofHom (algebraMap A κ))) = _
  rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  congr 1

/-- The forward fibre isomorphism retains the whole B projection too. -/
theorem specialFiberIso_hom_fst :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := (L.geometricDilatationStage D m).carrier
    (L.componentResidueGroupIso D m).hom.left ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[A] κ ⊗[A] B).toRingHom) =
      pullback.fst (affine (A := A) B).hom (Spec.map (CommRingCat.ofHom D.reduction)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let B := (L.geometricDilatationStage D m).carrier
  change (L.componentResidueGroupIso D m).hom.left ≫
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[A] κ ⊗[A] B).toRingHom) = _
  rw [← L.specialFiberIso_inv_fst D m, ← Category.assoc]
  have h : (L.componentResidueGroupIso D m).hom.left ≫
      (L.componentResidueGroupIso D m).inv.left = 𝟙 _ :=
    congrArg (fun f => f.left) (L.componentResidueGroupIso D m).hom_inv_id
  rw [h, Category.id_comp]

/-- Both directions retain the residue field structure map. -/
theorem specialFiberIso_scalar :
    (L.componentResidueGroupIso D m).hom.left ≫
        (L.componentResidueObject D m).hom =
          (L.componentResiduePullback D m).hom ∧
    (L.componentResidueGroupIso D m).inv.left ≫
        (L.componentResiduePullback D m).hom =
          (L.componentResidueObject D m).hom :=
  ⟨(L.componentResidueGroupIso D m).hom.w,
    (L.componentResidueGroupIso D m).inv.w⟩

/-- EXISTING stalkIso preserves every B coefficient in both directions. -/
theorem specialStalk_coefficients
    (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
    (b : (L.geometricDilatationStage D m).carrier) :
    let B := (L.geometricDilatationStage D m).carrier
    let x : PrimeSpectrum B := ⟨L.specialPrime D m q, inferInstance⟩
    let S := (Spec (.of B)).presheaf.stalk x
    letI : Algebra B S := StructureSheaf.stalkAlgebra B x
    StructureSheaf.stalkIso B x (algebraMap B (Localization.AtPrime x.asIdeal) b) =
        algebraMap B S b ∧
    (StructureSheaf.stalkIso B x).symm (algebraMap B S b) =
        algebraMap B (Localization.AtPrime x.asIdeal) b := by
  exact ⟨(StructureSheaf.stalkIso _ _).commutes b, (StructureSheaf.stalkIso _ _).symm.commutes b⟩

/-- The same stalk comparison retains both A-scalar triangles. -/
theorem specialStalk_scalars
    (q : Ideal (L.componentResidueRing D m)) [q.IsPrime] (a : A) :
    let B := (L.geometricDilatationStage D m).carrier
    let x : PrimeSpectrum B := ⟨L.specialPrime D m q, inferInstance⟩
    let R := Localization.AtPrime x.asIdeal
    let S := (Spec (.of B)).presheaf.stalk x
    letI : Algebra B S := StructureSheaf.stalkAlgebra B x
    StructureSheaf.stalkIso B x (algebraMap A R a) =
        algebraMap B S (algebraMap A B a) ∧
    (StructureSheaf.stalkIso B x).symm (algebraMap B S (algebraMap A B a)) =
        algebraMap A R a := by
  let B := (L.geometricDilatationStage D m).carrier
  let x : PrimeSpectrum B := ⟨L.specialPrime D m q, inferInstance⟩
  dsimp only
  rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime x.asIdeal)]
  exact L.specialStalk_coefficients D m q (algebraMap A B a)

/-- The canonical Spec(B_P)->G is the fromSpecStalk map under stalkIso. -/
theorem specialStalk_schemeMap
    (q : Ideal (L.componentResidueRing D m)) [q.IsPrime] :
    let B := (L.geometricDilatationStage D m).carrier
    let x : PrimeSpectrum B := ⟨L.specialPrime D m q, inferInstance⟩
    Spec.map (CommRingCat.ofHom (StructureSheaf.stalkIso B x).symm.toRingHom) ≫
      (Spec (.of B)).fromSpecStalk x =
        Spec.map (CommRingCat.ofHom (algebraMap B (Localization.AtPrime x.asIdeal))) := by
  let B := (L.geometricDilatationStage D m).carrier
  let x : PrimeSpectrum B := ⟨L.specialPrime D m q, inferInstance⟩
  dsimp only
  rw [Spec.fromSpecStalk_eq' (CommRingCat.of B) x, ← Spec.map_comp]
  congr 1
  ext b
  exact (StructureSheaf.stalkIso B x).symm.commutes b

/-- The entire special-fibre stalk map is the localization map. -/
theorem specialStalk_residueMap
    (q : Ideal (L.componentResidueRing D m)) [q.IsPrime] :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := (L.geometricDilatationStage D m).carrier
    let C := κ ⊗[A] B
    let f : CommRingCat.of B ⟶ CommRingCat.of C := CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[A] C).toRingHom
    let x : PrimeSpectrum C := ⟨q, inferInstance⟩
    CommRingCat.ofHom (StructureSheaf.stalkIso B (PrimeSpectrum.comap f.hom x)).symm.toRingHom ≫
      CommRingCat.ofHom (Localization.localRingHom
        (PrimeSpectrum.comap f.hom x).asIdeal x.asIdeal f.hom rfl) ≫
      CommRingCat.ofHom (StructureSheaf.stalkIso C x).toRingHom =
        (Spec.sheafedSpaceMap f).hom.stalkMap x := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let B := (L.geometricDilatationStage D m).carrier
  let C := κ ⊗[A] B
  let f : CommRingCat.of B ⟶ CommRingCat.of C := CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : B →ₐ[A] C).toRingHom
  let x : PrimeSpectrum C := ⟨q, inferInstance⟩
  exact localRingHom_comp_stalkIso (R := CommRingCat.of B) (S := CommRingCat.of C) f x

/-- The same localization is formally smooth through its smooth source B. -/
theorem specialPrime_formallySmooth
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (q : Ideal (L.componentResidueRing D m)) [q.IsPrime] :
    Algebra.FormallySmooth A (Localization.AtPrime (L.specialPrime D m q)) := by
  let B := (L.geometricDilatationStage D m).carrier
  letI : Algebra.Smooth A B := L.geometricDilatationStage_smooth_of_initial_le D m hm
  infer_instance

/-- Essential finite type follows from the same smooth B and localization. -/
theorem specialPrime_essFiniteType
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (q : Ideal (L.componentResidueRing D m)) [q.IsPrime] :
    Algebra.EssFiniteType A (Localization.AtPrime (L.specialPrime D m q)) := by
  let B := (L.geometricDilatationStage D m).carrier
  letI : Algebra.Smooth A B := L.geometricDilatationStage_smooth_of_initial_le D m hm
  infer_instance

/-- Regular pi and reduced quotient are the norm lemma's local inputs. -/
theorem specialPrime_normInputs
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
    (hq : q ∈ minimalPrimes (L.componentResidueRing D m)) :
    let R := Localization.AtPrime (L.specialPrime D m q)
    IsRegular (algebraMap A R D.uniformizer) ∧
      IsReduced (R ⧸ Ideal.span ({algebraMap A R D.uniformizer} : Set R)) := by
  let R := Localization.AtPrime (L.specialPrime D m q)
  letI : IsDomain R := L.specialPrime_domain D m q hq hm
  have hpi : algebraMap A R D.uniformizer ≠ 0 := by
    haveI : Module.FaithfullyFlat A R := (L.specialPrime_faithfullyFlat D m q).2
    intro hz
    apply D.uniformizer_irreducible.ne_zero
    exact (FaithfulSMul.algebraMap_injective A R) (hz.trans (map_zero _).symm)
  letI : Field (R ⧸ Ideal.span ({algebraMap A R D.uniformizer} : Set R)) :=
    (L.specialPrime_residueField D m q hq hm).toField
  exact ⟨IsRegular.of_ne_zero hpi, inferInstance⟩

end LocalDensityMass.BasedLattice
