import LocalDensityMass.Geometry.Smoothening.SmoothSchemeCenterFactorization

/-! Constructed source smoothening and the same eq2a formulation.
The naive h group, flat closure, FIRST specialized full centre
and every retained saturated source step are connected by coordinate
maps. Smooth-test affine restrictions and section gluing derive
all scheme factors. No universal-property or model-identification certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal NaiveOrthogonal.FlatGroup.EtaleReduction AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance smootheningCoordinateCommRing : CommRing (FlatGroup.CoordinateRing L.gram F) :=
  Ideal.Quotient.commRing _

/-- The FIRST full-centre coordinate comparison, with same generators. -/
def geometricDilatationFirstCoordinateMap : FlatGroup.CoordinateRing L.gram F →ₐ[A]
    (L.geometricDilatationStage D 0).carrier := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact AffineDilatation.comparison A F (FlatGroup.CoordinateRing L.gram F) D.uniformizer
    (FullDilatation.generators L.gram F κ (AlgebraicClosure κ))

/-- Composed coordinates from the h NAIVE algebra to the stage, through flat closure and the same first/full successive centres. -/
def geometricDilatationSourceCoordinateMap (m : ℕ) : NaiveOrthogonal.Ring L.gram →ₐ[A]
    (L.geometricDilatationStage D m).carrier := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Chain.coordinateMap F κ (AlgebraicClosure κ) D.reduction_surjective
    D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
    (L.geometricDilatationStage D 0) m).comp
    ((L.geometricDilatationFirstCoordinateMap D).comp (FlatGroup.quotient L.gram F))

/-- The over-A comparison into the same naive h scheme. -/
def geometricDilatationSourceComparisonOver (m : ℕ) :
    affine (A := A) (L.geometricDilatationStage D m).carrier ⟶ Over.mk (projection L.gram) :=
  affineMap (L.geometricDilatationSourceCoordinateMap D m)

/-- Same retained finite chain comparison, with its residue scalars. -/
def geometricDilatationChainComparisonOver (m : ℕ) :
    affine (A := A) (L.geometricDilatationStage D m).carrier ⟶
      affine (A := A) (L.geometricDilatationStage D 0).carrier := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Chain.comparison F κ (AlgebraicClosure κ) D.reduction_surjective
    D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
    (L.geometricDilatationStage D 0) m

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Entire comparison retains the chain/first-centre/closure maps. -/
theorem geometricDilatationSourceComparisonOver_decompose (m : ℕ) :
    L.geometricDilatationSourceComparisonOver D m =
      L.geometricDilatationChainComparisonOver D m ≫
      affineMap (L.geometricDilatationFirstCoordinateMap D) ≫ FlatGroup.comparison L.gram F := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let c : (L.geometricDilatationStage D 0).carrier →ₐ[A]
      (L.geometricDilatationStage D m).carrier :=
    Chain.coordinateMap F κ (AlgebraicClosure κ) D.reduction_surjective
      D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
      (L.geometricDilatationStage D 0) m
  let i := L.geometricDilatationFirstCoordinateMap D
  let q := FlatGroup.quotient L.gram F
  have he : affineMap (c.comp (i.comp q)) = affineMap c ≫ affineMap i ≫ affineMap q :=
    (affineMap_comp (i.comp q) c).trans
      (congrArg (fun t : affine (A := A) (L.geometricDilatationStage D 0).carrier ⟶
        affine (A := A) (NaiveOrthogonal.Ring L.gram) => affineMap c ≫ t)
        (affineMap_comp q i))
  exact he

/-- Every stage has the unique morphism factor for all smooth A-schemes, with naive target and comparison. No finite-type/qc
restriction or local-centre/universal-property premise is added. -/
theorem geometricDilatationSource_existsUnique_smoothSchemeLift (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    (f : X ⟶ Over.mk (projection L.gram)) :
    ∃! h : X ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier,
      h ≫ L.geometricDilatationSourceComparisonOver D m = f := by
  letI := D.residueField_finite
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨φ, hφ, uφ⟩ := NaiveOrthogonal.existsUnique_flatSchemeLift L.gram F X f
  obtain ⟨ψ, hψ, uψ⟩ := FullDilatation.existsUnique_smoothSchemeLift L.gram F κ
    (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm)
    D.uniformizer D.uniformizer_irreducible X φ
  obtain ⟨h, hh, uh⟩ := Chain.existsUnique_smoothScheme_chainLift F κ
    D.reduction_surjective D.uniformizer D.uniformizer_irreducible
    (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm)
    (L.geometricDilatationStage D 0) m X ψ
  have hh0 : h ≫ L.geometricDilatationChainComparisonOver D m = ψ := hh
  have hψ0 : ψ ≫ affineMap (L.geometricDilatationFirstCoordinateMap D) = φ := hψ
  have uh0 : ∀ h', h' ≫ L.geometricDilatationChainComparisonOver D m = ψ → h' = h := uh
  have uψ0 : ∀ ψ', ψ' ≫ affineMap (L.geometricDilatationFirstCoordinateMap D) = φ → ψ' = ψ := uψ
  let c : affine (A := A) (L.geometricDilatationStage D m).carrier ⟶
      affine (A := A) (L.geometricDilatationStage D 0).carrier :=
    L.geometricDilatationChainComparisonOver D m
  let p : affine (A := A) (L.geometricDilatationStage D 0).carrier ⟶
      affine (A := A) (FlatGroup.CoordinateRing L.gram F) :=
    affineMap (L.geometricDilatationFirstCoordinateMap D)
  let q : affine (A := A) (FlatGroup.CoordinateRing L.gram F) ⟶
      Over.mk (projection L.gram) := FlatGroup.comparison L.gram F
  have hd : L.geometricDilatationSourceComparisonOver D m = c ≫ p ≫ q :=
    L.geometricDilatationSourceComparisonOver_decompose D m
  let h0 : X ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier := h
  refine ⟨h0, ?_, ?_⟩
  · have he1 : (h0 ≫ c) ≫ p = φ :=
      (congrArg (fun t : X ⟶ affine (A := A) (L.geometricDilatationStage D 0).carrier =>
        t ≫ p) hh0).trans hψ0
    have he2 : ((h0 ≫ c) ≫ p) ≫ q = f :=
      (congrArg (fun t : X ⟶ affine (A := A) (FlatGroup.CoordinateRing L.gram F) =>
        t ≫ q) he1).trans hφ
    have he : h0 ≫ (c ≫ p ≫ q) = f :=
      (Category.assoc h0 c (p ≫ q)).symm.trans
        ((Category.assoc (h0 ≫ c) p q).symm.trans he2)
    exact (congrArg (fun t : affine (A := A) (L.geometricDilatationStage D m).carrier ⟶
      Over.mk (projection L.gram) => h0 ≫ t) hd).trans he
  · intro h' hh'
    apply uh0
    apply uψ0
    apply uφ
    have ht : h' ≫ (c ≫ p ≫ q) = f :=
      (congrArg (fun t : affine (A := A) (L.geometricDilatationStage D m).carrier ⟶
        Over.mk (projection L.gram) => h' ≫ t) hd).symm.trans hh'
    exact (Category.assoc (h' ≫ c) p q).trans
      ((Category.assoc h' c (p ≫ q)).trans ht)

/-- Source eq2a on every smooth scheme, retaining postcomposition by
the entire naive map. Terminal smoothness is a separate derived field. -/
def geometricDilatationSource_smoothSchemeHomEquiv (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom] :
    (X ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) ≃
      (X ⟶ Over.mk (projection L.gram)) :=
  Equiv.ofBijective (fun h => h ≫ L.geometricDilatationSourceComparisonOver D m) (by
    constructor
    · intro h₁ h₂ he
      obtain ⟨h, hh, uh⟩ := L.geometricDilatationSource_existsUnique_smoothSchemeLift D m X
        (h₁ ≫ L.geometricDilatationSourceComparisonOver D m)
      exact (uh h₁ rfl).trans (uh h₂ he.symm).symm
    · intro f
      obtain ⟨h, hh, _⟩ := L.geometricDilatationSource_existsUnique_smoothSchemeLift D m X f
      exact ⟨h, hh⟩)

/-- Every smooth-test map is sent to its same naive comparison. -/
theorem geometricDilatationSource_smoothSchemeHomEquiv_apply (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    (h : X ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    L.geometricDilatationSource_smoothSchemeHomEquiv D m X h =
      h ≫ L.geometricDilatationSourceComparisonOver D m := rfl

/-- Unique lifts commute with every map between smooth scheme tests;
the test morphism itself is not assumed smooth/flat. -/
theorem geometricDilatationSource_smoothSchemeHomEquiv_natural (m : ℕ)
    {X Y : Over (Base (A := A))} [Smooth X.hom] [Smooth Y.hom]
    (q : X ⟶ Y) (f : Y ⟶ Over.mk (projection L.gram)) :
    (L.geometricDilatationSource_smoothSchemeHomEquiv D m X).symm (q ≫ f) =
      q ≫ (L.geometricDilatationSource_smoothSchemeHomEquiv D m Y).symm f := by
  apply (L.geometricDilatationSource_smoothSchemeHomEquiv D m X).injective
  rw [Equiv.apply_symm_apply, geometricDilatationSource_smoothSchemeHomEquiv_apply, Category.assoc]
  have h := (L.geometricDilatationSource_smoothSchemeHomEquiv D m Y).apply_symm_apply f
  change (L.geometricDilatationSource_smoothSchemeHomEquiv D m Y).symm f ≫
    L.geometricDilatationSourceComparisonOver D m = f at h
  rw [h]

/-- Ordinary scheme maps retain both equations at every stage. -/
theorem geometricDilatationSource_existsUnique_smoothSchemeFactorization (m : ℕ)
    (X : Scheme.{u}) (s : X ⟶ Base (A := A)) [Smooth s]
    (f : X ⟶ NaiveOrthogonal.scheme L.gram) (hf : f ≫ projection L.gram = s) :
    ∃! h : X ⟶ (affine (A := A) (L.geometricDilatationStage D m).carrier).left,
      h ≫ (L.geometricDilatationSourceComparisonOver D m).left = f ∧
      h ≫ (affine (A := A) (L.geometricDilatationStage D m).carrier).hom = s := by
  letI : Smooth (Over.mk s).hom := inferInstanceAs (Smooth s)
  obtain ⟨h, hh, uh⟩ := L.geometricDilatationSource_existsUnique_smoothSchemeLift D m
    (Over.mk s) (Over.homMk f hf)
  refine ⟨h.left, ⟨congrArg (fun k => k.left) hh, Over.w h⟩, ?_⟩
  intro h' hh'
  have he := uh (Over.homMk h' hh'.2) (by apply Over.OverMorphism.ext; exact hh'.1)
  exact congrArg (fun k => k.left) he

/-- CONSTRUCT the same eq2a formulation from the numerically terminal source.
All fields, including the all-smooth-test universal property, are derived. This
is not a Cho-model/isometry/component/volume identification. -/
def geometricDilatationSmoothLiftInterface (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    NaiveOrthogonal.SmoothLiftInterface L.gram where
  model := (affine (A := A) (L.geometricDilatationStage D m).carrier).left
  structureMap := (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
  smooth := (L.geometricDilatationStage_terminalSmooth D m hm).2.2
  locallyOfFiniteType := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  quasiCompact := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom
      (algebraMap A (L.geometricDilatationStage D m).carrier)))
    infer_instance
  comparison := (L.geometricDilatationSourceComparisonOver D m).left
  comparison_over := Over.w (L.geometricDilatationSourceComparisonOver D m)
  lift_unique := by
    intro X s hs hft hqc f hf
    letI := hs
    exact L.geometricDilatationSource_existsUnique_smoothSchemeFactorization D m X s f hf

/-- The terminal same formulation retains every naive comparison coordinate. -/
theorem geometricDilatationSmoothLiftInterface_comparison (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    (L.geometricDilatationSmoothLiftInterface D m hm).comparison =
      (geometricDilatationSourceComparisonOver L D m).left := rfl

/-- Canonical constructed inhabitant of same formulation at its initial defect, without a stage/smoothening/universal-property certificate. -/
def geometricSmoothLiftInterface : NaiveOrthogonal.SmoothLiftInterface L.gram :=
  L.geometricDilatationSmoothLiftInterface D
    (L.geometricDilatationStage_identityDefect D 0) le_rfl

/-- The conditional reflection-family lift now applies to the
constructed smoothening, preserving both equations. -/
theorem existsUnique_geometricReflectionModelLift (π : A) (i : ℕ) (hπ : π ≠ 0) :
    ∃! g : L.reflectionOpenScheme π i hπ ⟶ (L.geometricSmoothLiftInterface D).model,
      g ≫ (L.geometricSmoothLiftInterface D).comparison = L.reflectionNaiveMorphism π i hπ ∧
      g ≫ (L.geometricSmoothLiftInterface D).structureMap = L.reflectionOpenProjection π i hπ :=
  L.existsUnique_reflectionModelLift π i hπ (L.geometricSmoothLiftInterface D)

end LocalDensityMass.BasedLattice
