import LocalDensityMass.Geometry.Smoothening.SmootheningUniversal

/-! Same group law, naive comparison and terminal formulation law.
First-centre/chain/flat-closure group diagrams compose; smooth-test
comparison injection identifies the transported terminal group law with the
retained source law, without a group-law/model-identification certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal NaiveOrthogonal.FlatGroup.EtaleReduction AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The entire comparison respects the same retained group law. -/
theorem geometricDilatationSourceComparison_isMonHom (m : ℕ) :
    letI := NaiveOrthogonal.groupObject L.gram
    IsMonHom (L.geometricDilatationSourceComparisonOver D m) := by
  letI := NaiveOrthogonal.groupObject L.gram
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := FlatGroup.groupObject L.gram F
  letI : GrpObj (affine (A := A) (FlatGroup.CoordinateRing L.gram F)) := FlatGroup.groupObject L.gram F
  let c : affine (A := A) (L.geometricDilatationStage D m).carrier ⟶
      affine (A := A) (L.geometricDilatationStage D 0).carrier :=
    L.geometricDilatationChainComparisonOver D m
  let p : affine (A := A) (L.geometricDilatationStage D 0).carrier ⟶
      affine (A := A) (FlatGroup.CoordinateRing L.gram F) :=
    affineMap (L.geometricDilatationFirstCoordinateMap D)
  let q : affine (A := A) (FlatGroup.CoordinateRing L.gram F) ⟶
      Over.mk (projection L.gram) := FlatGroup.comparison L.gram F
  letI : IsMonHom c :=
    Chain.comparison_isMonHom F κ (AlgebraicClosure κ) D.reduction_surjective
      D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
      (L.geometricDilatationStage D 0) m
  letI : IsMonHom p :=
    FullDilatation.comparison_isMonHom L.gram F κ (AlgebraicClosure κ)
      D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
  letI : IsMonHom q := FlatGroup.comparison_isMonHom L.gram F
  have hi : IsMonHom (c ≫ p ≫ q) := inferInstance
  have he : L.geometricDilatationSourceComparisonOver D m = c ≫ p ≫ q :=
    L.geometricDilatationSourceComparisonOver_decompose D m
  exact he.symm ▸ hi

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Inverse morphisms are preserved by the same comparison. -/
theorem geometricDilatationSourceComparison_inv (m : ℕ) :
    letI := NaiveOrthogonal.groupObject L.gram
    GrpObj.inv ≫ L.geometricDilatationSourceComparisonOver D m =
      L.geometricDilatationSourceComparisonOver D m ≫ GrpObj.inv := by
  letI := NaiveOrthogonal.groupObject L.gram
  letI := L.geometricDilatationSourceComparison_isMonHom D m
  exact GrpObj.inv_hom _

/-- On every smooth scheme the eq2a map is a group equivalence
for the existing source law, not a newly supplied or transported law. -/
def geometricDilatationSource_smoothPointsMulEquiv (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom] :
    letI := NaiveOrthogonal.groupObject L.gram
    (X ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) ≃*
      (X ⟶ Over.mk (projection L.gram)) := by
  letI := NaiveOrthogonal.groupObject L.gram
  letI := L.geometricDilatationSourceComparison_isMonHom D m
  exact {
    toEquiv := L.geometricDilatationSource_smoothSchemeHomEquiv D m X
    map_mul' := fun x y => by
      change (x * y) ≫ L.geometricDilatationSourceComparisonOver D m =
        (x ≫ L.geometricDilatationSourceComparisonOver D m) * (y ≫ L.geometricDilatationSourceComparisonOver D m)
      exact MonObj.mul_comp x y _ }

/-- Every smooth-test point retains its naive comparison. -/
theorem geometricDilatationSource_smoothPointsMulEquiv_apply (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    (h : X ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    L.geometricDilatationSource_smoothPointsMulEquiv D m X h =
      h ≫ L.geometricDilatationSourceComparisonOver D m := rfl

/-- The same source represents h matrix isometries on all smooth
scheme tests, with their global scalar algebra and full matrix law. -/
def geometricDilatationSource_smoothIsometryPointsMulEquiv (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom] :
    (X ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) ≃*
      NaiveOrthogonal.Point L.gram (globalRing X) := by
  letI := NaiveOrthogonal.groupObject L.gram
  exact (L.geometricDilatationSource_smoothPointsMulEquiv D m X).trans
    (NaiveOrthogonal.schemePointsMulEquiv L.gram X)

/-- Every matrix point is the h coordinate evaluation. -/
theorem geometricDilatationSource_smoothIsometryPointsMulEquiv_apply (m : ℕ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    (h : X ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    L.geometricDilatationSource_smoothIsometryPointsMulEquiv D m X h =
      (NaiveOrthogonal.schemeRepresented L.gram).homEquiv
        (h ≫ L.geometricDilatationSourceComparisonOver D m) := rfl

/-- All smooth A-algebras have the exact h isometry points of
the same source carrier. Spec–Gamma equivalences preserve scalars. -/
def geometricDilatationSource_smoothAlgebraIsometryEquiv (m : ℕ)
    (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S] :
    ((L.geometricDilatationStage D m).carrier →ₐ[A] S) ≃ NaiveOrthogonal.Point L.gram S := by
  letI : Smooth (affine (A := A) S).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI := NaiveOrthogonal.groupObject L.gram
  exact (AffineEtaleReduction.coordinatesEquiv (A := A) (L.geometricDilatationStage D m).carrier (T := S)).symm.trans
    ((L.geometricDilatationSource_smoothPointsMulEquiv D m (affine (A := A) S)).toEquiv.trans
      (NaiveOrthogonal.affinePointsMulEquiv L.gram S).toEquiv)

/-- ALL matrix coordinates are obtained by the literal entire naive algebra map. -/
theorem geometricDilatationSource_smoothAlgebraIsometryEquiv_apply (m : ℕ)
    (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S]
    (f : (L.geometricDilatationStage D m).carrier →ₐ[A] S) :
    L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m S f =
      NaiveOrthogonal.represented L.gram (f.comp (L.geometricDilatationSourceCoordinateMap D m)) := by
  change NaiveOrthogonal.affinePointsMulEquiv L.gram S
    (affineMap f ≫ affineMap (L.geometricDilatationSourceCoordinateMap D m)) = _
  have he : affineMap f ≫ affineMap (L.geometricDilatationSourceCoordinateMap D m) =
      affineMap (f.comp (L.geometricDilatationSourceCoordinateMap D m)) :=
    (affineMap_comp (L.geometricDilatationSourceCoordinateMap D m) f).symm
  exact (congrArg (fun q : affine (A := A) S ⟶ Over.mk (projection L.gram) =>
      NaiveOrthogonal.affinePointsMulEquiv L.gram S q) he).trans
    (NaiveOrthogonal.affinePointsMulEquiv_affinePoint L.gram
      (f.comp (L.geometricDilatationSourceCoordinateMap D m)))

/-- Isometry points commute with every smooth-algebra scalar map;
the map itself is not assumed smooth or flat. -/
theorem geometricDilatationSource_smoothAlgebraIsometryEquiv_natural (m : ℕ)
    {S T : Type u} [CommRing S] [Algebra A S] [Algebra.Smooth A S]
    [CommRing T] [Algebra A T] [Algebra.Smooth A T]
    (φ : S →ₐ[A] T) (f : (L.geometricDilatationStage D m).carrier →ₐ[A] S) :
    L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m T (φ.comp f) =
      NaiveOrthogonal.Point.mapHom L.gram φ
        (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m S f) := by
  rw [geometricDilatationSource_smoothAlgebraIsometryEquiv_apply,
    geometricDilatationSource_smoothAlgebraIsometryEquiv_apply, AlgHom.comp_assoc]
  exact NaiveOrthogonal.represented_natural L.gram _ _

/-- The terminal same formulation's derived group structure EQUALS the retained
group, using comparison injection on the smooth product. -/
theorem geometricDilatationSmoothLiftInterface_groupObject (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    (L.geometricDilatationSmoothLiftInterface D m hm).groupObject =
      (L.geometricDilatationStage D m).group := by
  let G := L.geometricDilatationSmoothLiftInterface D m hm
  let E := affine (A := A) (L.geometricDilatationStage D m).carrier
  letI := NaiveOrthogonal.groupObject L.gram
  letI : Smooth E.hom := (L.geometricDilatationStage_terminalSmooth D m hm).2.2
  letI : Smooth (E ⊗ E).hom := by
    change Smooth (CategoryTheory.Limits.pullback.fst E.hom E.hom ≫ E.hom)
    infer_instance
  apply GrpObj.ext
  apply MonObj.ext
  apply (L.geometricDilatationSource_smoothSchemeHomEquiv D m (E ⊗ E)).injective
  change G.groupObject.toMonObj.mul ≫ L.geometricDilatationSourceComparisonOver D m =
    (L.geometricDilatationStage D m).group.toMonObj.mul ≫ L.geometricDilatationSourceComparisonOver D m
  have h₁ := G.comparison_isMonHom
  have h₂ := L.geometricDilatationSourceComparison_isMonHom D m
  exact h₁.mul_hom.trans h₂.mul_hom.symm

end LocalDensityMass.BasedLattice
