import LocalDensityMass.Geometry.Smoothening.SmoothModelWholePoint
import LocalDensityMass.Foundations.GroupSchemes.WholeRhoModelMap
import LocalDensityMass.Foundations.Unipotence.AffineAdditiveTorsorScheme

/-! Both coordinate composites identify the integral models. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal.FlatGroup.EtaleReduction AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same whole monoid matrix commutes with every receiving algebra map. -/
theorem unitMonoidMatrix_natural {R S : Type u}
    [CommRing R] [Algebra A R] [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (g : L.unitMonoid D R) :
    L.unitMonoidMatrix D S (L.unitMonoidScalarMap D f g)=
      (L.unitMonoidMatrix D R g).map f := by
  rw [L.unitMonoidMatrix_coordinates D S,
    L.unitMonoidMatrix_coordinates D R]
  change 1+L.stableTensorMatrix D S
    (TensorProduct.map f.toLinearMap LinearMap.id g.val.snd)=_
  rw [L.stableTensorMatrix_natural D R f,
    Matrix.map_add f f.map_add,Matrix.map_one f f.map_zero f.map_one]

/-- Both naive arrays are natural on arbitrary receiving algebras. -/
theorem wholeRhoNaivePoint_natural (R : Type u) [CommRing R] [Algebra A R]
    {S : Type u} [CommRing S] [Algebra A S] (f : R →ₐ[A] S)
    (h : L.wholeRhoFibreRing D →ₐ[A] R) :
    L.wholeRhoNaivePoint D S (f.comp h)=
      NaiveOrthogonal.Point.mapHom L.gram f (L.wholeRhoNaivePoint D R h) := by
  apply NaiveOrthogonal.Point.ext
  · rw [L.wholeRhoNaivePoint_matrix D S,
      L.wholeRhoFibrePointEquiv_natural D R f h]
    change L.unitMonoidMatrix D S
      (L.unitMonoidScalarMap D f (L.wholeRhoFibrePointEquiv D R h).val.val)=_
    exact L.unitMonoidMatrix_natural D f _
  · rw [L.wholeRhoNaivePoint_inverse D S,
      L.wholeRhoFibrePointEquiv_natural D R f h]
    change L.unitMonoidMatrix D S
      (L.unitMonoidScalarMap D f ((L.wholeRhoFibrePointEquiv D R h).val⁻¹).val)=_
    exact L.unitMonoidMatrix_natural D f _

/-- The whole naive coordinate triangle is represented on every receiving ring. -/
theorem wholeRhoNaiveCoordinateMap_point (R : Type u) [CommRing R] [Algebra A R]
    (h : L.wholeRhoFibreRing D →ₐ[A] R) :
    NaiveOrthogonal.represented L.gram (h.comp (L.wholeRhoNaiveCoordinateMap D))=
      L.wholeRhoNaivePoint D R h := by
  rw [NaiveOrthogonal.represented_natural]
  change (NaiveOrthogonal.represented L.gram (NaiveOrthogonal.lift L.gram
    (L.wholeRhoNaivePoint D (L.wholeRhoFibreRing D) (AlgHom.id A _)))).map L.gram h=_
  rw [NaiveOrthogonal.represented_lift]
  exact (L.wholeRhoNaivePoint_natural D (L.wholeRhoFibreRing D) h
    (AlgHom.id A _)).symm

variable [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- The whole point recovers both stored arrays. -/
theorem smoothSourceWholeRhoPoint_naive
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.wholeRhoNaivePoint D (L.geometricDilatationStage D m).carrier
      (L.smoothSourceWholeRhoPoint D m hm p)=p := by
  apply NaiveOrthogonal.Point.ext
  · exact L.smoothSourceWholeRhoPoint_matrix D m hm p
  · exact L.smoothSourceWholeRhoPoint_inverse_matrix D m hm p

/-- The reverse coordinate arrow preserves the entire naive comparison. -/
theorem smooth_model_toWholeRhoCoordinateMap_comparison :
    (L.smoothModelToWholeRhoCoordinateMap D m hm).comp
      (L.wholeRhoNaiveCoordinateMap D)=L.geometricDilatationSourceCoordinateMap D m := by
  letI := (L.geometricDilatationStage_terminalSmooth D m hm).1
  apply (NaiveOrthogonal.represented L.gram).injective
  rw [L.wholeRhoNaiveCoordinateMap_point D]
  change L.wholeRhoNaivePoint D (L.geometricDilatationStage D m).carrier
    (L.smoothSourceWholeRhoPoint D m hm (L.smoothSourceIsometry D m hm))=_
  rw [L.smoothSourceWholeRhoPoint_naive D m hm]
  exact (L.geometricDilatationSource_smoothAlgebraIsometryEquiv_apply D m _ (AlgHom.id A _)).trans
    (congrArg (NaiveOrthogonal.represented L.gram) (AlgHom.id_comp _))

/-- The smooth-coordinate composite is the whole identity. -/
theorem smooth_model_coordinate_composite :
    (L.smoothModelToWholeRhoCoordinateMap D m hm).comp
      (L.wholeRhoToSourceCoordinateMap D m)=
        AlgHom.id A (L.geometricDilatationStage D m).carrier := by
  letI := (L.geometricDilatationStage_terminalSmooth D m hm).1
  apply (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m
    (L.geometricDilatationStage D m).carrier).injective
  rw [L.geometricDilatationSource_smoothAlgebraIsometryEquiv_apply D m,
    L.geometricDilatationSource_smoothAlgebraIsometryEquiv_apply D m,
    AlgHom.comp_assoc,L.wholeRhoToSourceCoordinateMap_comparison D m,
    L.smooth_model_toWholeRhoCoordinateMap_comparison D m hm,AlgHom.id_comp]

/-- The whole fibre composite is the identity,using flatness of Q internally only. -/
theorem wholeRhoCoordinate_composite :
    (L.wholeRhoToSourceCoordinateMap D m).comp
      (L.smoothModelToWholeRhoCoordinateMap D m hm)=
        AlgHom.id A (L.wholeRhoFibreRing D) := by
  letI : AddCommGroup (L.stableEnd D) := Module.addCommMonoidToAddCommGroup A
  letI := L.wholeRhoFibre_smooth D
  have h : NaiveOrthogonal.represented L.gram
      (((L.wholeRhoToSourceCoordinateMap D m).comp
        (L.smoothModelToWholeRhoCoordinateMap D m hm)).comp (L.wholeRhoNaiveCoordinateMap D))=
      NaiveOrthogonal.represented L.gram
        ((AlgHom.id A (L.wholeRhoFibreRing D)).comp (L.wholeRhoNaiveCoordinateMap D)) := by
    rw [AlgHom.comp_assoc,L.smooth_model_toWholeRhoCoordinateMap_comparison D m hm,
      L.wholeRhoToSourceCoordinateMap_comparison D m,AlgHom.id_comp]
  rw [L.wholeRhoNaiveCoordinateMap_point D,
    L.wholeRhoNaiveCoordinateMap_point D] at h
  have hu := L.unitMonoidMatrix_injective D (L.wholeRhoFibreRing D)
    (congrArg NaiveOrthogonal.Point.matrix h)
  apply Ideal.Quotient.algHom_ext A
  apply (PrincipalOpen.pointEquiv (L.unitDeterminantPolynomial D)).injective
  apply Subtype.ext
  apply (L.unitCoordinatesEquiv D (L.wholeRhoFibreRing D)).injective
  simpa only [PrincipalOpen.pointEquiv,Equiv.coe_fn_mk,L.wholeRhoFibrePointEquiv_val D (L.wholeRhoFibreRing D),
    L.unitOpenPointEquiv_val D (L.wholeRhoFibreRing D)] using hu

/-- The whole integral coordinate rings are canonically isomorphic. -/
def wholeRhoSourceAlgEquiv :
    L.wholeRhoFibreRing D ≃ₐ[A] (L.geometricDilatationStage D m).carrier :=
  AlgEquiv.ofAlgHom (L.smoothModelToWholeRhoCoordinateMap D m hm)
    (L.wholeRhoToSourceCoordinateMap D m)
    (L.smooth_model_coordinate_composite D m hm) (L.wholeRhoCoordinate_composite D m hm)

/-- The forward algebra leg is the same constructed reverse coordinate arrow. -/
theorem wholeRhoSourceAlgEquiv_forward :
    (L.wholeRhoSourceAlgEquiv D m hm).toAlgHom=L.smoothModelToWholeRhoCoordinateMap D m hm := rfl

/-- The inverse algebra leg is the same source arrow. -/
theorem wholeRhoSourceAlgEquiv_inverse :
    (L.wholeRhoSourceAlgEquiv D m hm).symm.toAlgHom=L.wholeRhoToSourceCoordinateMap D m := rfl

/-- The reverse scheme leg retains the same A-structure. -/
def smoothModelToWholeRhoOverMap :
    affine (A := A) (L.geometricDilatationStage D m).carrier ⟶
      affine (A := A) (L.wholeRhoFibreRing D) :=
  affineMap (L.smoothModelToWholeRhoCoordinateMap D m hm)

/-- Integral models are isomorphic over the same base-A. -/
def wholeRhoSourceOverIso :
    affine (A := A) (L.geometricDilatationStage D m).carrier ≅
      affine (A := A) (L.wholeRhoFibreRing D) :=
  AffineAdditiveTorsorScheme.affineIso A (L.wholeRhoSourceAlgEquiv D m hm)

/-- Both scheme arrows use the forward coordinate map. -/
theorem wholeRhoSourceOverIso_hom :
    (L.wholeRhoSourceOverIso D m hm).hom=L.smoothModelToWholeRhoOverMap D m hm := rfl

/-- Both scheme arrows use the inverse coordinate map. -/
theorem wholeRhoSourceOverIso_inv :
    (L.wholeRhoSourceOverIso D m hm).inv=L.wholeRhoToSourceOverMap D m := rfl

/-- The reverse naive triangle commutes as whole scheme morphisms. -/
theorem smooth_model_toWholeRhoOverMap_comparison :
    L.smoothModelToWholeRhoOverMap D m hm ≫ affineMap (L.wholeRhoNaiveCoordinateMap D)=
      L.geometricDilatationSourceComparisonOver D m := by
  change affineMap (L.smoothModelToWholeRhoCoordinateMap D m hm) ≫
    affineMap (L.wholeRhoNaiveCoordinateMap D)=affineMap (L.geometricDilatationSourceCoordinateMap D m)
  rw [←affineMap_comp,L.smooth_model_toWholeRhoCoordinateMap_comparison D m hm]

end LocalDensityMass.BasedLattice
