import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitFibres
import LocalDensityMass.Foundations.FlatDescent.LeftTensorGroupPoints
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupUnitDimension

/-! The whole stabilizer dimension survives field extension. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineGroupScalarDimension
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (AffineEtaleReduction.affine (A := k) R)] [Algebra.FiniteType k R]
  (E : Type u) [Field E] [Algebra k E]

/-- Whole affine group coordinates retain their dimension over every receiving field. -/
theorem tensor_dimension : ringKrullDim (E ⊗[k] R) = ringKrullDim R := by
  letI := LeftTensorGroup.groupObject (k := k) R E
  let ε := AffineEtaleReduction.counit (A := k) R
  exact (AffineEtaleReduction.krullDim_eq_rationalPoint (E ⊗[k] R)
    (IdentityDifferential.tensorCounit R ε E)).trans
      ((RationalPointScalarDimension.localKrullDim (E := E) ε).trans
        (AffineEtaleReduction.krullDim_eq_unit R).symm)

variable (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]

/-- The whole group Scheme has exactly the dimension of its Gamma ring. -/
theorem coordinate_dimension :
    topologicalKrullDim G.left = ringKrullDim (NaiveOrthogonal.globalRing G) :=
  (G.left.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq G.left.isoSpec.hom).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

/-- The field pullback, not a scalar dimension model, preserves dimension. -/
theorem dimension_baseChange :
    topologicalKrullDim ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) E)).obj G).left =
      topologicalKrullDim G.left := by
  let R := NaiveOrthogonal.globalRing G
  letI := ComponentAffine.globalFiniteType G
  letI : GrpObj (AffineEtaleReduction.affine (A := k) R) :=
    GrpObj.ofIso (ComponentAffine.globalIso G)
  let e := (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) E)).mapIso
    (ComponentAffine.globalIso G) ≪≫ LeftTensorGroup.iso (k := k) R E
  exact (e.hom.left.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom.left).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
      ((tensor_dimension R E).trans (coordinate_dimension G).symm))

/-- Every whole affine finite-type group has a finite nonnegative natural dimension. -/
theorem nat_dimension : ∃ n : ℕ, topologicalKrullDim G.left = (n : WithBot ENat) := by
  letI := GroupGammaUnitFibre.point_noetherian G
  obtain ⟨n,hn⟩ := FlatLocalDimension.exists_nat_dimension
    (RationalIdentity.PointRing (GroupGammaUnitFibre.counit G))
  exact ⟨n,(coordinate_dimension G).trans
    ((GroupGammaUnitFibre.global_krullDim_eq_unit G).trans hn)⟩

omit [Algebra k E] in
/-- Every field base map induces the algebra structure used in the dimension proof. -/
theorem dimension_pullback_of_baseMap
    (d : NaiveOrthogonal.Base (A := E) ⟶ NaiveOrthogonal.Base (A := k)) :
    topologicalKrullDim ((Over.pullback d).obj G).left = topologicalKrullDim G.left := by
  let φ : k →+* E := (Spec.preimage d).hom
  letI : Algebra k E := φ.toAlgebra
  have hd : GroupFiberNeighborhood.scalarBaseMap (A := k) E = d := by
    change Spec.map (Spec.preimage d) = d
    exact Spec.map_preimage d
  exact (congrArg (fun b : NaiveOrthogonal.Base (A := E) ⟶ NaiveOrthogonal.Base (A := k) =>
    topologicalKrullDim ((Over.pullback b).obj G).left) hd).symm.trans (dimension_baseChange E G)

end LocalDensityMass.AffineGroupScalarDimension

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]

open SubspaceGraphChart Module Opposite
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {X Y Z : Over (NaiveOrthogonal.Base (A := K))}

variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (Module.finrank K (s.get t))) ⊕ (Fin (Module.finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))


local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))



attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group

/-- The same whole stabilizer dimension survives every field base map. -/
theorem quotientFieldFlagStabilizer_scalar_dimension
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (E : Type u) [Field E]
    (d : NaiveOrthogonal.Base (A := E) ⟶ NaiveOrthogonal.Base (A := K)) :
    topologicalKrullDim ((Over.pullback d).obj
      (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)).left =
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left := by
  letI := L.quotientFieldFlagStabilizerGroup D m hm K s bs q
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).2
  exact AffineGroupScalarDimension.dimension_pullback_of_baseMap E _ d

/-- The whole stabilizer has a finite nonnegative dimension. -/
theorem quotientFieldFlagStabilizer_nat_dimension
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ t : ℕ, topologicalKrullDim
      (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left = (t : WithBot ENat) := by
  letI := L.quotientFieldFlagStabilizerGroup D m hm K s bs q
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).1
  letI := (L.quotientFieldFlagStabilizer_geometry D m hm K s bs q).2
  exact AffineGroupScalarDimension.nat_dimension _

/-- The exact whole closed inclusion gives the genuine stabilizer dimension bound. -/
theorem quotientFieldFlagStabilizer_dimension_le
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left ≤
      topologicalKrullDim (L.quotientFieldAmbientConnectedObject D m hm K).left := by
  letI := L.quotientFieldFlagStabilizer_closed D m hm K s bs q
  exact (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q).left.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le

/-- Every geometric fibre has the dimension of the same whole stabilizer. -/
theorem scheme_quotientFieldFlagOrbitGeometricFibre_dimension
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (E : Type u) [Field E] [IsAlgClosed E]
    (d : NaiveOrthogonal.Base (A := E) ⟶ NaiveOrthogonal.Base (A := K))
    (y : Over.mk d ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    topologicalKrullDim (pullback (C := Scheme)
      (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left) =
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left :=
  (L.quotientFieldFlagOrbitGeometricFibre_dimension D m hm K s bs q d y).trans
    (L.quotientFieldFlagStabilizer_scalar_dimension D m hm K s bs q E d)

/-- ONE natural dimension works for all geometric fibres over all fields. -/
theorem quotientFieldFlagOrbitGeometricFibre_uniform_nat_dimension
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ t : ℕ, topologicalKrullDim
        (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left = (t : WithBot ENat) ∧
      ∀ (E : Type u) [Field E] [IsAlgClosed E]
        (d : NaiveOrthogonal.Base (A := E) ⟶ NaiveOrthogonal.Base (A := K))
        (y : Over.mk d ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q),
        topologicalKrullDim (pullback (C := Scheme)
          (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left) = (t : WithBot ENat) := by
  obtain ⟨t,ht⟩ := L.quotientFieldFlagStabilizer_nat_dimension D m hm K s bs q
  exact ⟨t,ht,fun E _ _ d y =>
    (L.scheme_quotientFieldFlagOrbitGeometricFibre_dimension D m hm K s bs q E d y).trans ht⟩

/-- Dimensions of arbitrary geometric fibres agree, even over DIFFERENT field extensions. -/
theorem quotientFieldFlagOrbitGeometricFibres_dimension_eq
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (E E' : Type u) [Field E] [Field E'] [IsAlgClosed E] [IsAlgClosed E']
    (d : NaiveOrthogonal.Base (A := E) ⟶ NaiveOrthogonal.Base (A := K))
    (d' : NaiveOrthogonal.Base (A := E') ⟶ NaiveOrthogonal.Base (A := K))
    (y : Over.mk d ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q)
    (y' : Over.mk d' ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    topologicalKrullDim (pullback (C := Scheme)
      (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left) =
    topologicalKrullDim (pullback (C := Scheme)
      (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y'.left) :=
  (L.scheme_quotientFieldFlagOrbitGeometricFibre_dimension D m hm K s bs q E d y).trans
    (L.scheme_quotientFieldFlagOrbitGeometricFibre_dimension D m hm K s bs q E' d' y').symm

/-- The finite natural source/stabilizer dimensions and all fibre dimensions agree BEFORE subtraction. -/
theorem quotientFieldFlagOrbitGeometricFibre_nat_dimensions
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ h t : ℕ,
      topologicalKrullDim (L.quotientFieldAmbientConnectedObject D m hm K).left = (h : WithBot ENat) ∧
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left = (t : WithBot ENat) ∧
      t ≤ h ∧ ∀ (E : Type u) [Field E] [IsAlgClosed E]
        (d : NaiveOrthogonal.Base (A := E) ⟶ NaiveOrthogonal.Base (A := K))
        (y : Over.mk d ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q),
        topologicalKrullDim (pullback (C := Scheme)
          (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left) = (t : WithBot ENat) := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  obtain ⟨h,hh⟩ := AffineGroupScalarDimension.nat_dimension
    (L.quotientFieldAmbientConnectedObject D m hm K)
  obtain ⟨t,ht,hf⟩ := L.quotientFieldFlagOrbitGeometricFibre_uniform_nat_dimension D m hm K s bs q
  refine ⟨h,t,hh,ht,?_,hf⟩
  have hb := L.quotientFieldFlagStabilizer_dimension_le D m hm K s bs q
  rw [hh,ht] at hb
  exact_mod_cast hb

end LocalDensityMass.BasedLattice
