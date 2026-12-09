import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ProjectiveOrbitUnitFibre
import LocalDensityMass.Foundations.FlagVarieties.Orbits.RationalFibreStalk
import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Dimension
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Flat
import TauCeti.Algebra.AlgebraicGroup.Tangent.KrullDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-! Dimension addition on the projective orbit and its whole stabilizer fibre. -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitDimension

universe u

attribute [local instance] Over.cartesianMonoidalCategory

private theorem counit_fieldPoint {k R : Type u} [Field k] [CommRing R] [Bialgebra k R] :
    Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k R).toRingHom)
      (UnitFibreScheme.fieldPoint (k := k)) = TauCeti.Bialgebra.augmentationPoint k R := by
  rw [Spec.map_apply, TauCeti.Bialgebra.augmentationPoint, AlgHom.kernelPoint]
  exact congrArg (PrimeSpectrum.comap _) (@Subsingleton.elim (PrimeSpectrum k) inferInstance _ _)

variable {k : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- The whole stabilizer quotient has a finite natural dimension. -/
theorem exists_nat_stabilizer_dimension [IsAlgClosed k] (I : HopfIdeal k G) :
    ∃ n : ℕ, ringKrullDim (G ⧸ I.toIdeal) = (n : WithBot ENat) := by
  let : IsNoetherianRing (G ⧸ I.toIdeal) := Algebra.FiniteType.isNoetherianRing k _
  rw [← TauCeti.HopfAlgebra.ringKrullDim_augmentationStalk (k := k) (H := G ⧸ I.toIdeal)]
  exact FlatLocalDimension.exists_nat_dimension _

variable {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]
  (m : M) (hm : Module.IsUnimodular k m)

/-- The stalk at the orbit counit point has the dimension of the orbit range. -/
theorem orbitStalk_dimension [IsAlgClosed k] [IrreducibleSpace (PrimeSpectrum G)] :
    ringKrullDim ((projectiveOrbitScheme (H := G) m hm).presheaf.stalk
      (BorelProjectiveModel.basePoint G m hm (UnitFibreScheme.fieldPoint (k := k)))) =
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := G) m hm)) := by
  let q := toProjectiveOrbit (H := G) m hm
  let y := BorelProjectiveModel.basePoint G m hm
  let _ : IrreducibleSpace (Spec (.of G)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum G))
  let _ : IrreducibleSpace (projectiveOrbitScheme (H := G) m hm) :=
    Function.Surjective.irreducibleSpace q.continuous q.surjective
  have hfield : IsLocalRing.closedPoint k = UnitFibreScheme.fieldPoint (k := k) :=
    Subsingleton.elim _ _
  have hy : IsClosed {y (UnitFibreScheme.fieldPoint (k := k))} := by
    rw [← hfield]
    exact TauCeti.AlgebraicGeometry.isClosed_singleton_of_section
      (ProjectiveOrbitUnitFibre.basePoint_structure G m hm)
  exact (TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
    (projectiveOrbitToSpec (H := G) m hm) hy).trans
    (topologicalKrullDim_projectiveOrbitScheme (H := G) m hm)

/-- The orbit range has a finite natural dimension. -/
theorem exists_nat_orbit_dimension [IsAlgClosed k] [IrreducibleSpace (PrimeSpectrum G)] :
    ∃ n : ℕ, topologicalKrullDim (Set.range (projectiveOrbitMap (H := G) m hm)) =
      (n : WithBot ENat) := by
  rw [← orbitStalk_dimension G m hm]
  exact FlatLocalDimension.exists_nat_dimension _

/-- The orbit and its whole stabilizer fibre add to the dimension of the ambient group. -/
theorem dimension_add [IsAlgClosed k] [_root_.IsReduced G]
    [IrreducibleSpace (PrimeSpectrum G)] (I : HopfIdeal k G)
    (hI : (k ∙ m).stabilizerHopfIdeal G = I) :
    ringKrullDim G = topologicalKrullDim (Set.range (projectiveOrbitMap (H := G) m hm)) +
      ringKrullDim (G ⧸ I.toIdeal) := by
  let X := AffineEtaleReduction.affine (A := k) G
  let Y : Over (Spec (.of k)) := Over.mk (projectiveOrbitToSpec (H := G) m hm)
  let f : X ⟶ Y := Over.homMk (toProjectiveOrbit (H := G) m hm)
    (toProjectiveOrbit_projectiveOrbitToSpec (H := G) m hm)
  let e := Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k G).toRingHom)
  let a : 𝟙_ (Over (Spec (.of k))) ⟶ X := Over.homMk e (by
    change e ≫ Spec.map (CommRingCat.ofHom (algebraMap k G)) = 𝟙 _
    have h := Over.w (AffineEtaleReduction.affineMap (Bialgebra.counitAlgHom k G))
    change e ≫ Spec.map (CommRingCat.ofHom (algebraMap k G)) =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) at h
    exact h.trans (Spec.map_id _))
  let _ : IsAffineHom f.left := by
    change IsAffineHom (toProjectiveOrbit (H := G) m hm)
    infer_instance
  let _ : Flat f.left := by
    change Flat (toProjectiveOrbit (H := G) m hm)
    infer_instance
  let _ : LocallyOfFiniteType X.hom := by
    change LocallyOfFiniteType (Spec.algebraMap k G)
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let _ : LocallyOfFiniteType Y.hom := by
    change LocallyOfFiniteType (projectiveOrbitToSpec (H := G) m hm)
    infer_instance
  have h := RationalAffineNeighborhood.dimension_add f a
    (ProjectiveOrbitUnitFibre.inclusion G I) (ProjectiveOrbitUnitFibre.structureMap G I)
    (ProjectiveOrbitUnitFibre.isPullback G I m hm hI) (ProjectiveOrbitUnitFibre.unitPoint G I)
    (ProjectiveOrbitUnitFibre.unitPoint_inclusion G I)
    (ProjectiveOrbitUnitFibre.unitPoint_structureMap G I)
  change ringKrullDim ((Spec (.of G)).presheaf.stalk (e (UnitFibreScheme.fieldPoint (k := k)))) =
    ringKrullDim ((projectiveOrbitScheme (H := G) m hm).presheaf.stalk
      (BorelProjectiveModel.basePoint G m hm (UnitFibreScheme.fieldPoint (k := k)))) +
    ringKrullDim ((Spec (.of (G ⧸ I.toIdeal))).presheaf.stalk
      (ProjectiveOrbitUnitFibre.unitPoint G I (UnitFibreScheme.fieldPoint (k := k)))) at h
  rw [show e (UnitFibreScheme.fieldPoint (k := k)) = TauCeti.Bialgebra.augmentationPoint k G from
        counit_fieldPoint,
      show ProjectiveOrbitUnitFibre.unitPoint G I (UnitFibreScheme.fieldPoint (k := k)) =
          TauCeti.Bialgebra.augmentationPoint k (G ⧸ I.toIdeal) from counit_fieldPoint,
      TauCeti.HopfAlgebra.ringKrullDim_augmentationStalk (k := k) (H := G),
      orbitStalk_dimension G m hm,
      TauCeti.HopfAlgebra.ringKrullDim_augmentationStalk (k := k) (H := G ⧸ I.toIdeal)] at h
  exact h

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitDimension
