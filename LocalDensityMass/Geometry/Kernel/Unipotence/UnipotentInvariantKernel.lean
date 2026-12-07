import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ClosedSubgroupLine
import LocalDensityMass.Foundations.Representations.RepresentationOrbit
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineNormalCokernel
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ClosedFieldInvariantQuotient
import LocalDensityMass.Lattice.UnitriangularWeightedCoordinates

/-! The invariant projection has the closed unipotent subgroup
as its entire kernel. The old whole alternating-line stabilizer and
universal unipotence fix the same primitive vector. No subgroup is reduced. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj BigOperators
universe u
namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H] [IsAffine H.left]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Basis (Fin n) k V) (r : Representation H b) (v w : Fin n → k)

/-- A preserved primitive line in an arbitrary affine unipotent group
fixes its same vector on every Scheme test. -/
theorem primitive_line_fixed (hp : dotProduct w v = 1)
    (hl : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H),
      ∃ c : NaiveOrthogonal.globalRing X,
        (RepresentationOrbit.arrays H b r X p).matrix.mulVec (PrimitiveLine.extend _ v) =
          c • PrimitiveLine.extend _ v)
    (hH : IsUnipotent H)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H) :
    (RepresentationOrbit.arrays H b r X p).matrix.mulVec (PrimitiveLine.extend _ v) =
      PrimitiveLine.extend _ v := by
  let R := NaiveOrthogonal.globalRing H
  let : GrpObj (AffineEtaleReduction.affine (A := k) R) := AffineFieldFlat.coordinateGroup H
  let : IsAffine (AffineEtaleReduction.affine (A := k) R).left := inferInstanceAs (IsAffine (Spec _))
  let : GrpObj (Unitriangular.glObject k n) := NaiveOrthogonal.groupObject 0
  let e := ComponentAffine.globalIso H
  let : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  let : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom e
  let r' : Representation (AffineEtaleReduction.affine (A := k) R) b :=
    ⟨e.inv ≫ r.morphism,CategoryTheory.instIsMonHomComp _ _⟩
  have hR : IsUnipotent (AffineEtaleReduction.affine (A := k) R) :=
    unipotent_of_group_iso e hH
  have hl' (T : Type u) [CommRing T] [Algebra k T]
      (z : AffineEtaleReduction.affine (A := k) T ⟶ AffineEtaleReduction.affine (A := k) R) :
      ∃ c : T, (matrixPoints _ b r' T z).matrix.mulVec (PrimitiveLine.extend T v) =
        c • PrimitiveLine.extend T v := by
    obtain ⟨c,hc⟩ := hl (AffineEtaleReduction.affine (A := k) T) (z ≫ e.inv)
    refine ⟨NaiveOrthogonal.affineGlobalEquiv T c,?_⟩
    have he := PrimitiveLine.line_map v (NaiveOrthogonal.affineGlobalEquiv T).toAlgHom _ c hc
    change (NaiveOrthogonal.affinePointsMulEquiv 0 T
      (z ≫ (e.inv ≫ r.morphism))).matrix.mulVec _ = _
    have ht := Category.assoc z e.inv r.morphism
    exact (congrArg (fun a => (NaiveOrthogonal.affinePointsMulEquiv 0 T a).matrix.mulVec
      (PrimitiveLine.extend T v)) ht.symm).trans he
  have hh := PrimitiveLine.vector_fixed R b r' v w hp hl' hR
    (NaiveOrthogonal.globalRing X)
    (AffineEtaleReduction.affineMap (NaiveOrthogonal.affineOverHomEquiv R X (p ≫ e.hom)))
  have he := PrimitiveLine.matrixPoints_from_scheme R b r' X (p ≫ e.hom)
  have hfix := (congrArg (fun a => a.matrix.mulVec
    (PrimitiveLine.extend (NaiveOrthogonal.globalRing X) v)) he).symm.trans hh
  simpa only [RepresentationOrbit.arrays,r',Category.assoc,Iso.hom_inv_id_assoc] using hfix
end LocalDensityMass.SchemeLinear

namespace LocalDensityMass.ClosedSubgroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [LocallyOfFiniteType G.hom] [IsAffine H.left]
  (jSub : H ⟶ G) [IsMonHom jSub] [IsClosedImmersion jSub.left]
local instance invariantKernelCarrierFinite : Module.Finite k (finiteCoordinateCarrier (jSub := jSub)) :=
  subgroupRepCarrierFinite (jSub := jSub)
local instance invariantKernelTensorTarget : GrpObj (Unitriangular.glObject k
    (Fintype.card (tensorIndex (jSub := jSub) (idealTensorDegree (jSub := jSub))))) :=
  NaiveOrthogonal.groupObject 0

/-- Restrict the OLD tensor representation to the same whole subgroup. -/
def alternatingRestrictedRepresentation : SchemeLinear.Representation H
    (tensorCoordinateBasis (jSub := jSub) (idealTensorDegree (jSub := jSub))) :=
  ⟨jSub ≫ (idealTensorSchemeRepresentation (jSub := jSub)).morphism,
    CategoryTheory.instIsMonHomComp _ _⟩

/-- Base-field contraction from the OLD adapted basis. -/
def alternatingPrimitiveRow :
    Fin (Fintype.card (tensorIndex (jSub := jSub) (idealTensorDegree (jSub := jSub)))) → k :=
  (FiniteTensorMatrix.numbered _ (AdaptedSubspace.backwardBasis
    (idealAdaptedCoordinates (jSub := jSub)) k (finiteCoordinateBasis (jSub := jSub))))
    (FiniteTensorMatrix.number _ _ (idealAdaptedCoordinates (jSub := jSub)).tuple)

/-- The same alternating vector retains its primitive pairing one. -/
theorem alternatingPrimitiveRow_pairing :
    dotProduct (alternatingPrimitiveRow (jSub := jSub))
      (alternatingLineCoordinates (jSub := jSub) k) = 1 := by
  have he := congrFun (Matrix.submatrix_mulVec_equiv
    (FiniteTensorMatrix.power _ (AdaptedSubspace.backwardBasis
      (idealAdaptedCoordinates (jSub := jSub)) k (finiteCoordinateBasis (jSub := jSub))))
    (alternatingLineCoordinates (jSub := jSub) k)
    (FiniteTensorMatrix.number _ (idealTensorDegree (jSub := jSub))).symm
    (FiniteTensorMatrix.number _ (idealTensorDegree (jSub := jSub))).symm)
      (FiniteTensorMatrix.number _ _ (idealAdaptedCoordinates (jSub := jSub)).tuple)
  have hp : ((FiniteTensorMatrix.power _ (AdaptedSubspace.backwardBasis
      (idealAdaptedCoordinates (jSub := jSub)) k
      (finiteCoordinateBasis (jSub := jSub)))).mulVec
      (alternatingLineCoordinates (jSub := jSub) k ∘
        FiniteTensorMatrix.number _ (idealTensorDegree (jSub := jSub))))
      (idealAdaptedCoordinates (jSub := jSub)).tuple = 1 := by
    simpa only [alternatingLineCoordinates,Function.comp_def,Equiv.symm_apply_apply] using
      alternatingLine_primitive (jSub := jSub) k
  simp only [Function.comp_apply,Equiv.symm_symm,Equiv.symm_apply_apply] at he
  simpa [alternatingPrimitiveRow,FiniteTensorMatrix.numbered,
    Matrix.submatrix,Matrix.of,Matrix.mulVec] using he.trans hp

theorem alternatingCoordinates_extend (T : Type u) [CommRing T] [Algebra k T] :
    PrimitiveLine.extend T (alternatingLineCoordinates (jSub := jSub) k) =
      alternatingLineCoordinates (jSub := jSub) T := by
  funext i
  exact alternatingLineCoordinates_scalar (jSub := jSub) T i

/-- Universal unipotence fixes the same old vector, with every test retained. -/
theorem alternatingVector_fixed_allScheme (hH : SchemeLinear.IsUnipotent H)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H) :
    (tensorPointArrays (jSub := jSub) (idealTensorDegree (jSub := jSub)) X (p ≫ jSub)).matrix.mulVec
      (alternatingLineCoordinates (jSub := jSub) (NaiveOrthogonal.globalRing X)) =
      alternatingLineCoordinates (jSub := jSub) (NaiveOrthogonal.globalRing X) := by
  have hl (Y : Over (NaiveOrthogonal.Base (A := k))) (y : Y ⟶ H) :
      ∃ c : NaiveOrthogonal.globalRing Y,
      (RepresentationOrbit.arrays H
        (tensorCoordinateBasis (jSub := jSub) (idealTensorDegree (jSub := jSub)))
        (alternatingRestrictedRepresentation (jSub := jSub)) Y y).matrix.mulVec
          (PrimitiveLine.extend _ (alternatingLineCoordinates (jSub := jSub) k)) =
        c • PrimitiveLine.extend _ (alternatingLineCoordinates (jSub := jSub) k) := by
    simpa only [RepresentationOrbit.arrays,alternatingRestrictedRepresentation,
      Category.assoc,idealTensorSchemeRepresentation,tensorPointArrays,
      alternatingCoordinates_extend] using alternatingLine_subgroup_allScheme (jSub := jSub) Y y
  have h := SchemeLinear.primitive_line_fixed H
    (tensorCoordinateBasis (jSub := jSub) (idealTensorDegree (jSub := jSub)))
    (alternatingRestrictedRepresentation (jSub := jSub))
    (alternatingLineCoordinates (jSub := jSub) k) (alternatingPrimitiveRow (jSub := jSub))
    (alternatingPrimitiveRow_pairing (jSub := jSub)) hl hH X p
  simpa only [RepresentationOrbit.arrays,alternatingRestrictedRepresentation,
    Category.assoc,idealTensorSchemeRepresentation,tensorPointArrays,
    alternatingCoordinates_extend] using h
end LocalDensityMass.ClosedSubgroup

namespace LocalDensityMass.UnipotentInvariantKernel
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [LocallyOfFiniteType G.hom] [IsAffine H.left]
  (j : H ⟶ G) [IsMonHom j] [IsClosedImmersion j.left]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j X).range.Normal)
/-- Old invariant object. The normality argument fixes its group parent. -/
def object (_hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)),
    (GroupSchemeKernel.pointHom j X).range.Normal) := RightInvariantAffine.object j
/-- The same invariant projection, with its normality parent retained. -/
def projection : G ⟶ object j hN := RightInvariantAffine.projection j
local notation "Q" => object j hN
local notation "π" => projection j hN
local instance quotientGroup : GrpObj Q := RightInvariantAffine.group j hN
local instance projectionHom : IsMonHom π := RightInvariantAffine.projection_isMonHom j hN
local instance quotientAffine : IsAffine (Q).left := inferInstanceAs (IsAffine (Spec _))
local instance subgroupMono : Mono j := Over.mono_of_mono_left _
local instance kernelGroup : GrpObj (GroupSchemeKernel.object π) := GroupSchemeKernel.groupObject π
local instance kernelHom : IsMonHom (GroupSchemeKernel.inclusion π) := GroupSchemeKernel.inclusion_isMonHom π
local instance kernelMono : Mono (GroupSchemeKernel.inclusion π) := GroupSchemeKernel.inclusion_mono π

/-- Whole subgroup unipotence fixes the Chevalley vector internally. -/
theorem kernel_lifts (hH : SchemeLinear.IsUnipotent H)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G)
    (hp : p ≫ π = 1) : ∃! a : X ⟶ H, a ≫ j = p := by
  have hv (Y : Over (NaiveOrthogonal.Base (A := k))) (y : Y ⟶ H) :
      (RepresentationOrbit.arrays G
        (ClosedSubgroup.tensorCoordinateBasis (jSub := j) (ClosedSubgroup.idealTensorDegree (jSub := j)))
        (ClosedSubgroup.idealTensorSchemeRepresentation (jSub := j)) Y (y ≫ j)).matrix.mulVec
        (PrimitiveLine.extend _ (ClosedSubgroup.alternatingLineCoordinates (jSub := j) k)) =
        PrimitiveLine.extend _ (ClosedSubgroup.alternatingLineCoordinates (jSub := j) k) := by
    simpa only [RepresentationOrbit.arrays,ClosedSubgroup.tensorPointArrays,
      ClosedSubgroup.idealTensorSchemeRepresentation,ClosedSubgroup.alternatingCoordinates_extend] using
      ClosedSubgroup.alternatingVector_fixed_allScheme j hH Y y
  have hf := RepresentationOrbit.kernel_fixed G
    (ClosedSubgroup.tensorCoordinateBasis (jSub := j) (ClosedSubgroup.idealTensorDegree (jSub := j)))
    (ClosedSubgroup.idealTensorSchemeRepresentation (jSub := j))
    (ClosedSubgroup.alternatingLineCoordinates (jSub := j) k) j hv X p (by
      change p ≫ π = (1 : X ⟶ G) ≫ π
      rw [hp,MonObj.one_comp])
  apply (ClosedSubgroup.alternatingLine_stabilizer_allScheme (jSub := j) X p).mp
  refine ⟨1,?_⟩
  simpa only [RepresentationOrbit.arrays,ClosedSubgroup.tensorPointArrays,
    ClosedSubgroup.idealTensorSchemeRepresentation,ClosedSubgroup.alternatingCoordinates_extend,one_smul] using hf

/-- Both directions concern the entire subgroup on every Scheme. -/
theorem kernel_iff (hH : SchemeLinear.IsUnipotent H)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    p ≫ π = 1 ↔ ∃! a : X ⟶ H, a ≫ j = p := by
  constructor
  · exact kernel_lifts j hN hH X p
  · rintro ⟨a,rfl,_⟩
    have hk : j ≫ π = 1 := AffineNormalCokernel.kills j hN
    rw [Category.assoc,hk,MonObj.comp_one]

def toKernel : H ⟶ GroupSchemeKernel.object π :=
  GroupSchemeKernel.lift π j (AffineNormalCokernel.kills j hN)
theorem toKernel_triangle : toKernel j hN ≫ GroupSchemeKernel.inclusion π = j :=
  GroupSchemeKernel.lift_inclusion _ _ _
theorem toKernel_group : IsMonHom (toKernel j hN) := GroupSchemeKernel.lift_isMonHom _ _ _

def fromKernel (hH : SchemeLinear.IsUnipotent H) : GroupSchemeKernel.object π ⟶ H :=
  Classical.choose (kernel_lifts j hN hH _ (GroupSchemeKernel.inclusion π)
    (GroupSchemeKernel.inclusion_identity π))
theorem fromKernel_triangle (hH : SchemeLinear.IsUnipotent H) :
    fromKernel j hN hH ≫ j = GroupSchemeKernel.inclusion π :=
  (Classical.choose_spec (kernel_lifts j hN hH _ _ (GroupSchemeKernel.inclusion_identity π))).1
theorem fromKernel_group (hH : SchemeLinear.IsUnipotent H) : IsMonHom (fromKernel j hN hH) :=
  GroupSchemeKernel.factor_isMonHom j (GroupSchemeKernel.inclusion π) _ (fromKernel_triangle j hN hH)

/-- The subgroup and entire kernel are actually group-isomorphic. -/
def kernelIso (hH : SchemeLinear.IsUnipotent H) : H ≅ GroupSchemeKernel.object π where
  hom := toKernel j hN
  inv := fromKernel j hN hH
  hom_inv_id := by
    apply (cancel_mono j).mp
    rw [Category.assoc,fromKernel_triangle,toKernel_triangle,Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (GroupSchemeKernel.inclusion π)).mp
    rw [Category.assoc,toKernel_triangle,fromKernel_triangle,Category.id_comp]

theorem kernelIso_group (hH : SchemeLinear.IsUnipotent H) :
    IsMonHom (kernelIso j hN hH).hom ∧ IsMonHom (kernelIso j hN hH).inv :=
  ⟨toKernel_group j hN,fromKernel_group j hN hH⟩

/-- The exact inclusion is the whole unit pullback. No reduced replacement. -/
theorem kernel_square (hH : SchemeLinear.IsUnipotent H) : IsPullback j (toUnit H) π η[Q] := by
  exact (IsPullback.of_hasPullback π η[Q]).of_iso
    (kernelIso j hN hH).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (fromKernel_triangle j hN hH).symm (by exact Subsingleton.elim _ _) (by simp) (by simp)

/-- Two same-image tests differ by a UNIQUE whole subgroup point. -/
theorem unique_difference (hH : SchemeLinear.IsUnipotent H)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ G)
    (hpq : p ≫ π = q ≫ π) : ∃! a : X ⟶ H, p * (a ≫ j) = q := by
  have hd : (p⁻¹*q) ≫ π = 1 := by
    rw [MonObj.mul_comp,GrpObj.inv_comp,hpq,inv_mul_cancel]
  obtain ⟨a,ha,hu⟩ := kernel_lifts j hN hH X (p⁻¹*q) hd
  refine ⟨a,?_,?_⟩
  · change p * (a ≫ j) = q
    rw [ha,mul_inv_cancel_left]
  · intro b hb
    apply hu b
    exact (eq_inv_mul_iff_mul_eq).mpr hb

/-- Whole kernel comparison and the flat cover give the regular quotient
property for every target Scheme. No arbitrary-test global lift is assumed. -/
theorem invariant_factor (hH : SchemeLinear.IsUnipotent H)
    (hflat : Flat (π).left) (hsurj : Surjective (π).left)
    (Z : Over (NaiveOrthogonal.Base (A := k))) (a : G ⟶ Z)
    (ha : RightInvariantAffine.action j ≫ a = fst G H ≫ a) :
    ∃! b : Q ⟶ Z, π ≫ b = a := by
  let := hflat
  let := hsurj
  apply AffineCoverMorphismDescent.exists_unique_factor π a
  intro X p q hpq
  obtain ⟨u,hu,_⟩ := unique_difference j hN hH X p q hpq
  have he := congrArg (fun z => lift p u ≫ z) ha
  have hh : (p * (u ≫ j)) ≫ a = p ≫ a := by
    change lift p u ≫ ((fst G H * (snd G H ≫ j)) ≫ a) = lift p u ≫ (fst G H ≫ a) at he
    rw [← Category.assoc,← Category.assoc,MonObj.comp_mul,lift_fst] at he
    rw [← Category.assoc (lift p u) (snd G H) j,lift_snd] at he
    exact he
  rw [hu] at hh
  exact hh.symm

/-- The canonical right action identifies the whole kernel pair. -/
def pairIso (hH : SchemeLinear.IsUnipotent H) : G ⊗ H ≅ pullback π π :=
  tensorIso (Iso.refl G) (kernelIso j hN hH) ≪≫ GroupKernelPair.iso π

theorem pairIso_fst (hH : SchemeLinear.IsUnipotent H) :
    (pairIso j hN hH).hom ≫ pullback.fst π π = fst G H := by
  change ((𝟙 G ⊗ₘ (kernelIso j hN hH).hom) ≫ GroupKernelPair.toPair π) ≫ pullback.fst π π = _
  rw [Category.assoc,GroupKernelPair.toPair_fst,tensorHom_fst,Category.comp_id]

theorem pairIso_snd (hH : SchemeLinear.IsUnipotent H) :
    (pairIso j hN hH).hom ≫ pullback.snd π π = RightInvariantAffine.action j := by
  change ((𝟙 G ⊗ₘ (kernelIso j hN hH).hom) ≫ GroupKernelPair.toPair π) ≫ pullback.snd π π = _
  rw [Category.assoc,GroupKernelPair.toPair_snd,MonObj.comp_mul,tensorHom_fst,Category.comp_id]
  change fst G H * ((𝟙 G ⊗ₘ (kernelIso j hN hH).hom) ≫
    (snd G (GroupSchemeKernel.object π) ≫ GroupSchemeKernel.inclusion π)) = _
  rw [← Category.assoc,tensorHom_snd,Category.assoc]
  change fst G H * (snd G H ≫ (toKernel j hN ≫ GroupSchemeKernel.inclusion π)) = _
  rw [toKernel_triangle]
  rfl

/-- Constructed whole quotient output, retaining the subgroup and action. -/
def Exact : Prop :=
  (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
    p ≫ π = 1 ↔ ∃! a : X ⟶ H, a ≫ j = p) ∧
  IsPullback j (toUnit H) π η[Q] ∧
  (∃ e : H ≅ GroupSchemeKernel.object π,
    IsMonHom e.hom ∧ IsMonHom e.inv ∧
    e.hom ≫ GroupSchemeKernel.inclusion π = j ∧ e.inv ≫ j = GroupSchemeKernel.inclusion π) ∧
  (∃ e : G ⊗ H ≅ pullback π π,
    e.hom ≫ pullback.fst π π = fst G H ∧
    e.hom ≫ pullback.snd π π = RightInvariantAffine.action j) ∧
  (∀ (Z : Over (NaiveOrthogonal.Base (A := k))) (a : G ⟶ Z),
    RightInvariantAffine.action j ≫ a = fst G H ≫ a → ∃! b : Q ⟶ Z, π ≫ b = a)

/-- Unipotence and a cover produce every whole quotient clause. -/
theorem exact (hH : SchemeLinear.IsUnipotent H)
    (hflat : Flat (π).left) (hsurj : Surjective (π).left) : Exact j hN :=
  ⟨kernel_iff j hN hH,kernel_square j hN hH,
    ⟨kernelIso j hN hH,(kernelIso_group j hN hH).1,(kernelIso_group j hN hH).2,
      toKernel_triangle j hN,fromKernel_triangle j hN hH⟩,
    ⟨pairIso j hN hH,pairIso_fst j hN hH,pairIso_snd j hN hH⟩,
    fun Z a ha => invariant_factor j hN hH hflat hsurj Z a ha⟩

end LocalDensityMass.UnipotentInvariantKernel

namespace LocalDensityMass.TriangularLeadingInvariantKernel
open TriangularKernelDepth
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]
local instance invariantKernelLeadingKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) := GroupSchemeKernel.groupObject (k := k) q
local instance invariantKernelLeadingKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) := GroupSchemeKernel.inclusion_isMonHom (k := k) q
variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
local instance invariantKernelLeadingUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N X (x≫f)).val =
      TriangularCharacters.arrays G b c ρ X (x≫GroupSchemeKernel.inclusion (k := k) q))
variable (d : ℕ)
local instance invariantKernelLeadingCoefficientGroup : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance invariantKernelLeadingCoefficientHom : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance invariantKernelLeadingCoefficientClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance invariantKernelLeadingCoefficientMono : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance invariantKernelLeadingStageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance invariantKernelLeadingStageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) := ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance invariantKernelLeadingScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local instance invariantKernelLeadingGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance invariantKernelLeadingGaAffine : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))


variable (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
local notation "J" => Unitriangular.Preimage.LeadingIntersection.stage f d cs
local instance invariantKernelIntersectionStageGroup : GrpObj (J).object := (J).group
local instance invariantKernelIntersectionStageHom : IsMonHom (J).inclusion := (J).isMonHom
local instance invariantKernelIntersectionStageClosed : IsClosedImmersion (J).inclusion.left := (J).closed
local instance invariantKernelIntersectionStageMono : Mono (J).inclusion := Over.mono_of_mono_left _


local notation "s" => TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs



local notation "jStage" => TriangularLeadingInvariantQuotient.inclusion q f d cs
local instance stageAmbientHom : IsMonHom jStage := CategoryTheory.instIsMonHomComp _ _
variable [IsAffine G.left] [LocallyOfFiniteType G.hom]
local instance stageKernelClosed : IsClosedImmersion (GroupSchemeKernel.inclusion (k := k) q).left :=
  GroupSchemeKernel.inclusion_closed q
local instance stagePreimageClosed : IsClosedImmersion (Unitriangular.Preimage.inclusion (k := k) f d).left :=
  ClosedGroupPreimage.fst_closed f (Unitriangular.Depth.inclusion k N d)
local instance stageAmbientClosed : IsClosedImmersion (jStage).left := by
  dsimp only [TriangularLeadingInvariantQuotient.inclusion,Over.comp_left]
  infer_instance
local instance stageAffine : IsAffine (J).object.left := isAffine_of_isAffineHom (jStage).left

/-- Whole exactness concerns the same invariant object and projection. -/
def Exact : Prop := UnipotentInvariantKernel.Exact jStage
  (TriangularLeadingInvariantQuotient.normal q b c ρ ht f hf d cs)

/-- The closed UT factor supplies whole unipotence internally. -/
theorem unipotent [IsClosedImmersion f.left] : SchemeLinear.IsUnipotent (J).object := by
  let z : (J).object ⟶ Unitriangular.object k N :=
    (J).inclusion ≫ (Unitriangular.Preimage.inclusion (k := k) f d ≫ f)
  let : IsMonHom z := CategoryTheory.instIsMonHomComp _ _
  let : IsClosedImmersion z.left := by
    dsimp only [z,Over.comp_left]
    infer_instance
  exact UnitriangularWeighted.unipotent_closed_factor N (J).object z

/-- Same stage supplies whole kernel, both group triangles, canonical
kernel pair and regular invariant-map quotient into every target Scheme. -/
theorem exact [IsAlgClosed k] [Smooth G.hom] [IsClosedImmersion f.left] :
    Exact q b c ρ ht f hf d cs := by
  obtain ⟨hflat,hsurj⟩ := ClosedFieldInvariantQuotient.flat_surjective jStage
    (TriangularLeadingInvariantQuotient.normal q b c ρ ht f hf d cs)
  exact UnipotentInvariantKernel.exact jStage
    (TriangularLeadingInvariantQuotient.normal q b c ρ ht f hf d cs)
    (unipotent q f d cs) hflat hsurj
end LocalDensityMass.TriangularLeadingInvariantKernel
