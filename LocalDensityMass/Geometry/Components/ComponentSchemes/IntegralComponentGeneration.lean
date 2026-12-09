import LocalDensityMass.Geometry.WallForm.WallBinaryFamily
import LocalDensityMass.Foundations.AffineGeometry.Points.FixedIntegralPoints
import LocalDensityMass.Geometry.WallForm.WallFactorization

/-! Exact canonical reflection products for integral points.
This identifies their component image; coverage of all geometric
components through unramified base change is a separate obligation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance integralGenerationGeometricGroup (m : ℕ) : GrpObj (L.geometricModelGroup D m) :=
  L.geometricGroupObject D m
local instance integralGenerationComponentGroup (m : ℕ) : Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m

omit [IsAdicComplete (maximalIdeal A) A] in
/-- A unit normalized norm forces a supported residual index. -/
theorem unitNormalizedNorm_mem_residualIndices (i : ℕ) (v : L.normLattice D.uniformizer i)
    (hv : IsUnit (L.integralQValue D.uniformizer i v)) : i ∈ L.residualIndices D := by
  rw [L.mem_residualIndices]
  intro hs
  letI := hs
  have hq : (L.quadraticKernel D i).mkQ v=0 := Subsingleton.elim _ _
  have hk : v ∈ L.quadraticKernel D i := by
    rw [← Submodule.ker_mkQ (L.quadraticKernel D i)]
    exact hq
  have hz : D.reduction (L.integralQValue D.uniformizer i v)=0 := hk.1
  exact (hv.map D.reduction).ne_zero hz

/-- Integral isometries lift through the same point group law. -/
def integralIsometryPointHom (m : ℕ) :
    Point L.gram A →* (affine (A := A) A ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) := by
  letI : Smooth (affine (A := A) A).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI := NaiveOrthogonal.groupObject L.gram
  exact ((L.geometricDilatationSource_smoothPointsMulEquiv D m (affine (A := A) A)).trans
    (NaiveOrthogonal.affinePointsMulEquiv L.gram A)).symm.toMonoidHom

/-- All coordinates agree with the already retained eq2a lift. -/
theorem integralIsometryPointHom_coordinates (m : ℕ) (g : Point L.gram A) :
    L.integralIsometryPointHom D m g = affineMap (L.isometryAlgebraMap D m A g) := by
  apply (coordinatesEquiv (A := A) (L.geometricDilatationStage D m).carrier).injective
  change coordinates _ (L.integralIsometryPointHom D m g) =
    coordinates _ (affineMap (L.isometryAlgebraMap D m A g))
  rw [coordinates_affineMap]
  rfl

/-- Reduction retains the pullback group and both point projections. -/
def integralIsometryGeometricHom (m : ℕ) :
    letI := L.geometricGroupObject D m
    Point L.gram A →* ComponentPointGroup.Points (L.geometricModelGroup D m) := by
  letI := L.geometricGroupObject D m
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  let f : (affine (A := A) A ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) →*
      (Over.mk (geometricResidueMap (A := A) D) ⟶
        affine (A := A) (L.geometricDilatationStage D m).carrier) :=
    { toFun := fun p => affineMap (Algebra.ofId A (AlgebraicClosure κ)) ≫ p
      map_one' := MonObj.comp_one _
      map_mul' := fun p q => MonObj.comp_mul _ p q }
  exact ((ScalarFiber.pointsMulEquiv (geometricResidueMap (A := A) D)
    (affine (A := A) (L.geometricDilatationStage D m).carrier)).symm.toMonoidHom.comp f).comp
    (L.integralIsometryPointHom D m)

/-- The hom is the same old entire integral geometric point. -/
theorem integralIsometryGeometricHom_eq (m : ℕ) (g : Point L.gram A) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.integralIsometryGeometricHom D m g =
      L.integralGeometricGroupPoint D m (L.isometryAlgebraMap D m A g) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  apply (ScalarFiber.pointsMulEquiv (geometricResidueMap (A := A) D)
    (affine (A := A) (L.geometricDilatationStage D m).carrier)).injective
  change (ScalarFiber.pointsMulEquiv (geometricResidueMap (A := A) D)
    (affine (A := A) (L.geometricDilatationStage D m).carrier))
    ((ScalarFiber.pointsMulEquiv (geometricResidueMap (A := A) D)
      (affine (A := A) (L.geometricDilatationStage D m).carrier)).symm
      (affineMap (Algebra.ofId A (AlgebraicClosure κ)) ≫ L.integralIsometryPointHom D m g)) = _
  rw [MulEquiv.apply_symm_apply,integralIsometryPointHom_coordinates]
  refine (affineMap_comp (L.isometryAlgebraMap D m A g)
    (Algebra.ofId A (AlgebraicClosure κ))).symm.trans ?_
  apply Over.OverMorphism.ext
  exact (geometricAlgebraPoint_fst D _ A (Algebra.ofId A _)
    (L.isometryAlgebraMap D m A g)).symm

/-- The integral component homomorphism. -/
def integralIsometryComponentHom (m : ℕ) : Point L.gram A →* L.geometricComponentGroup D m := by
  letI := L.geometricGroupObject D m
  exact (L.componentProjection D m).comp (L.integralIsometryGeometricHom D m)

/-- A selected binary block maps to identity in the same component group. -/
theorem integralIsometryComponentHom_binary (m : ℕ) {g : Point L.gram A}
    (B : L.WallMinimumData D.uniformizer g) (hr : B.rank=2) :
    L.integralIsometryComponentHom D m (B.point L D.uniformizer D.uniformizer_irreducible.ne_zero)=1 := by
  letI := L.geometricGroupObject D m
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  rw [← (L.integralIsometryComponentHom D m).map_one]
  change L.componentProjection D m _=L.componentProjection D m _
  apply (L.componentProjection_eq_iff D m _ _).mpr
  rw [integralIsometryGeometricHom_eq,integralIsometryGeometricHom_eq]
  exact B.binary_identity_component L D hr m _

/-- Every unit-norm reflection maps to its supported canonical generator. -/
theorem integralIsometryComponentHom_reflection (m i : ℕ)
    (v : L.normLattice D.uniformizer i) (hv : IsUnit (L.integralQValue D.uniformizer i v)) :
    L.integralIsometryComponentHom D m
      (L.integralReflectionNaivePoint D.uniformizer i D.uniformizer_irreducible.ne_zero v hv) =
      L.reflectionComponentElement D m i (L.unitNormalizedNorm_mem_residualIndices D i v hv) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  change L.componentProjection D m _=_
  rw [integralIsometryGeometricHom_eq]
  have hp := L.integralReflectionNaivePoint_scalar D.uniformizer i
    D.uniformizer_irreducible.ne_zero v hv (T := A)
  have he : L.integralReflectionNaivePoint D.uniformizer i D.uniformizer_irreducible.ne_zero v hv =
      L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.tensorReflectionPointOfIntegral (T := A) D.uniformizer i D.uniformizer_irreducible.ne_zero v hv) := by
    apply Point.matrix_injective L.gram
    have hm := congrArg Point.matrix hp
    simpa only [Point.mapHom,Point.map,Algebra.ofId_self,AlgHom.coe_id,Matrix.map_id] using hm
  rw [he]
  exact L.reflectionComponentElement_value D m i _ A (Algebra.ofId A _) _

/-- Exact ordered canonical reflection product for every integral point.
Binary factors disappear without commuting any factors or changing fields. -/
theorem integralIsometryComponent_product (m : ℕ) (g : Point L.gram A) :
    ∃ indices : List {i : ℕ // i ∈ L.residualIndices D},
      (indices.map (fun i => L.reflectionComponentElement D m i.val i.property)).prod=
        L.integralIsometryComponentHom D m g := by
  obtain ⟨l,hl,hf,_⟩ := L.uniformizer_integralWallFactorization D g
  have main : ∀ l : List (Point L.gram A),
      (∀ u ∈ l, L.IsIntegralWallFactor D.uniformizer D.uniformizer_irreducible.ne_zero u) →
      ∃ indices : List {i : ℕ // i ∈ L.residualIndices D},
        (indices.map (fun i => L.reflectionComponentElement D m i.val i.property)).prod=
          (l.map (L.integralIsometryComponentHom D m)).prod := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[],rfl⟩
    | cons u l ih =>
      intro hf
      obtain ⟨indices,hi⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem u hx))
      rcases hf u (List.mem_cons_self) with ⟨i,v,hv,rfl⟩|⟨g,B,hr,rfl⟩
      · refine ⟨⟨i,L.unitNormalizedNorm_mem_residualIndices D i v hv⟩::indices,?_⟩
        simp only [List.map_cons,List.prod_cons,hi,integralIsometryComponentHom_reflection]
      · refine ⟨indices,?_⟩
        simp only [List.map_cons,List.prod_cons,integralIsometryComponentHom_binary L D m B hr,
          one_mul,hi]
  obtain ⟨indices,hi⟩ := main l hf
  refine ⟨indices,?_⟩
  rw [← MonoidHom.map_list_prod,hl] at hi
  exact hi

/-- The subgroup generated by the same supported reflection elements. -/
def reflectionGeneratedSubgroup (m : ℕ) : Subgroup (L.geometricComponentGroup D m) :=
  Subgroup.closure (Set.range (fun i : {i : ℕ // i ∈ L.residualIndices D} =>
    L.reflectionComponentElement D m i.val i.property))

/-- Every integral component belongs to that generated subgroup. -/
theorem integralIsometryComponent_mem_generated (m : ℕ) (g : Point L.gram A) :
    L.integralIsometryComponentHom D m g ∈ L.reflectionGeneratedSubgroup D m := by
  obtain ⟨indices,hi⟩ := L.integralIsometryComponent_product D m g
  rw [← hi]
  clear hi
  induction indices with
  | nil => exact Subgroup.one_mem _
  | cons i indices ih =>
    rw [List.map_cons,List.prod_cons]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i,rfl⟩) ih

/-- Every canonical generator has an integral reflection preimage. -/
theorem reflectionComponentElement_integral_preimage (m i : ℕ)
    (hi : i ∈ L.residualIndices D) :
    ∃ g : Point L.gram A, L.integralIsometryComponentHom D m g=
      L.reflectionComponentElement D m i hi := by
  obtain ⟨v,hv⟩ := L.exists_unitNormalizedNorm_of_mem_residualIndices D i hi
  exact ⟨L.integralReflectionNaivePoint D.uniformizer i D.uniformizer_irreducible.ne_zero v hv,
    L.integralIsometryComponentHom_reflection D m i v hv⟩

/-- Exact image theorem, without asserting that all geometric components have
A-valued representatives. -/
theorem integralIsometryComponent_range (m : ℕ) :
    (L.integralIsometryComponentHom D m).range=L.reflectionGeneratedSubgroup D m := by
  apply le_antisymm
  · rintro c ⟨g,rfl⟩
    exact L.integralIsometryComponent_mem_generated D m g
  · change Subgroup.closure _ ≤ _
    apply (Subgroup.closure_le _).mpr
    rintro c ⟨i,rfl⟩
    exact L.reflectionComponentElement_integral_preimage D m i.val i.property

end LocalDensityMass.BasedLattice
