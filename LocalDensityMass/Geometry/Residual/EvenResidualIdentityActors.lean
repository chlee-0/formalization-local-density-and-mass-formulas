import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticSymmetryFamily
import LocalDensityMass.Geometry.Residual.OddResidualIdentityProjection
import LocalDensityMass.Geometry.Residual.EvenResidualNormalUnipotence

/-! Connected quadratic symmetry families lift TWO-symmetry actors
into same H0, with both entire triangles. Normality is
transported only along constructed actors, never to the full even factor. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ConnectedClopenFamily
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {X T H G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] [GrpObj G]
  [ConnectedSpace X.left] (j : H ⟶ G) [IsMonHom j]
  [IsOpenImmersion j.left] [IsClosedImmersion j.left]
  (f : X ⟶ G) (p : T ⟶ X) (t : T.left) (hp : p ≫ f = 1)

include p t hp in
/-- An identity anchor puts an entire connected scheme family in the
clopen subgroup. The source need not be a group or of finite type. -/
theorem range_subset : Set.range f.left ⊆ Set.range j.left := by
  have hc : IsClopen (Set.range j.left) :=
    ⟨j.left.isClosedEmbedding.isClosed_range,j.left.isOpenEmbedding.isOpen_range⟩
  have hn : (f.left ⁻¹' Set.range j.left).Nonempty := by
    refine ⟨p.left t,(1 : T ⟶ H).left t,?_⟩
    exact congrArg (fun q : T ⟶ G => q.left t)
      ((MonObj.one_comp j).trans hp.symm)
  have hu := (hc.preimage f.left.continuous).eq_univ hn
  rintro y ⟨x,rfl⟩
  have hx : x ∈ f.left ⁻¹' Set.range j.left := by rw [hu]; trivial
  exact hx

/-- The base-scheme lift, derived from the true open immersion. -/
def factor : X ⟶ H :=
  Over.homMk (IsOpenImmersion.lift j.left f.left (range_subset j f p t hp)) (by
    have hj : j.left ≫ G.hom = H.hom := j.w
    rw [← hj,← Category.assoc,IsOpenImmersion.lift_fac]
    exact f.w)

theorem factor_triangle : factor j f p t hp ≫ j = f := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

end LocalDensityMass.ConnectedClopenFamily

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local instance evenActorFactorGroup (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) :=
  L.residualReducedQuadraticGroup D i
local instance evenActorProductGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance evenActorIdentityGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance evenActorInclusionHom : IsMonHom (L.residualIdentityInclusion D) :=
  L.residualIdentityInclusion_isMonHom D
local instance evenActorInclusionOpen : IsOpenImmersion (L.residualIdentityInclusion D).left :=
  L.residualIdentityInclusion_open D
local instance evenActorInclusionClosed : IsClosedImmersion (L.residualIdentityInclusion D).left :=
  L.residualIdentityInclusion_closed D

/-- Same reduced quadratic symmetry point, before any component claim. -/
def residualSymmetryPoint (i : ℕ) (K : Type u) [Field K] [Algebra κ K]
    (v : letI := L.residualModule D i; K ⊗[κ] L.Residual D i)
    (hv : letI := L.residualModule D i; ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) v ≠ 0) :
    AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  exact AffineEtaleReduction.affineMap (QuadraticOrthogonal.reducedSymmetryCoordinates
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) v hv)

/-- Its genuine scalar orthogonal comparison retains the literal whole symmetry. -/
theorem residualSymmetryPoint_orthogonal (i : ℕ) (K : Type u) [Field K] [Algebra κ K] :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ (v : K ⊗[κ] L.Residual D i)
      (hv : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) v ≠ 0),
      L.residualReducedOrthogonalMulEquiv D i K (L.residualSymmetryPoint D i K v hv) =
        Quadratic.quadraticSymmetry (ScalarExtension.quadratic (L.residualQuadratic D i)) v hv := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro v hv
  change QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) K (L.residualReducedFullPointHom D i
      (AffineEtaleReduction.affineMap (QuadraticOrthogonal.reducedSymmetryCoordinates
        (L.residualQuadraticBasis D i) (L.residualQuadratic D i) v hv))) = _
  rw [L.residualReducedFullPointHom_symmetry D i]
  exact (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) K).apply_symm_apply _

/-- TWO symmetries have an H0 lift over every receiving field.
The connected parameter scheme/domain/coordinates/scalar equations are all
constructed internally; both whole triangles are retained. -/
theorem exists_residualSymmetryPairIdentityLift (i : ℕ) (K : Type u) [Field K] [Algebra κ K] :
    letI := L.residualModule D i
    ∀ (v : K ⊗[κ] L.Residual D i)
      (hv : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) v ≠ 0)
      (w : K ⊗[κ] L.Residual D i)
      (hw : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) w ≠ 0),
      ∃ p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D,
        p ≫ L.residualIdentityInclusion D =
          (L.residualSymmetryPoint D i K v hv * (L.residualSymmetryPoint D i K w hw)⁻¹) ≫
            L.residualSupportedFactor D i ∧
        p ≫ L.residualOddIdentityProjection D i =
          L.residualSymmetryPoint D i K v hv * (L.residualSymmetryPoint D i K w hw)⁻¹ := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI := L.residualSupportedFactor_isMonHom D i
  intro v hv w hw
  obtain ⟨R,hR,hκR,hdom,s,a,d,scalar,ha,hd,hascalar,hdscalar⟩ :=
    QuadraticSymmetryFamily.exists_connected_coordinates
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i) v hv w hw
  letI := hR
  letI := hκR
  letI := hdom
  let X := AffineEtaleReduction.affine (A := κ) K
  let Y := AffineEtaleReduction.affine (A := κ) R
  letI : ConnectedSpace Y.left := inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of R)))
  let σ : Y ⟶ Over.mk (L.residualReducedQuadraticProjection D i) :=
    AffineEtaleReduction.affineMap s
  let pv := L.residualSymmetryPoint D i K v hv
  let pw := L.residualSymmetryPoint D i K w hw
  let c := AffineEtaleReduction.affineMap scalar ≫ pw
  have hav : AffineEtaleReduction.affineMap a ≫ σ = pv := by
    exact (AffineEtaleReduction.affineMap_comp s a).symm.trans
      (congrArg (fun θ => AffineEtaleReduction.affineMap θ) ha)
  have hdw : AffineEtaleReduction.affineMap d ≫ σ = pw := by
    exact (AffineEtaleReduction.affineMap_comp s d).symm.trans
      (congrArg (fun θ => AffineEtaleReduction.affineMap θ) hd)
  have hac : AffineEtaleReduction.affineMap a ≫ c = pw := by
    rw [← Category.assoc,← AffineEtaleReduction.affineMap_comp,hascalar]
    simp only [AffineRegularPoints.affineMap_id,Category.id_comp]
  have hdc : AffineEtaleReduction.affineMap d ≫ c = pw := by
    rw [← Category.assoc,← AffineEtaleReduction.affineMap_comp,hdscalar]
    simp only [AffineRegularPoints.affineMap_id,Category.id_comp]
  let f := (σ*c⁻¹) ≫ L.residualSupportedFactor D i
  have hanchor : AffineEtaleReduction.affineMap d ≫ f = 1 := by
    change AffineEtaleReduction.affineMap d ≫ ((σ*c⁻¹) ≫ L.residualSupportedFactor D i) = 1
    rw [← Category.assoc,MonObj.comp_mul,GrpObj.comp_inv,hdw,hdc,mul_inv_cancel,MonObj.one_comp]
  let q := ConnectedClopenFamily.factor (L.residualIdentityInclusion D) f
    (AffineEtaleReduction.affineMap d) (IsLocalRing.closedPoint K) hanchor
  have hq : q ≫ L.residualIdentityInclusion D = f :=
    ConnectedClopenFamily.factor_triangle _ _ _ _ _
  have ht : (AffineEtaleReduction.affineMap a ≫ q) ≫ L.residualIdentityInclusion D =
      (pv*pw⁻¹) ≫ L.residualSupportedFactor D i := by
    rw [Category.assoc,hq]
    change AffineEtaleReduction.affineMap a ≫ ((σ*c⁻¹) ≫ L.residualSupportedFactor D i) = _
    rw [← Category.assoc,MonObj.comp_mul,GrpObj.comp_inv,hav,hac]
  refine ⟨AffineEtaleReduction.affineMap a ≫ q,ht,?_⟩
  rw [residualOddIdentityProjection,← Category.assoc,ht,Category.assoc,
    L.residualSupportedFactor_projection D i i,L.residualSupportedFactorLeg_own D i,Category.comp_id]

end LocalDensityMass.BasedLattice
