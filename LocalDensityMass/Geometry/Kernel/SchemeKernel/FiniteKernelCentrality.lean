import LocalDensityMass.Foundations.FiniteGroups.ConnectedFiniteTarget
import LocalDensityMass.Foundations.FiniteGroups.FiniteConnectedGroupUnit

/-! A finite whole kernel in a connected reduced affine group has central
closed-field points. Entire reduced subgroup conjugation follows by detection. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.FiniteKernelCentrality
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]

/-- The structural morphism to the receiving field's rational test. -/
def baseMap (X : Over (NaiveOrthogonal.Base (A := K))) :
    X ⟶ AffineEtaleReduction.affine (A := K) K :=
  Over.homMk X.hom (by change X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) = X.hom; simp)

omit [IsAlgClosed K] in
theorem baseMap_natural {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ Y) :
    f ≫ baseMap Y = baseMap X := by
  apply Over.OverMorphism.ext
  exact f.w

omit [IsAlgClosed K] in
theorem baseMap_self : baseMap (AffineEtaleReduction.affine (A := K) K) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _
  exact Spec.map_id _

variable {G H : Over (NaiveOrthogonal.Base (A := K))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [IsReduced G.left] [ConnectedSpace G.left]
  (q : G ⟶ H) [IsMonHom q] [IsFinite q.left]

/-- Universal conjugation of a rational kernel point is constant on
connected reduced G, through its whole finite kernel and a unit anchor. -/
theorem conjugation_constant
    (y : AffineEtaleReduction.affine (A := K) K ⟶ G) (hy : y ≫ q = 1) :
    (𝟙 G : G ⟶ G) * (baseMap G ≫ y) * (𝟙 G : G ⟶ G)⁻¹ = baseMap G ≫ y := by
  let b := baseMap G ≫ y
  let c := (𝟙 G : G ⟶ G) * b * (𝟙 G : G ⟶ G)⁻¹
  have hb : b ≫ q = 1 := by rw [Category.assoc,hy,MonObj.comp_one]
  have hc : c ≫ q = 1 := by
    dsimp only [c]
    rw [MonObj.mul_comp,MonObj.mul_comp,GrpObj.inv_comp,hb,mul_one,mul_inv_cancel]
  let a := GroupSchemeKernel.lift q c hc
  let d := GroupSchemeKernel.lift q b hb
  letI := GroupSchemeKernel.projection_finite q
  letI : IsAffine (GroupSchemeKernel.object q).left := ComponentAffine.finiteScheme_isAffine _
  letI : Mono (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_mono q
  have h : a = d := by
    apply ConnectedFiniteTarget.maps_eq _ _ (1 : AffineEtaleReduction.affine (A := K) K ⟶ G)
    apply (cancel_mono (GroupSchemeKernel.inclusion q)).mp
    rw [Category.assoc,Category.assoc,GroupSchemeKernel.lift_inclusion,GroupSchemeKernel.lift_inclusion]
    dsimp only [c]
    rw [MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv,Category.comp_id,one_mul,inv_one,mul_one]
  have he := congrArg (fun f => f ≫ GroupSchemeKernel.inclusion q) h
  simpa only [a,d,GroupSchemeKernel.lift_inclusion] using he

/-- Every closed-field kernel point commutes with every G(K) point.
No finite reduced-kernel or centrality certificate is assumed. -/
theorem points_commute
    (y g : AffineEtaleReduction.affine (A := K) K ⟶ G) (hy : y ≫ q = 1) :
    Commute g y := by
  have h := congrArg (fun f : G ⟶ G => g ≫ f) (conjugation_constant q y hy)
  rw [MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv,Category.comp_id,
    ← Category.assoc,baseMap_natural,baseMap_self,Category.id_comp] at h
  change g * y * g⁻¹ = y at h
  exact mul_inv_eq_iff_eq_mul.mp h

variable {E : Over (NaiveOrthogonal.Base (A := K))}
  [IsAffine E.left] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType E.hom]
  [IsReduced (G ⊗ E).left]

/-- Whole conjugation on any reduced product with a kernel-valued
family equals its second projection. This retains both projections. -/
theorem conjugation_eq_second (i : E ⟶ G) (hi : i ≫ q = 1) :
    fst G E * (snd G E ≫ i) * (fst G E)⁻¹ = snd G E ≫ i := by
  letI : IsAffine ((𝟭 Scheme).obj G.left) := inferInstanceAs (IsAffine G.left)
  letI : IsAffine ((𝟭 Scheme).obj E.left) := inferInstanceAs (IsAffine E.left)
  letI : IsAffine ((Functor.fromPUnit (NaiveOrthogonal.Base (A := K))).obj G.right) :=
    inferInstanceAs (IsAffine (NaiveOrthogonal.Base (A := K)))
  letI : IsAffineHom G.hom := isAffineHom_of_isAffine G.hom
  letI : IsAffine (G ⊗ E).left := by
    change IsAffine (pullback G.hom E.hom : Scheme)
    infer_instance
  letI : LocallyOfFiniteType (G ⊗ E).hom := by
    change LocallyOfFiniteType (pullback.fst G.hom E.hom ≫ G.hom)
    infer_instance
  apply AffineGeometricFinite.reduced_maps_ext_closed
  intro p
  rw [MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv]
  have hy : (p ≫ snd G E ≫ i) ≫ q = 1 := by
    rw [Category.assoc,Category.assoc,hi,MonObj.comp_one,MonObj.comp_one]
  exact (points_commute q (p ≫ snd G E ≫ i) (p ≫ fst G E) hy).mul_inv_cancel

/-- Every scheme test sees the whole reduced-kernel family in the centre;
the receiving test itself need not be affine, reduced or finite type. -/
theorem allScheme_commute (i : E ⟶ G) (hi : i ≫ q = 1)
    (X : Over (NaiveOrthogonal.Base (A := K))) (g : X ⟶ G) (y : X ⟶ E) :
    Commute g (y ≫ i) := by
  have h := congrArg (fun f => lift g y ≫ f) (conjugation_eq_second q i hi)
  rw [MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv,lift_fst,← Category.assoc,lift_snd] at h
  exact mul_inv_eq_iff_eq_mul.mp h
end LocalDensityMass.FiniteKernelCentrality
