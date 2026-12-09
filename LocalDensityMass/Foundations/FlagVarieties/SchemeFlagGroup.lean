import LocalDensityMass.Foundations.FlagVarieties.SchemeFlagStabilizer
import LocalDensityMass.Foundations.GroupSchemes.OrbitAtlasRelation
import LocalDensityMass.Foundations.Representations.RepresentationRestriction
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift

/-! Group structure on the entire existing flag coefficient scheme.
Affine tests retain both operators on whole scalar subspace images; unique
closed-subscheme lifts glue on every scheme. No complete-flag or smoothness premise. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
  MonoidalCategory CartesianMonoidalCategory Opposite
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)

/-- Both-direction preservation of every entire scalar subspace image. -/
def flagScalarSubgroup (s : List (Submodule k V))
    (T : Type u) [CommRing T] [Algebra k T] : Subgroup (affine (A := k) T ⟶ G) where
  carrier := {p | ∀ W ∈ s, ∀ (d : Bool) (z : T ⊗[k] V),
    z ∈ LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) →
    operators G b r T (directionPoint G p d) z ∈
      LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype)}
  one_mem' := by
    intro W hW d z hz
    simpa only [directionPoint,inv_one,ite_self,map_one,Module.End.one_apply] using hz
  mul_mem' := by
    intro p q hp hq W hW d z hz
    cases d
    · change operators G b r T (p*q) z ∈ _
      rw [map_mul,Module.End.mul_apply]
      exact hp W hW false _ (hq W hW false _ hz)
    · change operators G b r T ((p*q)⁻¹) z ∈ _
      rw [mul_inv_rev,map_mul,Module.End.mul_apply]
      exact hq W hW true _ (hp W hW true _ hz)
  inv_mem' := by
    intro p hp W hW d z hz
    cases d
    · exact hp W hW true z hz
    · change operators G b r T ((p⁻¹)⁻¹) z ∈ _
      rw [inv_inv]
      exact hp W hW false z hz

/-- The whole scalar stabilizer is represented by same old closed scheme. -/
theorem flagScalar_lift_iff (s : List (Submodule k V))
    (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ G) :
    (∃ q : affine (A := k) T ⟶ flagClosedObject G b r s,
      q ≫ flagClosedInclusion G b r s = p) ↔ p ∈ flagScalarSubgroup G b r s T := by
  change (∃ q : affine (A := k) T ⟶ flagClosedObject G b r s,
    q ≫ flagClosedInclusion G b r s = p) ↔
      ∀ W ∈ s, ∀ (d : Bool) (z : T ⊗[k] V),
        z ∈ LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) →
        operators G b r T (directionPoint G p d) z ∈
          LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype)
  rw [← flagIdeal_le_ker_iff_subspaces]
  let I := flagIdeal G b r s
  let R := coordinateRing G
  let f := coordinates R (p ≫ (ComponentAffine.globalIso G).hom)
  let π := Ideal.Quotient.mkₐ k I
  constructor
  · rintro ⟨q,hq⟩
    let ψ := coordinates (R ⧸ I) q
    have hc : f = ψ.comp π := by
      change coordinates R (p ≫ (ComponentAffine.globalIso G).hom) = _
      rw [← hq,flagClosedInclusion]
      simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
      rw [← affineMap_coordinates (R ⧸ I) q,← affineMap_comp,coordinates_affineMap]
    intro x hx
    change f x = 0
    rw [hc,AlgHom.comp_apply,show π x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  · intro hf
    let ψ := Ideal.Quotient.liftₐ I f (fun x hx => hf hx)
    have hc : ψ.comp π = f := by ext x; rfl
    refine ⟨affineMap ψ,?_⟩
    rw [flagClosedInclusion,← Category.assoc,← affineMap_comp,hc]
    exact point_universal G T p

/-- Closed inclusion gives whole cancellation on all tests. -/
theorem flagClosedInclusion_mono (s : List (Submodule k V)) :
    Mono (flagClosedInclusion G b r s) := by
  letI := flagClosedInclusion_closed G b r s
  exact Over.mono_of_mono_left _

/-- Every-scheme subgroup, tested on all affine probes with whole scalar images. -/
def flagPointSubgroup (s : List (Submodule k V))
    (X : Over (NaiveOrthogonal.Base (A := k))) : Subgroup (X ⟶ G) where
  carrier := {p | ∀ (T : Type u) [CommRing T] [Algebra k T]
    (a : affine (A := k) T ⟶ X), a ≫ p ∈ flagScalarSubgroup G b r s T}
  one_mem' := by
    intro T _ _ a
    rw [MonObj.comp_one]
    exact (flagScalarSubgroup G b r s T).one_mem
  mul_mem' := by
    intro p q hp hq T _ _ a
    rw [MonObj.comp_mul]
    exact (flagScalarSubgroup G b r s T).mul_mem (hp T a) (hq T a)
  inv_mem' := by
    intro p hp T _ _ a
    rw [GrpObj.comp_inv]
    exact (flagScalarSubgroup G b r s T).inv_mem (hp T a)

/-- Affine-probe preservation gives a UNIQUE whole regular closed-scheme lift. -/
theorem flagPoint_lift_iff (s : List (Submodule k V))
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    (∃! q : X ⟶ flagClosedObject G b r s, q ≫ flagClosedInclusion G b r s = p) ↔
      p ∈ flagPointSubgroup G b r s X := by
  letI := flagClosedInclusion_mono G b r s
  constructor
  · rintro ⟨q,rfl,_⟩ T _ _ a
    exact (flagScalar_lift_iff G b r s T _).mp ⟨a ≫ q,Category.assoc _ _ _⟩
  · intro hp
    apply OrbitAtlasRelation.factorOver_of_cover (flagClosedInclusion G b r s) p
      X.left.affineCover
    intro i
    let Y := OrbitAtlasRelation.coverObject X X.left.affineCover i
    let a := OrbitAtlasRelation.coverInclusion X X.left.affineCover i
    haveI : IsAffine Y.left := by dsimp [Y,OrbitAtlasRelation.coverObject]; infer_instance
    have h := hp (coordinateRing Y) (universalPoint Y ≫ a)
    obtain ⟨q,hq⟩ := (flagScalar_lift_iff G b r s (coordinateRing Y) _).mpr h
    refine ⟨(ComponentAffine.globalIso Y).hom ≫ q,?_⟩
    rw [Category.assoc,hq,← Category.assoc,universalPoint,Iso.hom_inv_id_assoc]

/-- Every whole closed-scheme point preserves the whole flag on probes. -/
theorem flagPoint_inclusion_mem (s : List (Submodule k V))
    (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ flagClosedObject G b r s) :
    q ≫ flagClosedInclusion G b r s ∈ flagPointSubgroup G b r s X := by
  apply (flagPoint_lift_iff G b r s X _).mp
  refine ⟨q,rfl,?_⟩
  intro q' hq'
  letI := flagClosedInclusion_mono G b r s
  exact (cancel_mono (flagClosedInclusion G b r s)).mp hq'

/-- Closed-scheme points are exactly the stabilizer subgroup. -/
def flagPointsEquiv (s : List (Submodule k V))
    (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ flagClosedObject G b r s) ≃ flagPointSubgroup G b r s X where
  toFun q := ⟨q ≫ flagClosedInclusion G b r s,flagPoint_inclusion_mem G b r s X q⟩
  invFun p := Classical.choose ((flagPoint_lift_iff G b r s X p.val).mpr p.property)
  left_inv q := by
    let h := Classical.choose_spec ((flagPoint_lift_iff G b r s X
      (q ≫ flagClosedInclusion G b r s)).mpr (flagPoint_inclusion_mem G b r s X q))
    letI := flagClosedInclusion_mono G b r s
    exact (cancel_mono (flagClosedInclusion G b r s)).mp h.1
  right_inv p := Subtype.ext
    (Classical.choose_spec ((flagPoint_lift_iff G b r s X p.val).mpr p.property)).1

/-- Represented stabilizer group presheaf on every Scheme. -/
def flagPointPresheaf (s : List (Submodule k V)) :
    (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (flagPointSubgroup G b r s X.unop)
  map h := GrpCat.ofHom {
    toFun p := ⟨h.unop ≫ p.val,by
      intro T _ _ a
      exact (Category.assoc a h.unop p.val) ▸ p.property T (a ≫ h.unop)⟩
    map_one' := Subtype.ext (MonObj.comp_one _)
    map_mul' p q := Subtype.ext (MonObj.comp_mul _ _ _) }
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    exact Subtype.ext (Category.id_comp _)
  map_comp h l := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    exact Subtype.ext (Category.assoc _ _ _)

def flagRepresented (s : List (Submodule k V)) :
    (flagPointPresheaf G b r s ⋙ forget GrpCat).RepresentableBy (flagClosedObject G b r s) where
  homEquiv {X} := flagPointsEquiv G b r s X
  homEquiv_comp _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Group structure on same entire closed coefficient scheme. -/
def flagGroupObject (s : List (Submodule k V)) : GrpObj (flagClosedObject G b r s) :=
  GrpObj.ofRepresentableBy _ (flagPointPresheaf G b r s) (flagRepresented G b r s)

/-- Both whole group operations agree with the stabilizer point law. -/
def flagPointsMulEquiv (s : List (Submodule k V))
    (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := flagGroupObject G b r s
    (X ⟶ flagClosedObject G b r s) ≃* flagPointSubgroup G b r s X := by
  letI := flagGroupObject G b r s
  exact { toEquiv := flagPointsEquiv G b r s X
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (flagPointPresheaf G b r s)
            (flagRepresented G b r s)).hom.app (op X)).hom.map_mul }

/-- The inclusion point hom is postcomposition. -/
def flagInclusionPointHom (s : List (Submodule k V))
    (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := flagGroupObject G b r s
    (X ⟶ flagClosedObject G b r s) →* (X ⟶ G) := by
  letI := flagGroupObject G b r s
  exact (flagPointSubgroup G b r s X).subtype.comp
    (flagPointsMulEquiv G b r s X).toMonoidHom

@[simp] theorem flagInclusionPointHom_apply (s : List (Submodule k V))
    (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ flagClosedObject G b r s) :
    flagInclusionPointHom G b r s X q = q ≫ flagClosedInclusion G b r s := rfl

/-- Both regular inclusion group diagrams, on the same closed scheme. -/
theorem flagClosedInclusion_isMonHom (s : List (Submodule k V)) :
    letI := flagGroupObject G b r s
    IsMonHom (flagClosedInclusion G b r s) := by
  letI := flagGroupObject G b r s
  constructor
  · rw [MonObj.one_eq_one,MonObj.one_eq_one]
    exact (flagInclusionPointHom G b r s (𝟙_ _)).map_one
  · rw [MonObj.mul_eq_mul]
    have h := (flagInclusionPointHom G b r s
      (flagClosedObject G b r s ⊗ flagClosedObject G b r s)).map_mul (fst _ _) (snd _ _)
    change (fst _ _ * snd _ _) ≫ flagClosedInclusion G b r s = _ at h
    change (fst _ _ * snd _ _) ≫ flagClosedInclusion G b r s =
      (flagClosedInclusion G b r s ⊗ₘ flagClosedInclusion G b r s) ≫ μ
    rw [h]
    change (fst _ _ ≫ flagClosedInclusion G b r s) *
      (snd _ _ ≫ flagClosedInclusion G b r s) = _
    rw [MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

/-- Regular factors of group maps inherit both group diagrams. -/
theorem flagFactor_isMonHom (s : List (Submodule k V))
    {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H]
    (p : H ⟶ G) [IsMonHom p] (q : H ⟶ flagClosedObject G b r s)
    (hq : q ≫ flagClosedInclusion G b r s = p) :
    letI := flagGroupObject G b r s
    IsMonHom q := by
  letI := flagGroupObject G b r s
  letI := flagClosedInclusion_isMonHom G b r s
  letI := flagClosedInclusion_mono G b r s
  exact GroupSchemeKernel.factor_isMonHom (flagClosedInclusion G b r s) p q hq

end LocalDensityMass.SchemeLinear

namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {n : ℕ} (b : Basis (Fin n) k V)

/-- Affine representation evaluation over Gamma(X) is exactly the
Scheme-point both arrays, with no Gamma(product) assertion. -/
theorem affine_matrixPoints_gamma {R : Type u} [CommRing R] [Algebra k R]
    [GrpObj (affine (A := k) R)] (r : Representation (affine (A := k) R) b)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) R) :
    matrixPoints _ b r (NaiveOrthogonal.globalRing X)
      (affineMap (NaiveOrthogonal.affineOverHomEquiv R X p)) =
      RepresentationOrbit.arrays _ b r X p := by
  let φ := coordinates (NaiveOrthogonal.Ring (0 : Matrix (Fin n) (Fin n) k)) r.morphism
  let ψ := NaiveOrthogonal.affineOverHomEquiv R X p
  have hr : r.morphism = affineMap φ := (affineMap_coordinates _ _).symm
  have hc : affineMap ψ ≫ r.morphism = NaiveOrthogonal.affinePoint 0 (ψ.comp φ) := by
    change affineMap ψ ≫ r.morphism = affineMap (ψ.comp φ)
    rw [hr]
    exact (affineMap_comp φ ψ).symm
  have he : NaiveOrthogonal.overHomEquiv 0 X (p ≫ r.morphism) = ψ.comp φ := by
    change NaiveOrthogonal.affineOverHomEquiv _ X (p ≫ r.morphism) = ψ.comp φ
    rw [hr]
    exact ComponentAffine.coordinates_spec_comp _ _ X p φ
  calc
    matrixPoints _ b r (NaiveOrthogonal.globalRing X) (affineMap ψ) =
        NaiveOrthogonal.affinePointsMulEquiv 0 _ (NaiveOrthogonal.affinePoint 0 (ψ.comp φ)) :=
      congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 _) hc
    _ = NaiveOrthogonal.represented 0 (ψ.comp φ) :=
      NaiveOrthogonal.affinePointsMulEquiv_affinePoint 0 _
    _ = RepresentationOrbit.arrays _ b r X p := congrArg (NaiveOrthogonal.represented 0) he.symm

variable (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  (r : Representation G b)

/-- Every whole closed-stabilizer point preserves the entire Gamma(X)-scalar
flag in both arrays, including arbitrary nonaffine/nonreduced X. -/
theorem flagClosed_point_preserves (s : List (Submodule k V))
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ flagClosedObject G b r s)
    (W : Submodule k V) (hW : W ∈ s) (d : Bool)
    (z : NaiveOrthogonal.globalRing X ⊗[k] V)
    (hz : z ∈ LinearMap.range (AlgebraTensorModule.lTensor
      (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype)) :
    Matrix.toLin (b.baseChange (NaiveOrthogonal.globalRing X))
      (b.baseChange (NaiveOrthogonal.globalRing X))
      (if d then (RepresentationOrbit.arrays G b r X
        (p ≫ flagClosedInclusion G b r s)).inverse
      else (RepresentationOrbit.arrays G b r X
        (p ≫ flagClosedInclusion G b r s)).matrix) z ∈
      LinearMap.range (AlgebraTensorModule.lTensor
        (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype) := by
  letI := flagGroupObject G b r s
  letI := flagClosedInclusion_isMonHom G b r s
  let ψ := NaiveOrthogonal.affineOverHomEquiv (coordinateRing G ⧸ flagIdeal G b r s) X p
  let q := affineMap ψ
  have hm := affine_matrixPoints_gamma b
    (restrictRepresentation b r (flagClosedInclusion G b r s)) X p
  have hmat : matrixPoints G b r (NaiveOrthogonal.globalRing X)
      (q ≫ flagClosedInclusion G b r s) =
      RepresentationOrbit.arrays G b r X (p ≫ flagClosedInclusion G b r s) := by
    change NaiveOrthogonal.affinePointsMulEquiv 0 _
      ((q ≫ flagClosedInclusion G b r s) ≫ r.morphism) =
        NaiveOrthogonal.schemePointsMulEquiv 0 X
          ((p ≫ flagClosedInclusion G b r s) ≫ r.morphism)
    change NaiveOrthogonal.affinePointsMulEquiv 0 _
      (q ≫ (flagClosedInclusion G b r s ≫ r.morphism)) =
        NaiveOrthogonal.schemePointsMulEquiv 0 X
          (p ≫ (flagClosedInclusion G b r s ≫ r.morphism)) at hm
    exact (congrArg (fun t : affine (A := k) (NaiveOrthogonal.globalRing X) ⟶
        Unitriangular.glObject k n => NaiveOrthogonal.affinePointsMulEquiv 0 _ t)
        (Category.assoc q (flagClosedInclusion G b r s) r.morphism)).trans
      (hm.trans (congrArg (fun t : X ⟶ Unitriangular.glObject k n =>
        NaiveOrthogonal.schemePointsMulEquiv 0 X t)
        (Category.assoc p (flagClosedInclusion G b r s) r.morphism).symm))
  have hp := (flagScalar_lift_iff G b r s (NaiveOrthogonal.globalRing X)
    (q ≫ flagClosedInclusion G b r s)).mp ⟨q,rfl⟩
  have h := hp W hW d z hz
  cases d
  · change operators G b r _ (q ≫ flagClosedInclusion G b r s) z ∈ _ at h
    rw [operators_toLin,hmat] at h
    exact h
  · change operators G b r _ ((q ≫ flagClosedInclusion G b r s)⁻¹) z ∈ _ at h
    rw [operators_toLin,map_inv] at h
    change Matrix.toLin _ _ (matrixPoints G b r _ _).inverse z ∈ _ at h
    rw [hmat] at h
    exact h

end LocalDensityMass.SchemeLinear
