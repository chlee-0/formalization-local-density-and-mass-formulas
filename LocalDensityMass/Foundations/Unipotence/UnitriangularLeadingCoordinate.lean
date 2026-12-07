import LocalDensityMass.Geometry.Kernel.Unipotence.TriangularKernelDepth
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap

/-! Leading coordinates of the existing whole depth stages give regular
additive maps. Their kernels keep the full scheme structure. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.Unitriangular
variable {A T : Type u} [CommRing A] [CommRing T] [Algebra A T] {n : ℕ}

/-- A positive leading height is additive over every commutative receiving ring. -/
theorem leading_mul {r : ℕ} (hr : 0 < r) (x y : Point A n T)
    (hx : Shift r (x.val.matrix-1)) (hy : Shift r (y.val.matrix-1))
    (i j : Fin n) (hij : j.val = i.val+r) :
    (x*y).val.matrix i j = x.val.matrix i j + y.val.matrix i j := by
  have hzero := shift_mul hx hy i j (by omega)
  have he : x.val.matrix*y.val.matrix =
      (x.val.matrix-1)*(y.val.matrix-1)+x.val.matrix+y.val.matrix-1 := by noncomm_ring
  have hne : i ≠ j := by intro h; subst j; omega
  change (x.val.matrix*y.val.matrix) i j = _
  rw [he]
  simp only [Matrix.sub_apply,Matrix.add_apply,hzero,Matrix.one_apply,ite_eq_right hne,zero_add,sub_zero]

end LocalDensityMass.Unitriangular
namespace LocalDensityMass.Unitriangular.Leading
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] (n d : ℕ)
local instance leadingCoordinateRing : CommRing (Unitriangular.Ring k n) := Ideal.Quotient.commRing _
local instance leadingDepthGroup : GrpObj (Depth.object k n d) := Depth.groupObject k n d
local instance leadingGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

/-- The forward coefficient in the TWO quotient rings. -/
def coordinate (i j : Fin n) : Depth.Ring k n d :=
  Depth.quotient k n d (Unitriangular.quotient k n (Unitriangular.coefficient k n (false,i,j)))

def map (i j : Fin n) : Depth.object k n d ⟶ AdditiveGroupScheme.object k :=
  AffinePrimitiveAdditiveMap.map (Depth.Ring k n d) (coordinate k n d i j)

/-- Every Scheme test evaluates the matrix coefficient. -/
theorem point_value (i j : Fin n) (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ Depth.object k n d) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ map k n d i j)).toAdd =
      (Depth.pointsMulEquiv k n d X p).val.val.matrix i j := by
  rw [map,AffinePrimitiveAdditiveMap.point_value]
  rfl

/-- The regular coordinate map adds on the whole depth stage. -/
theorem point_mul (i j : Fin n) (hij : j.val = i.val+(d+1))
    (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ Depth.object k n d) :
    (p*q) ≫ map k n d i j = (p ≫ map k n d i j)*(q ≫ map k n d i j) := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  change (AdditiveGroupScheme.schemePointsMulEquiv k X ((p*q)≫map k n d i j)).toAdd =
    (AdditiveGroupScheme.schemePointsMulEquiv k X ((p≫map k n d i j)*(q≫map k n d i j))).toAdd
  rw [AdditiveGroupScheme.schemePoints_mul,point_value,point_value,point_value,map_mul]
  exact leading_mul (by omega) _ _ (Depth.pointsMulEquiv k n d X p).property
    (Depth.pointsMulEquiv k n d X q).property i j hij

/-- Both group-map diagrams follow from whole multiplication. -/
theorem isMonHom (i j : Fin n) (hij : j.val = i.val+(d+1)) : IsMonHom (map k n d i j) := by
  apply IntegralCyclicScheme.isMonHom_of_multiplication
  have he := point_mul k n d i j hij (Depth.object k n d ⊗ Depth.object k n d) (fst _ _) (snd _ _)
  simp only [Hom.mul_def,lift_fst_snd,Category.id_comp] at he
  rw [he]
  congr 1

end LocalDensityMass.Unitriangular.Leading

namespace LocalDensityMass.Unitriangular.Preimage.Leading
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
local instance leadingUTGroup : GrpObj (Unitriangular.object k n) := Unitriangular.groupObject k n
variable (f : G ⟶ Unitriangular.object k n) [IsMonHom f] (d : ℕ)
local instance leadingDepthGroup : GrpObj (Depth.object k n d) := Depth.groupObject k n d
local instance leadingDepthHom : IsMonHom (Depth.inclusion k n d) := Depth.inclusion_isMonHom k n d
local instance leadingDepthClosed : IsClosedImmersion (Depth.inclusion k n d).left := Depth.inclusion_closed k n d
local instance leadingDepthMono : Mono (Depth.inclusion k n d) := Over.mono_of_mono_left _
local instance leadingPullbackGroup : GrpObj (Preimage.object (k := k) f d) :=
  ClosedGroupPreimage.groupObject f (Depth.inclusion k n d)
local instance leadingPullbackHom : IsMonHom (Preimage.inclusion (k := k) f d) :=
  ClosedGroupPreimage.fst_isMonHom f (Depth.inclusion k n d)
local instance leadingGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

/-- The pullback stage has its leading-coordinate Ga map. -/
def map (i j : Fin n) : Preimage.object (k := k) f d ⟶ AdditiveGroupScheme.object k :=
  pullback.snd f (Depth.inclusion k n d) ≫ Unitriangular.Leading.map k n d i j

/-- The whole map evaluates the same UT forward array. -/
theorem point_value (i j : Fin n) (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ Preimage.object (k := k) f d) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X (x ≫ map f d i j)).toAdd =
      (Preimage.arrays f X (x ≫ Preimage.inclusion (k := k) f d)).val.matrix i j := by
  rw [map,← Category.assoc,Unitriangular.Leading.point_value]
  have he : (x ≫ Preimage.inclusion (k := k) f d) ≫ f =
      (x ≫ pullback.snd f (Depth.inclusion k n d)) ≫ Depth.inclusion k n d := by
    simp only [Preimage.inclusion,Category.assoc,pullback.condition]
  change _ = (Unitriangular.schemePointsMulEquiv k n X ((x ≫ Preimage.inclusion (k := k) f d) ≫ f)).val.matrix i j
  rw [he,Depth.inclusion_points]

theorem isMonHom (i j : Fin n) (hij : j.val = i.val+(d+1)) : IsMonHom (map f d i j) := by
  let : IsMonHom (Unitriangular.Leading.map k n d i j) := Unitriangular.Leading.isMonHom k n d i j hij
  let : IsMonHom (pullback.snd f (Depth.inclusion k n d)) :=
    ClosedGroupPreimage.snd_isMonHom f (Depth.inclusion k n d)
  dsimp only [map]
  infer_instance

/-- Zero of the coefficient is exactly the whole regular unit fibre. -/
theorem zero_iff (i j : Fin n) (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ Preimage.object (k := k) f d) :
    x ≫ map f d i j = 1 ↔
      (Preimage.arrays f X (x ≫ Preimage.inclusion (k := k) f d)).val.matrix i j = 0 := by
  constructor
  · intro h
    have he := congrArg (fun z => (AdditiveGroupScheme.schemePointsMulEquiv k X z).toAdd) h
    simpa only [point_value,AdditiveGroupScheme.schemePoints_one] using he
  · intro h
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    change (AdditiveGroupScheme.schemePointsMulEquiv k X (x≫map f d i j)).toAdd =
      (AdditiveGroupScheme.schemePointsMulEquiv k X 1).toAdd
    rw [point_value,AdditiveGroupScheme.schemePoints_one,h]

/-- The whole kernel supplies unique regular lifts, with no test restriction. -/
theorem kernel_lifts (i j : Fin n) (hij : j.val = i.val+(d+1))
    (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ Preimage.object (k := k) f d)
    (hx : (Preimage.arrays f X (x ≫ Preimage.inclusion (k := k) f d)).val.matrix i j = 0) :
    ∃! y : X ⟶ GroupSchemeKernel.object (k := k) (map f d i j),
      y ≫ GroupSchemeKernel.inclusion (k := k) (map f d i j) = x := by
  let : IsMonHom (map f d i j) := isMonHom f d i j hij
  have hz := (zero_iff f d i j X x).mpr hx
  refine ⟨GroupSchemeKernel.lift (map f d i j) x hz,GroupSchemeKernel.lift_inclusion _ _ _,?_⟩
  intro y hy
  exact GroupSchemeKernel.lift_unique _ _ _ y hy

/-- This single-coordinate refinement is actually closed in the source. -/
theorem kernel_closed (i j : Fin n) : IsClosedImmersion
    (GroupSchemeKernel.inclusion (k := k) (map f d i j) ≫ Preimage.inclusion (k := k) f d).left := by
  let : IsClosedImmersion (GroupSchemeKernel.inclusion (k := k) (map f d i j)).left :=
    GroupSchemeKernel.inclusion_closed (map f d i j)
  let : IsClosedImmersion (Preimage.inclusion (k := k) f d).left :=
    ClosedGroupPreimage.fst_closed f (Depth.inclusion k n d)
  change IsClosedImmersion ((GroupSchemeKernel.inclusion (k := k) (map f d i j)).left ≫
    (Preimage.inclusion (k := k) f d).left)
  infer_instance

end LocalDensityMass.Unitriangular.Preimage.Leading

namespace LocalDensityMass.TriangularKernelDepth
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  (q : G ⟶ D) [IsMonHom q]
local instance leadingKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) := GroupSchemeKernel.groupObject (k := k) q
local instance leadingKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) := GroupSchemeKernel.inclusion_isMonHom (k := k) q
variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
local instance leadingUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N X (x≫f)).val =
      TriangularCharacters.arrays G b c ρ X (x≫GroupSchemeKernel.inclusion (k := k) q))
variable (d : ℕ)
local instance leadingCoefficientGroup : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance leadingCoefficientHom : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance leadingCoefficientClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance leadingCoefficientMono : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance leadingStageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance leadingStageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) := ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance leadingGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

include hf in
/-- The Ga map retains the representation coefficient. -/
theorem leading_value (i j : Fin N) (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ Unitriangular.Preimage.object (k := k) f d) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X
      (x ≫ Unitriangular.Preimage.Leading.map f d i j)).toAdd =
    (TriangularCharacters.arrays G b c ρ X
      (x ≫ (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q))).matrix i j := by
  rw [Unitriangular.Preimage.Leading.point_value]
  change (Unitriangular.schemePointsMulEquiv k N X ((x≫Unitriangular.Preimage.inclusion (k := k) f d)≫f)).val.matrix i j = _
  rw [hf,Category.assoc]

/-- The regular additive map obeys the diagonal-ratio law on every Scheme. -/
theorem leading_conjugation (i j : Fin N) (hij : j.val=i.val+(d+1))
    (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G)
    (x : X ⟶ Unitriangular.Preimage.object (k := k) f d) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X
      ((lift g x ≫ conjugation q b c ρ ht f hf d) ≫ Unitriangular.Preimage.Leading.map f d i j)).toAdd =
      (TriangularCharacters.arrays G b c ρ X g).matrix i i *
      (AdditiveGroupScheme.schemePointsMulEquiv k X (x ≫ Unitriangular.Preimage.Leading.map f d i j)).toAdd *
      (TriangularCharacters.arrays G b c ρ X g).inverse j j := by
  rw [leading_value q b c ρ f hf,leading_value q b c ρ f hf]
  exact conjugation_leading q b c ρ ht f hf d g x i j hij

/-- The zero-coordinate refinement has unique whole regular conjugate lifts. -/
theorem leading_refinement_lifts (i j : Fin N) (hij : j.val=i.val+(d+1))
    (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G)
    (z : X ⟶ GroupSchemeKernel.object (k := k) (Unitriangular.Preimage.Leading.map f d i j)) :
    ∃! w : X ⟶ GroupSchemeKernel.object (k := k) (Unitriangular.Preimage.Leading.map f d i j),
      w ≫ GroupSchemeKernel.inclusion (k := k) (Unitriangular.Preimage.Leading.map f d i j) =
        lift g (z ≫ GroupSchemeKernel.inclusion (k := k) (Unitriangular.Preimage.Leading.map f d i j)) ≫
          conjugation q b c ρ ht f hf d := by
  let : IsMonHom (Unitriangular.Preimage.Leading.map f d i j) := Unitriangular.Preimage.Leading.isMonHom f d i j hij
  let x := z ≫ GroupSchemeKernel.inclusion (k := k) (Unitriangular.Preimage.Leading.map f d i j)
  have hx : (AdditiveGroupScheme.schemePointsMulEquiv k X (x ≫ Unitriangular.Preimage.Leading.map f d i j)).toAdd = 0 := by
    rw [show x ≫ Unitriangular.Preimage.Leading.map f d i j = 1 by
      dsimp only [x]; rw [Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one]]
    exact AdditiveGroupScheme.schemePoints_one k X
  have h := leading_conjugation q b c ρ ht f hf d i j hij X g x
  rw [hx,mul_zero,zero_mul] at h
  apply Unitriangular.Preimage.Leading.kernel_lifts f d i j hij
  rw [← Unitriangular.Preimage.Leading.point_value]
  exact h

/-- The coordinate kernel carries a regular ambient conjugation. -/
def leadingRefinementConjugation (i j : Fin N) (hij : j.val=i.val+(d+1)) :
    G ⊗ GroupSchemeKernel.object (k := k) (Unitriangular.Preimage.Leading.map f d i j) ⟶
      GroupSchemeKernel.object (k := k) (Unitriangular.Preimage.Leading.map f d i j) :=
  Classical.choose (leading_refinement_lifts q b c ρ ht f hf d i j hij _ (fst _ _) (snd _ _))

theorem leadingRefinementConjugation_triangle (i j : Fin N) (hij : j.val=i.val+(d+1)) :
    leadingRefinementConjugation q b c ρ ht f hf d i j hij ≫
      GroupSchemeKernel.inclusion (k := k) (Unitriangular.Preimage.Leading.map f d i j) =
    lift (fst _ _) (snd _ _ ≫ GroupSchemeKernel.inclusion (k := k) (Unitriangular.Preimage.Leading.map f d i j)) ≫
      conjugation q b c ρ ht f hf d :=
  (Classical.choose_spec (leading_refinement_lifts q b c ρ ht f hf d i j hij _ (fst _ _) (snd _ _))).1

include ht hf in
/-- A single whole leading-coordinate cut is normal in the entire ambient group. -/
theorem leading_refinement_normal (i j : Fin N) (hij : j.val=i.val+(d+1))
    (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI : IsMonHom (Unitriangular.Preimage.Leading.map f d i j) := Unitriangular.Preimage.Leading.isMonHom f d i j hij
    letI : GrpObj (GroupSchemeKernel.object (k := k) (Unitriangular.Preimage.Leading.map f d i j)) := GroupSchemeKernel.groupObject _
    letI : IsMonHom (GroupSchemeKernel.inclusion (k := k) (Unitriangular.Preimage.Leading.map f d i j)) := GroupSchemeKernel.inclusion_isMonHom _
    (GroupSchemeKernel.pointHom
      (GroupSchemeKernel.inclusion (k := k) (Unitriangular.Preimage.Leading.map f d i j) ≫
        (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q)) X).range.Normal := by
  let : IsMonHom (Unitriangular.Preimage.Leading.map f d i j) := Unitriangular.Preimage.Leading.isMonHom f d i j hij
  let : GrpObj (GroupSchemeKernel.object (k := k) (Unitriangular.Preimage.Leading.map f d i j)) := GroupSchemeKernel.groupObject _
  let : IsMonHom (GroupSchemeKernel.inclusion (k := k) (Unitriangular.Preimage.Leading.map f d i j)) := GroupSchemeKernel.inclusion_isMonHom _
  constructor
  intro x hx g
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨w,hw,_⟩ := leading_refinement_lifts q b c ρ ht f hf d i j hij X g z
  refine ⟨w,?_⟩
  change w ≫ (GroupSchemeKernel.inclusion (k := k) (Unitriangular.Preimage.Leading.map f d i j) ≫
      (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q)) = _
  rw [← Category.assoc,hw,conjugation_tests,conjugateLift_triangle,Category.assoc]
  rfl

end LocalDensityMass.TriangularKernelDepth
