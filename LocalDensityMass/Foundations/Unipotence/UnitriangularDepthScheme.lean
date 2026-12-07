import LocalDensityMass.Foundations.Unipotence.UnitriangularSchemeNilpotence
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift

/-! Whole closed coefficient-depth subschemes of EXISTING UT.
The quotient represents the depth subgroup over every algebra;
its group and whole lift criterion retain all infinitesimals. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj commutatorElement
universe u
namespace LocalDensityMass.Unitriangular.Depth
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] (n r : ℕ)
abbrev Index := {ij : Fin n × Fin n // ij.2.val < ij.1.val+(r+1)}
def equation (e : Index n r) : Unitriangular.Ring k n :=
  Unitriangular.quotient k n (Unitriangular.coefficient k n (false,e.val.1,e.val.2)) -
    (if e.val.1 = e.val.2 then 1 else 0)
def ideal : Ideal (Unitriangular.Ring k n) := Ideal.span (Set.range (equation k n r))
local instance coordinateCommRing : CommRing (Unitriangular.Ring k n) := Ideal.Quotient.commRing _
local instance depthTwoSided : (ideal k n r).IsTwoSided := Ideal.instIsTwoSided _
abbrev Ring := Unitriangular.Ring k n ⧸ ideal k n r
def quotient : Unitriangular.Ring k n →ₐ[k] Ring k n r := Ideal.Quotient.mkₐ k _
theorem equation_zero (e : Index n r) : quotient k n r (equation k n r e) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨e,rfl⟩)

variable {k n r} {T S : Type u} [CommRing T] [Algebra k T] [CommRing S] [Algebra k S]
/-- Whole coefficients give the old depth subgroup, not a new model. -/
def ofHom (f : Ring k n r →ₐ[k] T) : Unitriangular.depthSubgroup (A := k) (n := n) (T := T) r := by
  refine ⟨Unitriangular.represented (f.comp (quotient k n r)),?_⟩
  intro i j hji
  have h := congrArg f (equation_zero k n r ⟨(i,j),hji⟩)
  change f (quotient k n r (Unitriangular.quotient k n (Unitriangular.coefficient k n (false,i,j)))) -
    (1 : Matrix (Fin n) (Fin n) T) i j = 0
  simpa [equation,Matrix.one_apply] using h

/-- The full defining ideal vanishes on every depth point. -/
def coordinateLift (x : Unitriangular.depthSubgroup (A := k) (n := n) (T := T) r) :
    Ring k n r →ₐ[k] T :=
  Ideal.Quotient.liftₐ _ (Unitriangular.lift x.val) (by
    have h : ideal k n r ≤ RingHom.ker (Unitriangular.lift x.val) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨e,rfl⟩
      change Unitriangular.lift x.val (equation k n r e) = 0
      simp only [equation,map_sub]
      change NaiveOrthogonal.lift 0 x.val.val (Unitriangular.coefficient k n (false,e.val.1,e.val.2)) - _ = 0
      rw [Unitriangular.coefficient,NaiveOrthogonal.lift_forward]
      have he := x.property e.val.1 e.val.2 e.property
      simpa [Matrix.sub_apply,Matrix.one_apply] using he
    exact fun a ha => h ha)

/-- Exact representation over ALL commutative algebras, including zero. -/
def represented : (Ring k n r →ₐ[k] T) ≃ Unitriangular.depthSubgroup (A := k) (n := n) (T := T) r where
  toFun := ofHom
  invFun := coordinateLift
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    change Unitriangular.lift (Unitriangular.represented (f.comp (quotient k n r))) = _
    exact Unitriangular.represented.symm_apply_apply _
  right_inv x := Subtype.ext (Unitriangular.represented.apply_symm_apply x.val)

/-- Scalar pullback preserves whole depth equations. -/
def pointMap (f : T →ₐ[k] S) :
    Unitriangular.depthSubgroup (A := k) (n := n) (T := T) r →*
      Unitriangular.depthSubgroup (A := k) (n := n) (T := S) r where
  toFun x := ⟨Unitriangular.pointMap f x.val,by
    intro i j hji
    have h := congrArg f (x.property i j hji)
    simpa [Matrix.sub_apply,Matrix.one_apply,Unitriangular.pointMap,NaiveOrthogonal.Point.map] using h⟩
  map_one' := Subtype.ext (map_one (Unitriangular.pointMap f))
  map_mul' x y := Subtype.ext (map_mul (Unitriangular.pointMap f) x.val y.val)

theorem represented_natural (f : T →ₐ[k] S) (g : Ring k n r →ₐ[k] T) :
    represented (f.comp g) = pointMap f (represented g) := by
  apply Subtype.ext
  exact Unitriangular.represented_natural f (g.comp (quotient k n r))

variable (k n r)
abbrev object := AffineEtaleReduction.affine (A := k) (Ring k n r)
def inclusion : object k n r ⟶ Unitriangular.object k n := AffineEtaleReduction.affineMap (quotient k n r)
theorem inclusion_closed : IsClosedImmersion (inclusion k n r).left :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (Unitriangular.depthSubgroup (A := k) (n := n) (T := NaiveOrthogonal.globalRing X.unop) r)
  map f := GrpCat.ofHom (pointMap (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext <;> ext i j <;>
      simp [pointMap,Unitriangular.pointMap,NaiveOrthogonal.Point.map,NaiveOrthogonal.globalPullback] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext <;> ext i j <;>
      simp [pointMap,Unitriangular.pointMap,NaiveOrthogonal.Point.map,NaiveOrthogonal.globalPullback] <;> rfl

def schemeRepresented : (pointPresheaf k n r ⋙ forget GrpCat).RepresentableBy (object k n r) where
  homEquiv {X} := (NaiveOrthogonal.affineOverHomEquiv (Ring k n r) X).trans represented
  homEquiv_comp f g := by
    change represented (NaiveOrthogonal.affineOverHomEquiv _ _ (f ≫ g)) = _
    rw [NaiveOrthogonal.affineOverHomEquiv_comp,represented_natural]
    rfl

def groupObject : GrpObj (object k n r) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf k n r) (schemeRepresented k n r)
local instance depthGroup : GrpObj (object k n r) := groupObject k n r
local instance oldUTGroup : GrpObj (Unitriangular.object k n) := Unitriangular.groupObject k n

def pointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ object k n r) ≃*
      Unitriangular.depthSubgroup (A := k) (n := n) (T := NaiveOrthogonal.globalRing X) r where
  toEquiv := (schemeRepresented k n r).homEquiv
  map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf k n r)
    (schemeRepresented k n r)).hom.app (op X)).hom.map_mul

/-- Closed inclusion retains both UT arrays on every scheme. -/
theorem inclusion_points (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ object k n r) :
    Unitriangular.schemePointsMulEquiv k n X (p ≫ inclusion k n r) =
      (pointsMulEquiv k n r X p).val := by
  change Unitriangular.represented (NaiveOrthogonal.affineOverHomEquiv _ _
    (p ≫ AffineEtaleReduction.affineMap (quotient k n r))) = _
  rw [ComponentAffine.coordinates_spec_comp]
  rfl

/-- Both group diagrams, not a supplied certificate. -/
theorem inclusion_isMonHom : IsMonHom (inclusion k n r) := by
  apply IntegralCyclicScheme.isMonHom_of_multiplication
  have h : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ object k n r),
      (p*q) ≫ inclusion k n r = (p ≫ inclusion k n r)*(q ≫ inclusion k n r) := by
    intro X p q
    apply (Unitriangular.schemePointsMulEquiv k n X).injective
    simp only [map_mul,inclusion_points]
    rfl
  have he := h (object k n r ⊗ object k n r) (fst _ _) (snd _ _)
  simp only [Hom.mul_def,lift_fst_snd,Category.id_comp] at he
  rw [he]
  congr 1

/-- Whole lift into the coefficient quotient, on arbitrary schemes. -/
def lift {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ Unitriangular.object k n)
    (hp : Unitriangular.schemePointsMulEquiv k n X p ∈ Unitriangular.depthSubgroup r) : X ⟶ object k n r :=
  (pointsMulEquiv k n r X).symm ⟨Unitriangular.schemePointsMulEquiv k n X p,hp⟩

theorem lift_inclusion {X : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ Unitriangular.object k n)
    (hp : Unitriangular.schemePointsMulEquiv k n X p ∈ Unitriangular.depthSubgroup r) :
    lift k n r p hp ≫ inclusion k n r = p := by
  apply (Unitriangular.schemePointsMulEquiv k n X).injective
  rw [inclusion_points,lift,MulEquiv.apply_symm_apply]

end LocalDensityMass.Unitriangular.Depth
