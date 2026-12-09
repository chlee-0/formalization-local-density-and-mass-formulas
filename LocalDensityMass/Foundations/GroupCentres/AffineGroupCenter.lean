import LocalDensityMass.Foundations.FlatDescent.TensorFunctionalSlice
import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! Literal whole commutator equations for the E20.5 group-centre step.
ALL right-factor linear slices are used;field points do not detect these
scheme equations. No reducedness,Smoothness or positive dimension is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineGroupCenter
universe u
open AffineEtaleReduction FiniteCoordinateSubcomodule
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- ALL functional slices detect an entire tensor,with arbitrary first module. -/
theorem tensor_eq_zero_of_slices {M N : Type u} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (z : M ⊗[k] N)
    (h : ∀ ell : N →ₗ[k] k, slice ell z = 0) : z = 0 := by
  classical
  let b := Module.Free.chooseBasis k N
  let e := TensorProduct.equivFinsuppOfBasisRight (M := M) b
  apply e.injective
  ext i
  have he (w : M ⊗[k] N) : e w i = slice (b.coord i) w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
    | tmul x y => simp [e,TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  simpa only [map_zero,Finsupp.zero_apply] using (he z).trans (h (b.coord i))

variable (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]

/-- Difference of both full universal products on the same group. -/
def defect (r : R) : R ⊗[k] R :=
  comultiplication (A := k) R r -
    Algebra.TensorProduct.comm k R R (comultiplication (A := k) R r)

/-- Every right-factor functional is retained,including infinitesimal equations. -/
def equation (r : R) (ell : R →ₗ[k] k) : R := slice ell (defect (k := k) R r)
def ideal : Ideal R := Ideal.span {x | ∃ r ell, equation (k := k) R r ell = x}
abbrev Ring := R ⧸ ideal (k := k) R
def quotient : R →ₐ[k] Ring (k := k) R := Ideal.Quotient.mkₐ k _

variable {R} {T : Type u} [CommRing T] [Algebra k T]

/-- Whole tensor naturality of every functional coefficient. -/
theorem slice_map (f : R →ₐ[k] T) (ell : R →ₗ[k] k) (z : R ⊗[k] R) :
    slice ell (Algebra.TensorProduct.map f (AlgHom.id k R) z) = f (slice ell z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp only [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,slice_tmul,map_smul]

/-- Vanishing of the entire ideal is equivalent to the entire universal
commutator equation after the receiving scalar map. -/
theorem ideal_le_ker_iff (f : R →ₐ[k] T) :
    ideal (k := k) R ≤ RingHom.ker f ↔
      ∀ r, Algebra.TensorProduct.map f (AlgHom.id k R) (defect (k := k) R r) = 0 := by
  constructor
  · intro h r
    apply tensor_eq_zero_of_slices
    intro ell
    rw [slice_map]
    exact h (Ideal.subset_span ⟨r,ell,rfl⟩)
  · intro h
    apply Ideal.span_le.mpr
    rintro x ⟨r,ell,rfl⟩
    change f (equation (k := k) R r ell) = 0
    rw [equation,← slice_map,h r,map_zero]

/-- Full tensor evaluation of both swapped products. -/
theorem evaluation_swap (f g : R →ₐ[k] T) (z : R ⊗[k] R) :
    Algebra.TensorProduct.productMap f g (Algebra.TensorProduct.comm k R R z) =
      Algebra.TensorProduct.productMap g f z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp [mul_comm]

theorem evaluation_map {S : Type u} [CommRing S] [Algebra k S]
    (f : R →ₐ[k] T) (a : T →ₐ[k] S) (b : R →ₐ[k] S) (z : R ⊗[k] R) :
    Algebra.TensorProduct.productMap a b (Algebra.TensorProduct.map f (AlgHom.id k R) z) =
      Algebra.TensorProduct.productMap (a.comp f) b z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rfl

/-- The ideal represents universal commutation over every scalar
algebra,including zero/nonreduced/nonflat receiving algebras. -/
theorem ideal_le_ker_iff_central (f : R →ₐ[k] T) :
    ideal (k := k) R ≤ RingHom.ker f ↔
      ∀ (S : Type u) [CommRing S] [Algebra k S] (a : T →ₐ[k] S)
        (q : affine (A := k) S ⟶ affine (A := k) R),
        Commute (affineMap (a.comp f)) q := by
  rw [ideal_le_ker_iff]
  constructor
  · intro h S _ _ a q
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap (a.comp f) * q) = coordinates R (q * affineMap (a.comp f))
    simp only [coordinates_mul,coordinates_affineMap]
    apply AlgHom.ext
    intro r
    have he := congrArg (Algebra.TensorProduct.productMap a (coordinates R q)) (h r)
    rw [evaluation_map,map_zero,defect,map_sub,evaluation_swap] at he
    exact sub_eq_zero.mp he
  · intro h r
    have he := (h (T ⊗[k] R) Algebra.TensorProduct.includeLeft
      (affineMap (Algebra.TensorProduct.includeRight : R →ₐ[k] T ⊗[k] R))).eq
    have hc := congrArg (fun p => coordinates R p r) he
    rw [coordinates_mul,coordinates_mul,coordinates_affineMap,coordinates_affineMap] at hc
    have hl : Algebra.TensorProduct.productMap
        ((Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[k] R).comp f)
        (Algebra.TensorProduct.includeRight : R →ₐ[k] T ⊗[k] R) =
        Algebra.TensorProduct.map f (AlgHom.id k R) := by
      ext x <;> simp
    have hr : Algebra.TensorProduct.productMap
        (Algebra.TensorProduct.includeRight : R →ₐ[k] T ⊗[k] R)
        ((Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[k] R).comp f) =
        (Algebra.TensorProduct.map f (AlgHom.id k R)).comp
          (Algebra.TensorProduct.comm k R R).toAlgHom := by
      ext x <;> simp
    change Algebra.TensorProduct.productMap _ _ _ = Algebra.TensorProduct.productMap _ _ _ at hc
    rw [hl,hr] at hc
    change (Algebra.TensorProduct.map f (AlgHom.id k R))
        (comultiplication (A := k) R r) =
      (Algebra.TensorProduct.map f (AlgHom.id k R))
        (Algebra.TensorProduct.comm k R R (comultiplication (A := k) R r)) at hc
    rw [defect,map_sub]
    exact sub_eq_zero.mpr hc

variable (R)
abbrev object : Over (NaiveOrthogonal.Base (A := k)) := affine (A := k) (Ring (k := k) R)
def inclusion : object (k := k) R ⟶ affine (A := k) R := affineMap (quotient (k := k) R)
theorem inclusion_closed : IsClosedImmersion (inclusion (k := k) R).left :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

variable {R}
/-- Every universally commuting point factors through the entire ideal. -/
def lift (f : R →ₐ[k] T) (hf : ideal (k := k) R ≤ RingHom.ker f) :
    Ring (k := k) R →ₐ[k] T := Ideal.Quotient.liftₐ _ f (fun _ hx => hf hx)
theorem lift_comp (f : R →ₐ[k] T) (hf : ideal (k := k) R ≤ RingHom.ker f) :
    (lift f hf).comp (quotient (k := k) R) = f := rfl

/-- The quotient point satisfies all universal commutation equations. -/
theorem quotient_central :
    ∀ (S : Type u) [CommRing S] [Algebra k S] (a : Ring (k := k) R →ₐ[k] S)
      (q : affine (A := k) S ⟶ affine (A := k) R),
      Commute (affineMap (a.comp (quotient (k := k) R))) q :=
  (ideal_le_ker_iff_central (quotient (k := k) R)).mp
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)

/-- Every affine test of the closed centre commutes with every
group point;there are no reduced/field/flat restrictions on the test. -/
theorem inclusion_commute (p : affine (A := k) T ⟶ object (k := k) R)
    (q : affine (A := k) T ⟶ affine (A := k) R) :
    Commute (p ≫ inclusion (k := k) R) q := by
  have he := quotient_central (R := R) T (coordinates (Ring (k := k) R) p) q
  have hp : affineMap ((coordinates (Ring (k := k) R) p).comp (quotient (k := k) R)) =
      p ≫ inclusion (k := k) R := by
    rw [affineMap_comp,affineMap_coordinates]
    rfl
  rw [hp] at he
  exact he

/-- Universally commuting affine points form a subgroup, with all
further scalar extensions retained in the definition. -/
def pointSubgroup (T : Type u) [CommRing T] [Algebra k T] :
    Subgroup (affine (A := k) T ⟶ affine (A := k) R) where
  carrier := {p | ∀ (S : Type u) [CommRing S] [Algebra k S] (a : T →ₐ[k] S)
    (q : affine (A := k) S ⟶ affine (A := k) R), Commute (pointsMap R a p) q}
  one_mem' := by
    intro S _ _ a q
    rw [map_one]
    exact Commute.one_left q
  mul_mem' hp hq := by
    intro S _ _ a q
    rw [map_mul]
    exact (hp S a q).mul_left (hq S a q)
  inv_mem' hp := by
    intro S _ _ a q
    rw [map_inv]
    exact (hp S a q).inv_left

/-- The whole ideal detects exactly this universal subgroup condition. -/
theorem mem_pointSubgroup_iff (p : affine (A := k) T ⟶ affine (A := k) R) :
    p ∈ pointSubgroup (k := k) (R := R) T ↔ ideal (k := k) R ≤ RingHom.ker (coordinates R p) := by
  rw [ideal_le_ker_iff_central]
  change (∀ (S : Type u) [CommRing S] [Algebra k S] (a : T →ₐ[k] S)
    (q : affine (A := k) S ⟶ affine (A := k) R), Commute (pointsMap R a p) q) ↔ _
  have he (S : Type u) [CommRing S] [Algebra k S] (a : T →ₐ[k] S) :
      affineMap (a.comp (coordinates R p)) = pointsMap R a p := by
    rw [affineMap_comp,affineMap_coordinates]
    rfl
  simp only [he]

/-- The centre algebra represents the entire universal point subgroup,
not only commuting points over the base field. -/
def represented : (Ring (k := k) R →ₐ[k] T) ≃ pointSubgroup (k := k) (R := R) T where
  toFun f := ⟨affineMap (f.comp (quotient (k := k) R)), by
    rw [mem_pointSubgroup_iff (k := k),coordinates_affineMap]
    intro r hr
    change f (quotient (k := k) R r) = 0
    rw [show quotient (k := k) R r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr,map_zero]⟩
  invFun p := lift (k := k) (coordinates R p.val) ((mem_pointSubgroup_iff (k := k) p.val).mp p.property)
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    change (lift (k := k) (coordinates R
      (affineMap (f.comp (quotient (k := k) R)))) _).comp (quotient (k := k) R) =
        f.comp (quotient (k := k) R)
    rw [lift_comp,coordinates_affineMap]
  right_inv p := by
    apply Subtype.ext
    change affineMap ((lift (k := k) (coordinates R p.val) _).comp (quotient (k := k) R)) = p.val
    rw [lift_comp,affineMap_coordinates]

end LocalDensityMass.AffineGroupCenter
