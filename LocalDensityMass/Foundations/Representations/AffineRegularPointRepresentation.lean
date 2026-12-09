import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! Finite-dimensional faithful regular representations of field-point
 groups. Scheme embeddings and scalar compatibility are separate obligations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.AffineRegularPoints
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
abbrev Points := affine (A := k) k ⟶ affine (A := k) R

omit [GrpObj (affine (A := k) R)] in
/-- Literal affine coordinates of the categorical identity. -/
theorem affineMap_id : affineMap (AlgHom.id k R) = 𝟙 (affine (A := k) R) := by
  apply Over.OverMorphism.ext
  exact Spec.map_id _

omit [GrpObj (affine (A := k) R)] in
theorem coordinates_id : coordinates R (𝟙 (affine (A := k) R)) = AlgHom.id k R := by
  rw [← affineMap_id (k := k) R, coordinates_affineMap]

/-- The constant point in the universal receiving algebra. -/
def constant (p : Points (k := k) R) : affine (A := k) R ⟶ affine (A := k) R :=
  pointsMap R (Algebra.ofId k R) p

/-- Right translation on the entire coordinate ring. -/
def translate (p : Points (k := k) R) : R →ₐ[k] R :=
  coordinates R (𝟙 (affine (A := k) R) * constant (k := k) R p)

theorem constant_mul (p q : Points (k := k) R) : constant (k := k) R (p*q) = constant (k := k) R p * constant (k := k) R q :=
  (pointsMap R (Algebra.ofId k R)).map_mul p q

theorem constant_pull (p : Points (k := k) R) (f : R →ₐ[k] R) :
    affineMap f ≫ constant (k := k) R p = constant (k := k) R p := by
  change affineMap f ≫ (affineMap (Algebra.ofId k R) ≫ p) = _
  rw [← Category.assoc,← affineMap_comp]
  have h : f.comp (Algebra.ofId k R) = Algebra.ofId k R := by ext
  rw [h]
  rfl

theorem translate_one : translate (k := k) R 1 = AlgHom.id k R := by
  change coordinates R (𝟙 _ * pointsMap R (Algebra.ofId k R) 1) = _
  rw [map_one,mul_one,coordinates_id]

/-- True group multiplication acts by composition, with the right-translation convention. -/
theorem translate_mul (p q : Points (k := k) R) : translate (k := k) R (p*q) = (translate (k := k) R p).comp (translate (k := k) R q) := by
  symm
  change (translate (k := k) R p).comp
    (coordinates R (𝟙 _ * constant (k := k) R q)) = translate (k := k) R (p*q)
  rw [← coordinates_comp,MonObj.comp_mul,Category.comp_id,constant_pull]
  have hp : affineMap (translate (k := k) R p) = 𝟙 _ * constant (k := k) R p :=
    affineMap_coordinates R _
  rw [hp,mul_assoc,← constant_mul]
  rfl

/-- Counit evaluation recovers every point coefficient. -/
theorem translate_counit (p : Points (k := k) R) : (counit (A := k) R).comp (translate (k := k) R p) = coordinates R p := by
  have he : affineMap (counit (A := k) R) = (1 : Points (k := k) R) := affineMap_coordinates R 1
  have hc : affineMap (counit (A := k) R) ≫ constant (k := k) R p = p := by
    change affineMap (counit (A := k) R) ≫ (affineMap (Algebra.ofId k R) ≫ p) = p
    rw [← Category.assoc,← affineMap_comp]
    have h : (counit (A := k) R).comp (Algebra.ofId k R) = AlgHom.id k k := by ext
    rw [h,affineMap_id,Category.id_comp]
  rw [translate,← coordinates_comp,MonObj.comp_mul,Category.comp_id,hc,he,one_mul]

omit [GrpObj (affine (A := k) R)] in
/-- Finite coefficient bound for all evaluations of one tensor. -/
theorem tensor_finite_bound (z : R ⊗[k] R) :
    ∃ s : Finset R, ∀ f : R →ₐ[k] k,
      Algebra.TensorProduct.lift (AlgHom.id k R) ((Algebra.ofId k R).comp f)
        (fun _ _ => Commute.all _ _) z ∈ Submodule.span k (s : Set R) := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅,fun f => by simp⟩
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s∪t,fun f => ?_⟩
    rw [map_add]
    exact (Submodule.span k (↑(s∪t) : Set R)).add_mem
      ((Submodule.span_mono (by intro x hx; exact Finset.mem_union_left t hx)) (hs f))
      ((Submodule.span_mono (by intro x hx; exact Finset.mem_union_right s hx)) (ht f))
  | tmul a b =>
    refine ⟨{a},fun f => ?_⟩
    change a * algebraMap k R (f b) ∈ _
    rw [mul_comm]
    have ha : a ∈ Submodule.span k ({a} : Set R) := Submodule.subset_span (Set.mem_singleton a)
    simpa only [Algebra.smul_def,Finset.coe_singleton] using (Submodule.span k ({a} : Set R)).smul_mem (f b) ha

/-- Every translate of one coordinate lies in an finite coefficient span. -/
theorem translate_finite_bound (r : R) :
    ∃ s : Finset R, ∀ p : Points (k := k) R, translate (k := k) R p r ∈ Submodule.span k (s : Set R) := by
  obtain ⟨s,hs⟩ := tensor_finite_bound (k := k) R (comultiplication (A := k) R r)
  refine ⟨s,fun p => ?_⟩
  have h := congrArg (fun f : R →ₐ[k] R => f r)
    (coordinates_mul R (𝟙 (affine (A := k) R)) (constant (k := k) R p))
  rw [coordinates_id] at h
  have hc : coordinates R (constant (k := k) R p) = (Algebra.ofId k R).comp (coordinates R p) :=
    coordinates_comp R (Algebra.ofId k R) p
  rw [hc] at h
  change translate (k := k) R p r =
    Algebra.TensorProduct.lift (AlgHom.id k R) ((Algebra.ofId k R).comp (coordinates R p))
      (fun _ _ => Commute.all _ _) (comultiplication (A := k) R r) at h
  rw [h]
  exact hs (coordinates R p)

/-- Finite set of algebra generators. -/
def generators [Algebra.FiniteType k R] : Finset R := Classical.choose (Algebra.FiniteType.out (R := k) (A := R))

omit [GrpObj (affine (A := k) R)] in
theorem generators_spec [Algebra.FiniteType k R] : Algebra.adjoin k (generators (k := k) R : Set R) = ⊤ :=
  Classical.choose_spec (Algebra.FiniteType.out (R := k) (A := R))

/-- The true span of all translates of the generators. -/
def carrier [Algebra.FiniteType k R] : Submodule k R :=
  Submodule.span k {x | ∃ p : Points (k := k) R, ∃ r ∈ generators (k := k) R, translate (k := k) R p r = x}

theorem generator_mem [Algebra.FiniteType k R] {r : R} (hr : r ∈ generators (k := k) R) : r ∈ carrier (k := k) R := by
  apply Submodule.subset_span
  exact ⟨1,r,hr,by rw [translate_one]; rfl⟩

theorem carrier_stable [Algebra.FiniteType k R] (p : Points (k := k) R) {r : R} (hr : r ∈ carrier (k := k) R) :
    translate (k := k) R p r ∈ carrier (k := k) R := by
  refine Submodule.span_induction (p := fun x _ => translate (k := k) R p x ∈ carrier (k := k) R)
    (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) hr
  · obtain ⟨q,r,hr,rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨p*q,r,hr,by rw [translate_mul]; rfl⟩
  · simp
  · simpa only [map_add] using (carrier (k := k) R).add_mem hx hy
  · simpa only [map_smul] using (carrier (k := k) R).smul_mem c hx

/-- The all-point orbit span is finite dimensional, from tensor coefficients. -/
theorem carrier_finite [Algebra.FiniteType k R] : Module.Finite k (carrier (k := k) R) := by
  classical
  choose s hs using translate_finite_bound (k := k) R
  let S := (generators (k := k) R).biUnion s
  have hle : carrier (k := k) R ≤ Submodule.span k (S : Set R) := by
    apply Submodule.span_le.mpr
    rintro x ⟨p,r,hr,rfl⟩
    apply Submodule.span_mono _ (hs r p)
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨r,hr,hy⟩
  letI : Module.Finite k (Submodule.span k (S : Set R)) := Module.Finite.span_of_finite k S.finite_toSet
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Finite-dimensional regular action on generator-orbit coordinates. -/
def representation [Algebra.FiniteType k R] : Points (k := k) R →* Module.End k (carrier (k := k) R) where
  toFun p :=
    { toFun := fun x => ⟨translate (k := k) R p x.val,carrier_stable (k := k) R p x.property⟩
      map_add' := by intro x y; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intro c x; apply Subtype.ext; exact map_smul _ _ _ }
  map_one' := by ext x; change translate (k := k) R 1 x.val = x.val; rw [translate_one]; rfl
  map_mul' := by
    intro p q
    ext x
    change translate (k := k) R (p*q) x.val = translate (k := k) R p (translate (k := k) R q x.val)
    rw [translate_mul]
    rfl

/-- No faithfulness certificate: counit and algebra generators recover the point. -/
theorem representation_injective [Algebra.FiniteType k R] : Function.Injective (representation (k := k) R) := by
  intro p q hpq
  apply (coordinatesEquiv R).injective
  apply AlgHom.ext_of_adjoin_eq_top (generators_spec (k := k) R)
  intro r hr
  have h := LinearMap.congr_fun hpq ⟨r,generator_mem (k := k) R hr⟩
  have hval := congrArg Subtype.val h
  have hc := congrArg (counit (A := k) R) hval
  exact (congrArg (fun f : R →ₐ[k] k => f r) (translate_counit (k := k) R p)).symm.trans
    (hc.trans (congrArg (fun f : R →ₐ[k] k => f r) (translate_counit (k := k) R q)))
end LocalDensityMass.AffineRegularPoints
