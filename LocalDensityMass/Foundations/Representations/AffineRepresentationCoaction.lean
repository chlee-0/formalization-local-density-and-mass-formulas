import LocalDensityMass.Foundations.Unipotence.SchemeLinearUnipotence
import LocalDensityMass.Geometry.Smoothening.AffineHopf
import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoactionCoefficients

/-! Whole coaction of every affine group representation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Basis (Fin n) k V) (r : Representation (affine (A := k) R) b)

local instance representationAffine : IsAffine (affine (A := k) R).left :=
  inferInstanceAs (IsAffine (Spec _))

def nativeEntry (i j : Fin n) : R :=
  (matrixPoints _ b r R (𝟙 _)).matrix i j

theorem matrixPoints_affineMap {T : Type u} [CommRing T] [Algebra k T] (f : R →ₐ[k] T) :
    matrixPoints (affine (A := k) R) b r T (affineMap f) =
      (matrixPoints (affine (A := k) R) b r R (𝟙 _)).map 0 f := by
  simpa only [Category.comp_id] using
    matrixPoints_natural (affine (A := k) R) b r f (𝟙 _)

theorem nativeEntry_evaluate {T : Type u} [CommRing T] [Algebra k T]
    (f : R →ₐ[k] T) (i j : Fin n) :
    forward (affine (A := k) R) b r T (affineMap f) i j = f (nativeEntry R b r i j) := by
  exact congrArg (fun x : NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) k) T => x.matrix i j)
    (matrixPoints_affineMap R b r f)

theorem nativeEntry_mul (T : Type u) [CommRing T] [Algebra k T]
    (p q : affine (A := k) T ⟶ affine (A := k) R) (i j : Fin n) :
    forward (affine (A := k) R) b r T (p*q) i j =
      ∑ t, forward (affine (A := k) R) b r T p i t * forward (affine (A := k) R) b r T q t j := by
  simpa only [Matrix.mul_apply] using congrArg (fun x : Matrix (Fin n) (Fin n) T => x i j)
    ((forward (affine (A := k) R) b r T).map_mul p q)

/-- Both universal factors and group multiplication give every whole entry. -/
theorem nativeEntry_comul (i j : Fin n) :
    comultiplication (A := k) R (nativeEntry R b r i j) =
      ∑ t, nativeEntry R b r i t ⊗ₜ[k] nativeEntry R b r t j := by
  let p : affine (A := k) (R ⊗[k] R) ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeLeft
  let q : affine (A := k) (R ⊗[k] R) ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeRight
  have he : affineMap (comultiplication (A := k) R) = p*q := affineMap_coordinates R (p*q)
  have h := nativeEntry_mul R b r (R ⊗[k] R) p q i j
  rw [← he] at h
  simpa only [p,q,nativeEntry_evaluate,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one] using h

theorem nativeEntry_counit (i j : Fin n) :
    counit (A := k) R (nativeEntry R b r i j) = if i = j then 1 else 0 := by
  have he : affineMap (counit (A := k) R) = (1 : affine (A := k) k ⟶ affine (A := k) R) := by
    exact affineMap_coordinates R 1
  have h := matrixPoints_natural _ b r (counit (A := k) R) (𝟙 _)
  rw [Category.comp_id,he,map_one] at h
  have hh := congrArg (fun x : NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) k) k => x.matrix i j) h
  simpa [nativeEntry,NaiveOrthogonal.Point.map,NaiveOrthogonal.Point.one_matrix,Matrix.one_apply] using hh.symm

/-- Full coaction. The representation supplies its entries. -/
def nativeCoaction : V →ₗ[k] V ⊗[k] R :=
  b.constr k (fun j => ∑ i, b i ⊗ₜ[k] nativeEntry R b r i j)

@[simp] theorem nativeCoaction_basis (j : Fin n) :
    nativeCoaction R b r (b j) = ∑ i, b i ⊗ₜ[k] nativeEntry R b r i j := by
  simp [nativeCoaction]

/-- The coaction evaluates to the operator over every algebra. -/
theorem nativeCoaction_evaluate {T : Type u} [CommRing T] [Algebra k T]
    (f : R →ₐ[k] T) (v : V) :
    (TensorProduct.comm k V T) (TensorProduct.map LinearMap.id f.toLinearMap (nativeCoaction R b r v)) =
      operators _ b r T (affineMap f) (1 ⊗ₜ[k] v) := by
  have hn := matrixPoints_natural _ b r f (𝟙 _)
  rw [Category.comp_id] at hn
  have hl : (TensorProduct.comm k V T).toLinearMap.comp
      ((TensorProduct.map LinearMap.id f.toLinearMap).comp (nativeCoaction R b r)) =
      ((operators _ b r T (affineMap f)).restrictScalars k).comp (TensorProduct.mk k T V 1) := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply,nativeCoaction_basis,map_sum,TensorProduct.map_tmul,
      LinearMap.id_apply,AlgHom.toLinearMap_apply,TensorProduct.comm_tmul,
      LinearMap.restrictScalars_apply,TensorProduct.mk_apply,operators_toLin,hn]
    simp [Matrix.toLin_apply,Basis.baseChange_repr_tmul,Basis.baseChange_apply,
      Matrix.mulVec,dotProduct,nativeEntry,Algebra.smul_def,Finsupp.single_apply,NaiveOrthogonal.Point.map,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  exact LinearMap.congr_fun hl v

theorem nativeCoaction_counit (v : V) :
    FiniteCoordinateSubcomodule.slice (counit (A := k) R).toLinearMap (nativeCoaction R b r v) = v := by
  have hl : (FiniteCoordinateSubcomodule.slice (counit (A := k) R).toLinearMap).comp
      (nativeCoaction R b r) = LinearMap.id := by
    apply b.ext
    intro j
    simp [nativeCoaction_basis,nativeEntry_counit]
  exact LinearMap.congr_fun hl v

/-- Entire coassociativity,derived from the group-map entries. -/
theorem nativeCoaction_coassoc (v : V) :
    TensorProduct.map (nativeCoaction R b r) LinearMap.id (nativeCoaction R b r v) =
      (TensorProduct.assoc k V R R).symm
        (TensorProduct.map LinearMap.id (comultiplication (A := k) R).toLinearMap (nativeCoaction R b r v)) := by
  have hl : (TensorProduct.map (nativeCoaction R b r) LinearMap.id).comp (nativeCoaction R b r) =
      (TensorProduct.assoc k V R R).symm.toLinearMap.comp
        ((TensorProduct.map LinearMap.id (comultiplication (A := k) R).toLinearMap).comp (nativeCoaction R b r)) := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply,nativeCoaction_basis,map_sum,TensorProduct.map_tmul,
      LinearMap.id_apply,TensorProduct.sum_tmul,AlgHom.toLinearMap_apply,nativeEntry_comul,
      TensorProduct.tmul_sum,TensorProduct.assoc_symm_tmul]
    exact Finset.sum_comm
  exact LinearMap.congr_fun hl v

/-- Invariant means the same universal rational coaction invariant. -/
theorem invariant_iff (v : V) : nativeCoaction R b r v = v ⊗ₜ[k] (1 : R) ↔
    coaction (affine (A := k) R) b r v = v ⊗ₜ[k] (1 : coordinateRing (affine (A := k) R)) := by
  constructor
  · intro hv
    apply (invariant_iff_all_actions _ b r v).mpr
    intro T _ _ p a
    have h := nativeCoaction_evaluate R b r (coordinates R p) v
    rw [affineMap_coordinates,hv] at h
    have h1 : operators _ b r T p (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v := by simpa using h.symm
    calc
      _ = a • operators _ b r T p (1 ⊗ₜ[k] v) := by
        simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using
          map_smul (operators _ b r T p) a ((1 : T) ⊗ₜ[k] v)
      _ = _ := by rw [h1]; simp [TensorProduct.smul_tmul']
  · intro hv
    have h := (invariant_iff_all_actions _ b r v).mp hv R (𝟙 _) 1
    have hn := nativeCoaction_evaluate R b r (AlgHom.id k R) v
    have hi : affineMap (AlgHom.id k R) = 𝟙 (affine (A := k) R) := by
      apply Over.OverMorphism.ext
      exact Spec.map_id _
    rw [hi] at hn
    apply (TensorProduct.comm k V R).injective
    simpa using hn.trans h

variable {B : Type u} [CommRing B] [Algebra k B] [GrpObj (affine (A := k) B)]
  (f : affine (A := k) R ⟶ affine (A := k) B) [IsMonHom f]
local instance representationTargetAffine : IsAffine (affine (A := k) B).left :=
  inferInstanceAs (IsAffine (Spec _))

local instance nativeRepresentationTarget : GrpObj (Unitriangular.glObject k n) :=
  NaiveOrthogonal.groupObject 0

/-- Composition of the given group morphisms. -/
def pullbackRepresentation (s : Representation (affine (A := k) B) b) :
    Representation (affine (A := k) R) b :=
  ⟨f ≫ s.morphism,CategoryTheory.instIsMonHomComp _ _⟩

theorem pullback_operators (s : Representation (affine (A := k) B) b)
    (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ affine (A := k) R) :
    operators _ b (pullbackRepresentation R b f s) T p = operators _ b s T (p ≫ f) := by
  change (LinearMap.toMatrixAlgEquiv (b.baseChange T)).symm
      ((NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ (f ≫ s.morphism))).matrix) =
    (LinearMap.toMatrixAlgEquiv (b.baseChange T)).symm
      ((NaiveOrthogonal.affinePointsMulEquiv 0 T ((p ≫ f) ≫ s.morphism)).matrix)
  exact congrArg (fun z : affine (A := k) T ⟶ Unitriangular.glObject k n =>
    (LinearMap.toMatrixAlgEquiv (b.baseChange T)).symm
      ((NaiveOrthogonal.affinePointsMulEquiv 0 T z).matrix)) (Category.assoc p f s.morphism).symm

theorem nativeCoaction_pullback (s : Representation (affine (A := k) B) b) (v : V) :
    TensorProduct.map LinearMap.id (coordinates B f).toLinearMap (nativeCoaction B b s v) =
      nativeCoaction R b (pullbackRepresentation R b f s) v := by
  apply (TensorProduct.comm k V R).injective
  rw [nativeCoaction_evaluate]
  have hi : affineMap (AlgHom.id k R) = 𝟙 (affine (A := k) R) := by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  have h := nativeCoaction_evaluate R b (pullbackRepresentation R b f s) (AlgHom.id k R) v
  rw [hi,pullback_operators,Category.id_comp] at h
  simpa only [AlgHom.toLinearMap_id,TensorProduct.map_id,LinearMap.id_apply,affineMap_coordinates] using h.symm

/-- Coordinate injection reflects whole invariant equations, no quotient FF input. -/
theorem unipotent_of_coordinates_injective
    (hf : Function.Injective (coordinates B f))
    (hR : IsUnipotent (affine (A := k) R)) : IsUnipotent (affine (A := k) B) := by
  intro W _ _ _ _ N c s
  obtain ⟨v,hv,he⟩ := hR W N c (pullbackRepresentation R c f s)
  have hn := (invariant_iff R c (pullbackRepresentation R c f s) v).mpr he
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := W) (coordinates B f).toLinearMap hf
  have hb : nativeCoaction B c s v = v ⊗ₜ[k] (1 : B) := by
    apply hi
    change TensorProduct.map (LinearMap.id : W →ₗ[k] W) (coordinates B f).toLinearMap
      (nativeCoaction B c s v) = TensorProduct.map LinearMap.id (coordinates B f).toLinearMap
        (v ⊗ₜ[k] (1 : B))
    rw [nativeCoaction_pullback,hn]
    simp
  exact ⟨v,hv,(invariant_iff B c s v).mp hb⟩

end LocalDensityMass.SchemeLinear
