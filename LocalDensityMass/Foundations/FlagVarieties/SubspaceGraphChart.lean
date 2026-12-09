import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! A literal affine graph chart and its universal split subspace. This is
one chart for the prospective flag parameter scheme, not its gluing or a
projectivity theorem. All coefficient equations retain arbitrary scalar rings. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {R : Type u} {I J : Type} [CommRing R] [Fintype I] [Fintype J]

/-- The graph embedding into the same coordinate space. -/
def embedding (A : Matrix J I R) : (I → R) →ₗ[R] (I ⊕ J → R) where
  toFun x := Sum.elim x (A.mulVec x)
  map_add' x y := by ext t; cases t <;> simp [Matrix.mulVec_add]
  map_smul' c x := by ext t; cases t <;> simp [Matrix.mulVec_smul]

def graph (A : Matrix J I R) : Submodule R (I ⊕ J → R) :=
  LinearMap.range (embedding A)

/-- Projection is a left inverse over every commutative ring. -/
theorem embedding_left (A : Matrix J I R) (x : I → R) (i : I) :
    embedding A x (Sum.inl i) = x i := rfl

theorem embedding_injective (A : Matrix J I R) : Function.Injective (embedding A) := by
  intro x y h
  funext i
  exact congrFun h (Sum.inl i)

/-- Whole graph membership is exactly the literal coefficient equations. -/
theorem mem_graph (A : Matrix J I R) (z : I ⊕ J → R) :
    z ∈ graph A ↔ ∀ j, z (Sum.inr j) = ∑ i, A j i * z (Sum.inl i) := by
  constructor
  · rintro ⟨x,rfl⟩ j
    rfl
  · intro h
    refine ⟨fun i => z (Sum.inl i),?_⟩
    funext t
    cases t with
    | inl i => rfl
    | inr j => exact (h j).symm

/-- A split quotient, with the whole graph as its kernel. -/
def quotient (A : Matrix J I R) : (I ⊕ J → R) →ₗ[R] (J → R) where
  toFun z := fun j => z (Sum.inr j) - ∑ i, A j i * z (Sum.inl i)
  map_add' x y := by
    ext j
    simp only [Pi.add_apply,Pi.sub_apply,Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    ext j
    simp only [Pi.smul_apply,Pi.sub_apply,RingHom.id_apply,smul_eq_mul,Matrix.mulVec,dotProduct,mul_sub,← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem quotient_ker (A : Matrix J I R) : LinearMap.ker (quotient A) = graph A := by
  ext z
  rw [LinearMap.mem_ker,mem_graph]
  change ((fun j => z (Sum.inr j)) - A.mulVec (fun i => z (Sum.inl i)) = 0) ↔ _
  rw [sub_eq_zero,funext_iff]
  rfl

theorem quotient_surjective (A : Matrix J I R) : Function.Surjective (quotient A) := by
  intro y
  refine ⟨Sum.elim (fun _ : I => (0 : R)) y,?_⟩
  ext j
  simp [quotient,Matrix.mulVec,dotProduct]

/-- Each graph is a free direct summand, including zero rings and empty blocks. -/
def splitting (A : Matrix J I R) : (I ⊕ J → R) ≃ₗ[R] (I → R) × (J → R) where
  toFun z := (fun i => z (Sum.inl i),quotient A z)
  invFun xy := embedding A xy.1 + Sum.elim (fun _ : I => (0 : R)) xy.2
  left_inv z := by
    funext t
    cases t <;> simp [embedding,quotient,Matrix.mulVec,dotProduct]
  right_inv xy := by
    apply Prod.ext
    · funext i; simp [embedding]
    · ext j; simp [embedding,quotient,Matrix.mulVec,dotProduct]
  map_add' x y := by simp [map_add]; rfl
  map_smul' c x := by simp [map_smul]; rfl

/-- Distinct chart matrices give distinct entire subspaces over every ring. -/
theorem graph_injective : Function.Injective (graph (R := R) (I := I) (J := J)) := by
  intro A B h
  classical
  ext j i
  have hz : embedding A (Pi.single i 1) ∈ graph B := by
    rw [← h]
    exact ⟨_,rfl⟩
  have he := (mem_graph B _).mp hz j
  change A.mulVec (Pi.single i 1) j = B.mulVec (Pi.single i 1) j at he
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using he

variable {k : Type u} [Field k]

/-- Literal polynomial affine space of graph coefficients. -/
abbrev object (k : Type u) (I J : Type) [Field k] :=
  AffineEtaleReduction.affine (A := k) (MvPolynomial (J × I) k)

def coordinates {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ object k I J) : Matrix J I (NaiveOrthogonal.globalRing X) :=
  fun j i => NaiveOrthogonal.affineOverHomEquiv _ X q (MvPolynomial.X (j,i))

def point (X : Over (NaiveOrthogonal.Base (A := k)))
    (A : Matrix J I (NaiveOrthogonal.globalRing X)) : X ⟶ object k I J :=
  (NaiveOrthogonal.affineOverHomEquiv _ X).symm (MvPolynomial.aeval (fun ji => A ji.1 ji.2))

@[simp] theorem point_coordinates (X : Over (NaiveOrthogonal.Base (A := k)))
    (A : Matrix J I (NaiveOrthogonal.globalRing X)) : coordinates (point X A) = A := by
  ext j i
  change ((NaiveOrthogonal.affineOverHomEquiv _ X)
    ((NaiveOrthogonal.affineOverHomEquiv _ X).symm
      (MvPolynomial.aeval (fun ji : J × I => A ji.1 ji.2)))) _ = _
  rw [Equiv.apply_symm_apply]
  simp

theorem hom_ext {X : Over (NaiveOrthogonal.Base (A := k))}
    {q z : X ⟶ object k I J} (h : coordinates q = coordinates z) : q = z := by
  apply (NaiveOrthogonal.affineOverHomEquiv _ X).injective
  apply MvPolynomial.algHom_ext
  intro ji
  exact congrFun (congrFun h ji.1) ji.2

@[simp] theorem coordinates_point {X : Over (NaiveOrthogonal.Base (A := k))}
    (q : X ⟶ object k I J) : point X (coordinates q) = q :=
  hom_ext (point_coordinates X _)

/-- Every scheme has the exact matrix parameterization, with both inverse laws. -/
def pointEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ object k I J) ≃ Matrix J I (NaiveOrthogonal.globalRing X) where
  toFun := coordinates
  invFun := point X
  left_inv := coordinates_point
  right_inv := point_coordinates X

theorem coordinates_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (q : Y ⟶ object k I J) :
    coordinates (f ≫ q) = (coordinates q).map (NaiveOrthogonal.globalPullback f) := by
  ext j i
  change NaiveOrthogonal.affineOverHomEquiv _ X (f ≫ q) _ = _
  rw [NaiveOrthogonal.affineOverHomEquiv_comp]
  rfl

theorem graph_natural {S : Type u} [CommRing S] (f : R →+* S)
    (A : Matrix J I R) (z : I ⊕ J → R) (hz : z ∈ graph A) :
    f ∘ z ∈ graph (A.map f) := by
  rw [mem_graph] at hz ⊢
  intro j
  simpa [Matrix.map_apply,map_sum,map_mul] using congrArg f (hz j)

variable {V : Type u} [AddCommGroup V] [Module k V]
  (b : Basis (I ⊕ J) k V) (T : Type u) [CommRing T] [Algebra k T]

/-- The chart subspace in the same scalar-extended carrier. -/
def scalarGraph (A : Matrix J I T) : Submodule T (T ⊗[k] V) :=
  (graph A).comap (b.baseChange T).equivFun.toLinearMap

theorem mem_scalarGraph (A : Matrix J I T) (z : T ⊗[k] V) :
    z ∈ scalarGraph b T A ↔ ∀ j,
      (b.baseChange T).repr z (Sum.inr j) =
        ∑ i, A j i * (b.baseChange T).repr z (Sum.inl i) :=
  mem_graph A _

/-- Every member is a split free subspace of the tensor module. -/
def scalarSplitting (A : Matrix J I T) : (T ⊗[k] V) ≃ₗ[T] (I → T) × (J → T) :=
  (b.baseChange T).equivFun.trans (splitting A)

theorem scalarGraph_injective : Function.Injective (scalarGraph b T) := by
  intro A B h
  apply graph_injective
  ext z
  have he := congrArg (fun W : Submodule T (T ⊗[k] V) =>
    (b.baseChange T).equivFun.symm z ∈ W) h
  simpa only [scalarGraph,Submodule.mem_comap,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using (Iff.of_eq he)

/-- The graph generators and quotient in the tensor module. -/
def scalarEmbedding (A : Matrix J I T) : (I → T) →ₗ[T] (T ⊗[k] V) :=
  (b.baseChange T).equivFun.symm.toLinearMap.comp (embedding A)

def scalarQuotient (A : Matrix J I T) : (T ⊗[k] V) →ₗ[T] (J → T) :=
  (quotient A).comp (b.baseChange T).equivFun.toLinearMap

theorem scalarEmbedding_range (A : Matrix J I T) :
    LinearMap.range (scalarEmbedding b T A) = scalarGraph b T A := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,(b.baseChange T).equivFun.apply_symm_apply _ |>.symm⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,(b.baseChange T).equivFun.symm_apply_eq.mpr hx⟩

theorem scalarQuotient_ker (A : Matrix J I T) :
    LinearMap.ker (scalarQuotient b T A) = scalarGraph b T A := by
  rw [scalarQuotient,LinearMap.ker_comp,quotient_ker]
  rfl

/-- Whole subspace preservation is a finite system of literal chart coefficients. -/
theorem preserves_iff [DecidableEq I] (A : Matrix J I T) (f : Module.End T (T ⊗[k] V)) :
    (∀ z ∈ scalarGraph b T A, f z ∈ scalarGraph b T A) ↔
      ∀ i j, scalarQuotient b T A (f (scalarEmbedding b T A (Pi.single i 1))) j = 0 := by
  classical
  let g := (scalarQuotient b T A).comp (f.comp (scalarEmbedding b T A))
  have hzero : (∀ z ∈ scalarGraph b T A, f z ∈ scalarGraph b T A) ↔ g = 0 := by
    constructor
    · intro h
      apply LinearMap.ext
      intro x
      funext j
      have hz := h _ (show scalarEmbedding b T A x ∈ scalarGraph b T A from
        scalarEmbedding_range b T A ▸ ⟨x,rfl⟩)
      rw [← scalarQuotient_ker] at hz
      change scalarQuotient b T A (f (scalarEmbedding b T A x)) = 0 at hz
      exact congrFun hz j
    · intro h z hz
      rw [← scalarEmbedding_range] at hz
      obtain ⟨x,rfl⟩ := hz
      rw [← scalarQuotient_ker]
      exact congrArg (fun q : (I → T) →ₗ[T] (J → T) => q x) h
  rw [hzero]
  constructor
  · intro h i j
    exact congrArg (fun q : (I → T) →ₗ[T] (J → T) => q (Pi.single i 1) j) h
  · intro h
    apply (Pi.basisFun T I).ext
    intro i
    funext j
    simpa [g,Pi.basisFun_apply] using h i j

/-- Left-block subspace, not a detached coordinate model. -/
def leftSpace : Submodule k V := Submodule.span k (Set.range (fun i : I => b (Sum.inl i)))

/-- The zero chart is EXACTLY the entire old scalar inclusion image. -/
theorem scalarGraph_zero : scalarGraph b T 0 =
    LinearMap.range (AlgebraTensorModule.lTensor T T (leftSpace b).subtype) := by
  classical
  apply le_antisymm
  · intro z hz
    have hc := (mem_scalarGraph b T 0 z).mp hz
    have he := (b.baseChange T).sum_repr z
    rw [← he]
    apply Submodule.sum_mem
    intro t _
    cases t with
    | inl i =>
      apply Submodule.smul_mem
      exact ⟨(1 : T) ⊗ₜ[k] (⟨b (Sum.inl i),Submodule.subset_span ⟨i,rfl⟩⟩ : leftSpace b),by simp only [AlgebraTensorModule.lTensor_tmul,Basis.baseChange_apply,Submodule.coe_subtype]⟩
    | inr j => simp [hc j]
  · rintro z ⟨w,rfl⟩
    rw [mem_scalarGraph]
    intro j
    have hj : ∀ v : leftSpace b, b.repr v.val (Sum.inr j) = 0 := by
      intro v
      have hle : leftSpace b ≤ LinearMap.ker (b.coord (Sum.inr j)) := by
        apply Submodule.span_le.mpr
        rintro x ⟨i,rfl⟩
        simp [LinearMap.mem_ker,Basis.repr_self]
      exact hle v.property
    have ht : ∀ w : T ⊗[k] leftSpace b,
        (b.baseChange T).repr (AlgebraTensorModule.lTensor T T (leftSpace b).subtype w)
          (Sum.inr j) = 0 := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy,add_zero]
      | tmul c v => simp [Basis.baseChange_repr_tmul,hj v]
    simpa using ht w

section Adapted
variable [Module.Finite k V]

/-- A complement of the subspace, chosen internally. -/
def complement (W : Submodule k V) : Submodule k V := Classical.choose W.exists_isCompl

theorem complement_isCompl (W : Submodule k V) : IsCompl W (complement W) :=
  Classical.choose_spec W.exists_isCompl

/-- Both finite blocks are bases of subspaces of the same carrier. -/
def adaptedBasis (W : Submodule k V) :
    Basis (Fin (finrank k W) ⊕ Fin (finrank k (complement W))) k V :=
  ((Module.finBasis k W).prod (Module.finBasis k (complement W))).map
    (Submodule.prodEquivOfIsCompl W (complement W) (complement_isCompl W))

theorem adaptedBasis_leftSpace (W : Submodule k V) : leftSpace (adaptedBasis W) = W := by
  classical
  have hb (i : Fin (finrank k W)) :
      adaptedBasis W (Sum.inl i) = ((Module.finBasis k W) i).val := by
    simp [adaptedBasis,Basis.prod_apply,Submodule.coe_prodEquivOfIsCompl']
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    change adaptedBasis W (Sum.inl i) ∈ W
    rw [hb]
    exact Subtype.property _
  · intro x hx
    have he := congrArg W.subtype ((Module.finBasis k W).sum_repr ⟨x,hx⟩)
    simp only [map_sum,map_smul] at he
    change W.subtype ⟨x,hx⟩ ∈ _
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i,hb i⟩

/-- ANY subspace has its chart with exact whole scalar zero fibre. -/
theorem adaptedBasis_scalarGraph_zero (W : Submodule k V) :
    scalarGraph (adaptedBasis W) T 0 =
      LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) := by
  rw [scalarGraph_zero,adaptedBasis_leftSpace]

end Adapted
end LocalDensityMass.SubspaceGraphChart
