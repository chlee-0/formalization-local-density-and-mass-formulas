import LocalDensityMass.Foundations.HopfAlgebras.UnitriangularFirstPrimitive
import LocalDensityMass.Foundations.HopfAlgebras.CoconnectedCoaction

/-! Both-array unitriangular coordinates and their whole height splits.
The quotient ring, group and inverse equations are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u v
namespace LocalDensityMass.Unitriangular
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] {N : ℕ}
local instance inverseUT : GrpObj (object k N) := groupObject k N
variable (f : affine (A := k) R ⟶ object k N) [IsMonHom f]

/-- Both inverse universal arrays retain their reversed coproduct. -/
theorem universal_inverse_comul (i j : Fin N) :
    comultiplication (A := k) R ((universalPoint R f).val.inverse i j) =
      ∑ t : Fin N, (universalPoint R f).val.inverse t j ⊗ₜ[k]
        (universalPoint R f).val.inverse i t := by
  let p : affine (A := k) (R ⊗[k] R) ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeLeft
  let q : affine (A := k) (R ⊗[k] R) ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeRight
  have he : affineMap (comultiplication (A := k) R) = p*q := affineMap_coordinates R (p*q)
  have h := congrArg (fun x : Point k N (R ⊗[k] R) => x.val.inverse i j)
    (show affinePointsMulEquiv k N (R ⊗[k] R) (affineMap (comultiplication (A := k) R) ≫ f) =
        pointMap Algebra.TensorProduct.includeLeft (universalPoint R f) *
          pointMap Algebra.TensorProduct.includeRight (universalPoint R f) from by
      rw [he,MonObj.mul_comp,map_mul,affinePoints_scalar,affinePoints_scalar]
      rfl)
  rw [affinePoints_scalar] at h
  change comultiplication (A := k) R ((universalPoint R f).val.inverse i j) =
    (Matrix.map (universalPoint R f).val.inverse
      (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R) *
      Matrix.map (universalPoint R f).val.inverse
        (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R)) i j at h
  simpa only [Matrix.mul_apply,Matrix.map_apply,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one] using h
end LocalDensityMass.Unitriangular

namespace LocalDensityMass.WeightedCoordinateWords
variable {k R : Type u} {J : Type v} [Field k] [CommRing R] [Algebra k R]
  (x : J → R) (w : J → ℕ)

/-- Products of the generator family. -/
def value (l : List J) : R := (l.map x).prod

/-- The sum of the positive generator heights. -/
def weight (l : List J) : ℕ := (l.map w).sum

/-- The increasing weighted monomial subspace in the same ring. -/
def level (n : ℕ) : Submodule k R :=
  Submodule.span k {r | ∃ l : List J, weight w l ≤ n ∧ value x l = r}

theorem level_mono : Monotone (level (k := k) x w) := by
  intro m n hmn
  apply Submodule.span_mono
  rintro r ⟨l,hl,hr⟩
  exact ⟨l,hl.trans hmn,hr⟩

theorem one_mem_level : (1 : R) ∈ level (k := k) x w 0 :=
  Submodule.subset_span ⟨[],by simp [weight],by simp [value]⟩

theorem generator_mem_level (i : J) : x i ∈ level (k := k) x w (w i) :=
  Submodule.subset_span ⟨[i],by simp [weight],by simp [value]⟩

theorem level_mul (m n : ℕ) (a b : R)
    (ha : a ∈ level (k := k) x w m) (hb : b ∈ level (k := k) x w n) :
    a*b ∈ level (k := k) x w (m+n) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,hl,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨t,ht,rfl⟩ := hb
      exact Submodule.subset_span ⟨l++t,by simpa [weight] using Nat.add_le_add hl ht,by simp [value]⟩
    | zero => simpa only [mul_zero] using (level (k := k) x w (m+n)).zero_mem
    | add b c hb hc ihb ihc => simpa only [mul_add] using (level (k := k) x w (m+n)).add_mem ihb ihc
    | smul r b hb ih => simpa only [mul_smul_comm] using (level (k := k) x w (m+n)).smul_mem r ih
  | zero => simpa only [zero_mul] using (level (k := k) x w (m+n)).zero_mem
  | add a c ha hc iha ihc => simpa only [add_mul] using (level (k := k) x w (m+n)).add_mem iha ihc
  | smul r a ha ih => simpa only [smul_mul_assoc] using (level (k := k) x w (m+n)).smul_mem r ih

theorem weight_zero_iff_nil (hw : ∀ i, 0 < w i) (l : List J) :
    weight w l = 0 ↔ l=[] := by
  cases l with
  | nil => simp [weight]
  | cons i l =>
    have hi := hw i
    simp only [weight,List.map_cons,List.sum_cons,List.cons_ne_nil,iff_false]
    omega

theorem level_zero (hw : ∀ i, 0 < w i) : level (k := k) x w 0 = Submodule.span k {(1 : R)} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro r ⟨l,hl,rfl⟩
    have hz : weight w l = 0 := by omega
    have he : l=[] := (weight_zero_iff_nil w hw l).mp hz
    subst l
    exact Submodule.subset_span (by simp [value])
  · apply Submodule.span_le.mpr
    rintro r hr
    have he : r=1 := Set.mem_singleton_iff.mp hr
    subst r
    exact one_mem_level x w

theorem level_exhaustive (hx : Algebra.adjoin k (Set.range x) = ⊤) (r : R) :
    ∃ n, r ∈ level (k := k) x w n := by
  have hr : r ∈ Algebra.adjoin k (Set.range x) := by rw [hx]; trivial
  induction hr using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨i,rfl⟩ := ha; exact ⟨w i,generator_mem_level x w i⟩
  | algebraMap a =>
    refine ⟨0,?_⟩
    simpa only [Algebra.smul_def,mul_one] using (level (k := k) x w 0).smul_mem a (one_mem_level x w)
  | add a b ha hb iha ihb =>
    obtain ⟨m,hm⟩ := iha
    obtain ⟨n,hn⟩ := ihb
    exact ⟨max m n,(level (k := k) x w _).add_mem
      (level_mono x w (le_max_left m n) hm) (level_mono x w (le_max_right m n) hn)⟩
  | mul a b ha hb iha ihb =>
    obtain ⟨m,hm⟩ := iha
    obtain ⟨n,hn⟩ := ihb
    exact ⟨m+n,level_mul x w m n a b hm hn⟩

open CoconnectedFiltration

theorem cut_mono : Monotone (coproductCut (level (k := k) x w)) := by
  intro m n hmn
  apply iSup_le
  intro i
  apply le_trans ?_ (le_iSup _ (⟨i.val,by omega⟩ : Fin (n+1)))
  apply Submodule.span_mono
  rintro z ⟨a,ha,b,hb,rfl⟩
  refine ⟨a,ha,b,?_,rfl⟩
  change b ∈ level x w (n-i.val)
  exact level_mono x w (Nat.sub_le_sub_right hmn _) hb

theorem cut_mul (m n : ℕ) (a b : R ⊗[k] R)
    (ha : a ∈ coproductCut (level x w) m) (hb : b ∈ coproductCut (level x w) n) :
    a*b ∈ coproductCut (level x w) (m+n) := by
  apply (Submodule.mul_le.mp ?_) a ha b hb
  dsimp only [coproductCut]
  rw [Submodule.iSup_mul]
  apply iSup_le
  intro i
  rw [Submodule.mul_iSup]
  apply iSup_le
  intro j
  change tensorSpan (level x w i.val) (level x w (m-i.val)) *
    tensorSpan (level x w j.val) (level x w (n-j.val)) ≤ _
  rw [tensorSpan,tensorSpan,Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro z ⟨a,⟨v,hv,t,ht,rfl⟩,b,⟨y,hy,q,hq,rfl⟩,rfl⟩
  change (v ⊗ₜ[k] t)*(y ⊗ₜ[k] q) ∈ _
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  apply Submodule.mem_iSup_of_mem (⟨i.val+j.val,by omega⟩ : Fin (m+n+1))
  apply Submodule.subset_span
  refine ⟨v*y,level_mul x w _ _ v y hv hy,t*q,?_,rfl⟩
  have h := level_mul x w _ _ t q ht hq
  have he : m-i.val+(n-j.val)=m+n-(i.val+j.val) := by omega
  simpa only [he] using h

theorem cut_one : (1 : R ⊗[k] R) ∈ coproductCut (level x w) 0 := by
  change (1 : R ⊗[k] R) ∈ ⨆ i : Fin 1, tensorSpan (level x w i.val) (level x w (0-i.val))
  apply Submodule.mem_iSup_of_mem (0 : Fin 1)
  exact Submodule.subset_span ⟨1,one_mem_level x w,1,one_mem_level x w,rfl⟩

theorem word_coproduct (δ : R →ₐ[k] R ⊗[k] R)
    (hδ : ∀ i, δ (x i) ∈ coproductCut (level x w) (w i)) (l : List J) :
    δ (value x l) ∈ coproductCut (level x w) (weight w l) := by
  induction l with
  | nil => simpa only [value,weight,List.map_nil,List.prod_nil,List.sum_nil,map_one] using cut_one x w
  | cons i l ih =>
    simpa only [value,weight,List.map_cons,List.prod_cons,List.sum_cons,map_mul] using
      cut_mul x w (w i) (weight w l) (δ (x i)) (δ (value x l)) (hδ i) ih

/-- Generator coproduct bounds extend to the entire monomial filtration. -/
theorem level_coproduct (δ : R →ₐ[k] R ⊗[k] R)
    (hδ : ∀ i, δ (x i) ∈ coproductCut (level x w) (w i))
    (n : ℕ) (r : R) (hr : r ∈ level (k := k) x w n) :
    δ r ∈ coproductCut (level x w) n := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨l,hl,rfl⟩ := hr
    exact cut_mono x w hl (word_coproduct x w δ hδ l)
  | zero => simpa only [map_zero] using (coproductCut (level x w) n).zero_mem
  | add r t hr ht ihr iht => simpa only [map_add] using (coproductCut (level x w) n).add_mem ihr iht
  | smul a r hr ih => simpa only [map_smul] using (coproductCut (level x w) n).smul_mem a ih

end LocalDensityMass.WeightedCoordinateWords

namespace LocalDensityMass.UnitriangularWeighted
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [CommRing k] (N : ℕ)

/-- The image of each forward or inverse polynomial coordinate. -/
def coordinate (e : NaiveOrthogonal.Variable N) : Unitriangular.Ring k N :=
  Unitriangular.quotient k N (Unitriangular.coefficient k N e)

/-- The quotient point contains both complete inverse arrays. -/
def universal : Unitriangular.Point k N (Unitriangular.Ring k N) :=
  Unitriangular.represented (AlgHom.id k (Unitriangular.Ring k N))

theorem universal_forward (i j : Fin N) :
    (universal k N).val.matrix i j = coordinate k N (false,i,j) := rfl

theorem universal_inverse (i j : Fin N) :
    (universal k N).val.inverse i j = coordinate k N (true,i,j) := rfl

/-- Every diagonal/below entry of both arrays is its scalar constant. -/
theorem coordinate_below (b : Bool) (i j : Fin N) (hji : j ≤ i) :
    coordinate k N (b,i,j) = if i=j then 1 else 0 := by
  cases b
  · simpa only [universal_forward,Matrix.one_apply] using (universal k N).property.1 i j hji
  · simpa only [universal_inverse,Matrix.one_apply] using (universal k N).property.2 i j hji

/-- Polynomial evaluation is the composite of the TWO quotient maps. -/
theorem evaluation_eq : MvPolynomial.aeval (coordinate k N) =
    (Unitriangular.quotient k N).comp
      (Ideal.Quotient.mkₐ k (Ideal.span (Set.range
        (NaiveOrthogonal.equations (0 : Matrix (Fin N) (Fin N) k))))) := by
  apply MvPolynomial.algHom_ext
  intro e
  simp only [MvPolynomial.aeval_X,AlgHom.comp_apply,coordinate,Unitriangular.coefficient]
  rfl

theorem evaluation_surjective : Function.Surjective (MvPolynomial.aeval (R := k) (coordinate k N)) := by
  rw [evaluation_eq]
  intro y
  obtain ⟨x,rfl⟩ := (Ideal.Quotient.mk_surjective (I := Unitriangular.ideal k N)) y
  obtain ⟨p,rfl⟩ := (Ideal.Quotient.mk_surjective (I := Ideal.span (Set.range (NaiveOrthogonal.equations (0 : Matrix (Fin N) (Fin N) k))))) x
  exact ⟨p,rfl⟩

theorem coordinate_adjoin : Algebra.adjoin k (Set.range (coordinate k N)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval k (coordinate k N)]
  exact (AlgHom.range_eq_top _).mpr (evaluation_surjective k N)

/-- Both strict-upper coordinate families. No forward-only replacement is made. -/
def StrictIndex (N : ℕ) := {e : NaiveOrthogonal.Variable N // e.2.1 < e.2.2}

def generator (e : StrictIndex N) : Unitriangular.Ring k N := coordinate k N e.val

/-- The two strict-upper families generate the entire base ring. -/
theorem generator_adjoin : Algebra.adjoin k (Set.range (generator k N)) = ⊤ := by
  apply top_unique
  rw [← coordinate_adjoin k N]
  apply Algebra.adjoin_le
  rintro _ ⟨e,rfl⟩
  by_cases h : e.2.1 < e.2.2
  · exact Algebra.subset_adjoin ⟨⟨e,h⟩,rfl⟩
  · have hji : e.2.2 ≤ e.2.1 := le_of_not_gt h
    rw [coordinate_below k N e.1 e.2.1 e.2.2 hji]
    split_ifs
    · exact (Algebra.adjoin k (Set.range (generator k N))).one_mem
    · exact (Algebra.adjoin k (Set.range (generator k N))).zero_mem

/-- Positive literal matrix height, independent of the forward/inverse flag. -/
def height (e : StrictIndex N) : ℕ := e.val.2.2.val - e.val.2.1.val

theorem height_pos (e : StrictIndex N) : 0 < height N e := by
  have h := e.property
  change e.val.2.1.val < e.val.2.2.val at h
  dsimp only [height]
  omega

theorem height_split (b : Bool) (i t j : Fin N) (hit : i<t) (htj : t<j) :
    height N (⟨(b,i,t),hit⟩ : StrictIndex N) + height N (⟨(b,t,j),htj⟩ : StrictIndex N) =
      height N (⟨(b,i,j),lt_trans hit htj⟩ : StrictIndex N) := by
  dsimp only [height]
  have hi : i.val<t.val := hit
  have ht : t.val<j.val := htj
  omega

local instance weightedUT : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

theorem scheme_universal :
    Unitriangular.universalPoint (Unitriangular.Ring k N) (𝟙 (Unitriangular.object k N)) = universal k N := by
  change Unitriangular.represented (coordinates (Unitriangular.Ring k N) (𝟙 _)) = _
  rw [AffineGroupCoalgebra.coordinates_id]
  rfl

/-- The whole forward-array coproduct, including all constants. -/
theorem coordinate_comul_forward (i j : Fin N) :
    comultiplication (A := k) (Unitriangular.Ring k N) (coordinate k N (false,i,j)) =
      ∑ t : Fin N, coordinate k N (false,i,t) ⊗ₜ[k] coordinate k N (false,t,j) := by
  have h := Unitriangular.universal_comul (Unitriangular.Ring k N) (𝟙 (Unitriangular.object k N)) i j
  simpa only [scheme_universal,universal_forward] using h

/-- The whole inverse-array coproduct has the REVERSED multiplication order. -/
theorem coordinate_comul_inverse (i j : Fin N) :
    comultiplication (A := k) (Unitriangular.Ring k N) (coordinate k N (true,i,j)) =
      ∑ t : Fin N, coordinate k N (true,t,j) ⊗ₜ[k] coordinate k N (true,i,t) := by
  have h := Unitriangular.universal_inverse_comul (Unitriangular.Ring k N) (𝟙 (Unitriangular.object k N)) i j
  simpa only [scheme_universal,universal_inverse] using h

section Filtration
variable {K : Type u} [Field K]

/-- Weighted monomial filtration on the entire two-array ring. -/
def filtration (N : ℕ) : ℕ → Submodule K (Unitriangular.Ring K N) :=
  WeightedCoordinateWords.level (generator K N) (height N)

theorem filtration_mono : Monotone (filtration (K := K) N) :=
  WeightedCoordinateWords.level_mono _ _

theorem filtration_zero : filtration (K := K) N 0 = Submodule.span K {(1 : Unitriangular.Ring K N)} :=
  WeightedCoordinateWords.level_zero _ _ (height_pos N)

theorem filtration_exhaustive (r : Unitriangular.Ring K N) : ∃ n, r ∈ filtration N n :=
  WeightedCoordinateWords.level_exhaustive _ _ (generator_adjoin K N) r

theorem generator_mem_filtration (e : StrictIndex N) : generator K N e ∈ filtration N (height N e) :=
  WeightedCoordinateWords.generator_mem_level _ _ e

theorem coordinate_mem_filtration (b : Bool) (i j : Fin N) :
    coordinate K N (b,i,j) ∈ filtration N (j.val-i.val) := by
  by_cases hij : i < j
  · exact generator_mem_filtration N ⟨(b,i,j),hij⟩
  · rw [coordinate_below K N b i j (le_of_not_gt hij)]
    have hd : j.val-i.val=0 := by have h : j.val ≤ i.val := le_of_not_gt hij; omega
    rw [hd]
    split_ifs
    · exact WeightedCoordinateWords.one_mem_level _ _
    · exact (filtration N 0).zero_mem

/-- The tensor summand, with reversed order for the inverse array. -/
def arrayTensor (b : Bool) (i t j : Fin N) : Unitriangular.Ring K N ⊗[K] Unitriangular.Ring K N :=
  if b then coordinate K N (true,t,j) ⊗ₜ[K] coordinate K N (true,i,t)
  else coordinate K N (false,i,t) ⊗ₜ[K] coordinate K N (false,t,j)

/-- Every matrix product summand has the exact total height bound. -/
theorem arrayTensor_mem_cut (b : Bool) (i t j : Fin N) (hij : i ≤ j) :
    arrayTensor (K := K) N b i t j ∈ CoconnectedFiltration.coproductCut (filtration N) (j.val-i.val) := by
  by_cases hti : t < i
  · have hz (b : Bool) : coordinate K N (b,i,t)=0 := by
      rw [coordinate_below K N b i t (le_of_lt hti),if_neg (ne_of_gt hti)]
    cases b <;> simpa only [arrayTensor,Bool.false_eq_true,ite_false,ite_true,hz,
      TensorProduct.zero_tmul,TensorProduct.tmul_zero] using
      (CoconnectedFiltration.coproductCut (filtration (K := K) N) (j.val-i.val)).zero_mem
  by_cases hjt : j < t
  · have hz (b : Bool) : coordinate K N (b,t,j)=0 := by
      rw [coordinate_below K N b t j (le_of_lt hjt),if_neg (ne_of_gt hjt)]
    cases b <;> simpa only [arrayTensor,Bool.false_eq_true,ite_false,ite_true,hz,
      TensorProduct.zero_tmul,TensorProduct.tmul_zero] using
      (CoconnectedFiltration.coproductCut (filtration (K := K) N) (j.val-i.val)).zero_mem
  have hit : i.val ≤ t.val := le_of_not_gt hti
  have htj : t.val ≤ j.val := le_of_not_gt hjt
  have hij' : i.val ≤ j.val := hij
  cases b
  · change coordinate K N (false,i,t) ⊗ₜ[K] coordinate K N (false,t,j) ∈
      ⨆ a : Fin (j.val-i.val+1), CoconnectedFiltration.tensorSpan
        (filtration N a.val) (filtration N (j.val-i.val-a.val))
    apply Submodule.mem_iSup_of_mem (⟨t.val-i.val,by omega⟩ : Fin (j.val-i.val+1))
    apply Submodule.subset_span
    refine ⟨_,coordinate_mem_filtration N false i t,_,?_,rfl⟩
    have he : j.val-i.val-(t.val-i.val)=j.val-t.val := by omega
    simpa only [he] using coordinate_mem_filtration N false t j
  · change coordinate K N (true,t,j) ⊗ₜ[K] coordinate K N (true,i,t) ∈
      ⨆ a : Fin (j.val-i.val+1), CoconnectedFiltration.tensorSpan
        (filtration N a.val) (filtration N (j.val-i.val-a.val))
    apply Submodule.mem_iSup_of_mem (⟨j.val-t.val,by omega⟩ : Fin (j.val-i.val+1))
    apply Submodule.subset_span
    refine ⟨_,coordinate_mem_filtration N true t j,_,?_,rfl⟩
    have he : j.val-i.val-(j.val-t.val)=t.val-i.val := by omega
    simpa only [he] using coordinate_mem_filtration N true i t

theorem generator_coproduct_bound (e : StrictIndex N) :
    comultiplication (A := K) (Unitriangular.Ring K N) (generator K N e) ∈
      CoconnectedFiltration.coproductCut (filtration N) (height N e) := by
  rcases e with ⟨⟨b,i,j⟩,hij⟩
  change comultiplication (A := K) (Unitriangular.Ring K N) (coordinate K N (b,i,j)) ∈
    CoconnectedFiltration.coproductCut (filtration N) (j.val-i.val)
  have hs : (∑ t : Fin N, arrayTensor (K := K) N b i t j) ∈
      CoconnectedFiltration.coproductCut (filtration N) (j.val-i.val) :=
    Submodule.sum_mem _ (fun t _ => arrayTensor_mem_cut N b i t j hij.le)
  cases b
  · rw [coordinate_comul_forward]
    exact hs
  · rw [coordinate_comul_inverse]
    exact hs

/-- The entire standard coproduct cut on the same quotient ring. -/
theorem filtration_coproduct (n : ℕ) (r : Unitriangular.Ring K N) (hr : r ∈ filtration N n) :
    comultiplication (A := K) (Unitriangular.Ring K N) r ∈
      CoconnectedFiltration.coproductCut (filtration N) n :=
  WeightedCoordinateWords.level_coproduct _ _ (comultiplication (A := K) (Unitriangular.Ring K N))
    (generator_coproduct_bound N) n r hr

local instance weightedUTAffine : IsAffine (Unitriangular.object K N).left := inferInstanceAs (IsAffine (Spec _))

/-- The two-array UT group is universally unipotent over ANY field. -/
theorem unipotent : SchemeLinear.IsUnipotent (Unitriangular.object K N) :=
  SchemeLinear.unipotent_of_coconnected_filtration (Unitriangular.Ring K N)
    (filtration N) (filtration_zero N) (filtration_mono N) (filtration_exhaustive N) (filtration_coproduct N)

/-- Whole closed UT group factors give unipotence, including nonreduced sources. -/
theorem unipotent_closed_factor
    (G : Over (NaiveOrthogonal.Base (A := K))) [GrpObj G] [IsAffine G.left]
    (j : G ⟶ Unitriangular.object K N) [IsMonHom j] [IsClosedImmersion j.left] : SchemeLinear.IsUnipotent G :=
  SchemeLinear.unipotent_closed_factor_of_coconnected_filtration (Unitriangular.Ring K N) G
    (filtration N) (filtration_zero N) (filtration_mono N) (filtration_exhaustive N) (filtration_coproduct N) j

end Filtration

end LocalDensityMass.UnitriangularWeighted
