import LocalDensityMass.Geometry.Components.ReflectionAndDickson.IntegralReflection
import Mathlib.RingTheory.AdjoinRoot

/-! The lattice algebra in lem:auxiliary-plane-twist. The component-model and descent arguments are separate obligations. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Matrix Classical BigOperators
open Polynomial
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ)
local notation "π" => D.uniformizer

private def twistIndex : (Fin n ⊕ (Fin 2 × Fin k)) ≃ Fin (n+2*k) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

/-- The integral coordinates, with the two coordinates of each plane grouped. -/
def twistCoordinates : ((Fin n → A) × (Fin k → Fin 2 → A)) ≃ₗ[A]
    (Fin (n+2*k) → A) where
  toFun x a := Sum.elim x.1 (fun p => x.2 p.2 p.1) (twistIndex.symm a)
  invFun y := (fun a => y (twistIndex (Sum.inl a)),
    fun j a => y (twistIndex (Sum.inr (a,j))))
  left_inv x := by
    apply Prod.ext
    · funext a; simp [twistIndex]
    · funext j a; simp [twistIndex]
  right_inv y := by
    funext a
    change Sum.elim (fun i => y (twistIndex (Sum.inl i)))
      (fun p => y (twistIndex (Sum.inr p))) (twistIndex.symm a) = y a
    have he := twistIndex.apply_symm_apply a
    generalize hz : twistIndex.symm a = z at he ⊢
    rw [← he]
    cases z <;> rfl
  map_add' x y := by
    funext a
    rcases h : twistIndex.symm a with a|a <;> simp [h]
  map_smul' a x := by
    funext b
    rcases h : twistIndex.symm b with b|b <;> simp [h]

/-- The dyadic discriminant is a unit in the local ring. -/
theorem twistDelta_isUnit (D : DyadicBase A κ) (τ : A) : IsUnit (1+4*τ) := by
  have hnu : -4*τ ∈ nonunits A := by
    change ¬ IsUnit (-4*τ)
    intro hu
    have hm := hu.map D.reduction
    have hz : D.reduction (-4*τ) = 0 := by
      have htwo : (2 : κ) = 0 := CharP.cast_eq_zero κ 2
      have hfour : (4 : κ) = 0 := by linear_combination 2*htwo
      simp only [map_neg,map_mul,map_ofNat,hfour,zero_mul,neg_zero]
    rw [hz] at hm
    exact not_isUnit_zero hm
  convert IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-4*τ) hnu using 1 <;> ring

private def twistPlaneGram (s : ℕ) (τ : A) : Matrix (Fin 2) (Fin 2) A :=
  π^s • !![2*τ,1+2*τ;1+2*τ,2*τ]

private def twistGram (τ : A) : Matrix (Fin (n+2*k)) (Fin (n+2*k)) A :=
  (Matrix.fromBlocks L.gram 0 0
    (Matrix.blockDiagonal fun j => twistPlaneGram D (t j) τ)).reindex twistIndex twistIndex

private theorem twistGram_symm (τ : A) : (twistGram D L t τ).IsSymm := by
  apply Matrix.IsSymm.reindex
  apply Matrix.IsSymm.fromBlocks L.gram_symmetric (by simp)
  ext a b
  by_cases hab : a.2=b.2
  · rcases a with ⟨a,j⟩
    rcases b with ⟨b,l⟩
    dsimp at hab
    subst l
    fin_cases a <;> fin_cases b <;> simp [Matrix.transpose_apply,twistPlaneGram]
  · simp [Matrix.transpose_apply,Matrix.blockDiagonal_apply,hab,Ne.symm hab]

private theorem twistGram_det (τ : A) : (twistGram D L t τ).det ≠ 0 := by
  have hL : L.gram.det ≠ 0 := by
    intro hz
    apply L.generic_det_ne_zero
    change ((algebraMap A F).mapMatrix L.gram).det = 0
    rw [← RingHom.map_det,hz,map_zero]
  rw [twistGram,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_blockDiagonal]
  apply mul_ne_zero hL
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hd : (twistPlaneGram D (t j) τ).det = -(1+4*τ)*π^(2*t j) := by
    simp [twistPlaneGram,Matrix.det_fin_two,pow_mul,smul_eq_mul] <;> ring
  rw [hd]
  exact mul_ne_zero (neg_ne_zero.mpr (twistDelta_isUnit D τ).ne_zero)
    (pow_ne_zero _ D.uniformizer_irreducible.ne_zero)

private def twistLattice (τ : A) : BasedLattice A F (n+2*k) where
  rank_pos := by have := L.rank_pos; omega
  gram := twistGram D L t τ
  gram_symmetric := twistGram_symm D L t τ
  generic_det_ne_zero := by
    change ((algebraMap A F).mapMatrix (twistGram D L t τ)).det ≠ 0
    rw [← RingHom.map_det]
    intro hz
    exact twistGram_det D L t τ ((IsFractionRing.injective A F) (by simpa using hz))

/-- L perpendicular the finite family of hyperbolic planes. -/
def multiHyperbolicSum : BasedLattice A F (n+2*k) := twistLattice D L t 0

/-- L perpendicular the binary twists with parameter τ. -/
def multiTwistedSum (τ : A) : BasedLattice A F (n+2*k) := twistLattice D L t τ

private theorem twist_pairing (τ : A)
    (x y : (Fin n → A) × (Fin k → Fin 2 → A)) :
    (twistLattice D L t τ).h (twistCoordinates (A := A) x) (twistCoordinates y) =
      L.h x.1 y.1+∑ j, π^(t j)*(x.2 j 0*y.2 j 1+x.2 j 1*y.2 j 0+
        2*τ*(x.2 j 0+x.2 j 1)*(y.2 j 0+y.2 j 1)) := by
  rw [h,Matrix.toBilin'_apply]
  have he : (∑ a, ∑ b, twistCoordinates x a * twistGram D L t τ a b *
      twistCoordinates y b) =
      ∑ a : Fin n ⊕ (Fin 2 × Fin k), ∑ b : Fin n ⊕ (Fin 2 × Fin k),
        Sum.elim x.1 (fun p => x.2 p.2 p.1) a *
        Matrix.fromBlocks L.gram 0 0
          (Matrix.blockDiagonal fun j => twistPlaneGram D (t j) τ) a b *
        Sum.elim y.1 (fun p => y.2 p.2 p.1) b := by
    apply Fintype.sum_equiv twistIndex.symm
    intro a
    apply Fintype.sum_equiv twistIndex.symm
    intro b
    rfl
  change (∑ a, ∑ b, twistCoordinates x a * twistGram D L t τ a b *
    twistCoordinates y b) = _
  rw [he]
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,Matrix.fromBlocks,
    Matrix.blockDiagonal_apply,Fin.sum_univ_two,twistPlaneGram,
    Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,h,Matrix.toBilin'_apply]
  simp only [← Finset.sum_add_distrib]
  first | apply congrArg (fun z => L.h x.1 y.1+z) | skip
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- H, with off-diagonal coefficient π^(t j), on the entire finite sum. -/
theorem multiHyperbolicSum_pairing (x y : (Fin n → A) × (Fin k → Fin 2 → A)) :
    (multiHyperbolicSum D L t).h (twistCoordinates x) (twistCoordinates y) =
      L.h x.1 y.1+∑ j, π^(t j)*(x.2 j 0*y.2 j 1+x.2 j 1*y.2 j 0) := by
  simpa [multiHyperbolicSum] using twist_pairing D L t 0 x y

/-- The twisted Gram gives the author's pairing formula. -/
theorem multiTwistedSum_pairing (τ : A)
    (x y : (Fin n → A) × (Fin k → Fin 2 → A)) :
    (multiTwistedSum D L t τ).h (twistCoordinates x) (twistCoordinates y) =
      L.h x.1 y.1+∑ j, π^(t j)*(x.2 j 0*y.2 j 1+x.2 j 1*y.2 j 0+
        2*τ*(x.2 j 0+x.2 j 1)*(y.2 j 0+y.2 j 1)) :=
  twist_pairing D L t τ x y

/-- D_j is zero away from plane j, and (a,b) ↦ (a+b,a+b) on that plane. -/
def twistOperator (D : DyadicBase A κ) (L : BasedLattice A F n)
    (t : Fin k → ℕ) (j : Fin k) : Module.End A (Fin (n+2*k) → A) where
  toFun x := twistCoordinates (0,fun l _ => if l=j then
    (twistCoordinates.symm x).2 j 0+(twistCoordinates.symm x).2 j 1 else 0)
  map_add' x y := by
    apply twistCoordinates.symm.injective
    simp only [map_add,LinearEquiv.symm_apply_apply]
    apply Prod.ext
    · simp
    · funext l a
      by_cases h : l=j <;> simp [h] <;> ring
  map_smul' a x := by
    apply twistCoordinates.symm.injective
    simp only [map_smul,LinearEquiv.symm_apply_apply]
    apply Prod.ext
    · simp
    · funext l b
      by_cases h : l=j <;> simp [h,mul_add]

/-- The finite sum of the plane operators. -/
def twistOperatorSum : Module.End A (Fin (n+2*k) → A) := ∑ j, twistOperator D L t j

private theorem operator_coordinates (j : Fin k)
    (x : (Fin n → A) × (Fin k → Fin 2 → A)) :
    twistOperator D L t j (twistCoordinates x) =
      twistCoordinates (0,fun l _ => if l=j then x.2 j 0+x.2 j 1 else 0) := by
  simp [twistOperator]

private theorem sum_coordinates (x : (Fin n → A) × (Fin k → Fin 2 → A)) :
    twistOperatorSum D L t (twistCoordinates x) =
      twistCoordinates (0,fun j _ => x.2 j 0+x.2 j 1) := by
  apply twistCoordinates.symm.injective
  simp only [twistOperatorSum,LinearMap.sum_apply,map_sum,operator_coordinates,
    LinearEquiv.symm_apply_apply]
  apply Prod.ext
  · simp [Prod.fst_sum]
  · funext j a
    simp [Prod.snd_sum,Finset.sum_apply]

/-- Self-adjointness uses the hyperbolic pairing. -/
theorem twistOperator_selfAdjoint (j : Fin k) (x y : Fin (n+2*k) → A) :
    (multiHyperbolicSum D L t).h (twistOperator D L t j x) y =
      (multiHyperbolicSum D L t).h x (twistOperator D L t j y) := by
  obtain ⟨x,rfl⟩ := twistCoordinates.surjective x
  obtain ⟨y,rfl⟩ := twistCoordinates.surjective y
  rw [operator_coordinates,operator_coordinates,
    multiHyperbolicSum_pairing,multiHyperbolicSum_pairing]
  simp only [map_zero,LinearMap.zero_apply,zero_add]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases h : l=j
  · subst l; simp only [if_true,if_pos rfl] <;> ring
  · simp [h]

/-- The plane operator satisfies D_j²=2D_j over A. -/
theorem twistOperator_sq (j : Fin k) :
    (twistOperator D L t j).comp (twistOperator D L t j) = (2 : A) • twistOperator D L t j := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := twistCoordinates.surjective x
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,operator_coordinates]
  rw [← map_smul]
  congr 1
  apply Prod.ext
  · simp
  · funext l a
    by_cases h : l=j <;> simp [h] <;> ring

/-- Distinct operators have disjoint plane support. -/
theorem twistOperator_mul_ne (i j : Fin k) (hij : i ≠ j) :
    (twistOperator D L t i).comp (twistOperator D L t j) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := twistCoordinates.surjective x
  simp [LinearMap.comp_apply,operator_coordinates,hij,Ne.symm hij] <;> rfl

/-- The whole finite sum has the same quadratic relation. -/
theorem twistOperatorSum_sq :
    (twistOperatorSum D L t).comp (twistOperatorSum D L t) =
      (2 : A) • twistOperatorSum D L t := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := twistCoordinates.surjective x
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,sum_coordinates]
  rw [← map_smul]
  congr 1
  apply Prod.ext
  · simp
  · funext j a; simp; ring

/-- The finite sum is self-adjoint for the same form. -/
theorem twistOperatorSum_selfAdjoint (x y : Fin (n+2*k) → A) :
    (multiHyperbolicSum D L t).h (twistOperatorSum D L t x) y =
      (multiHyperbolicSum D L t).h x (twistOperatorSum D L t y) := by
  simp only [twistOperatorSum,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact twistOperator_selfAdjoint D L t j x y

private def planeVector (j : Fin k) : Fin (n+2*k) → A :=
  twistCoordinates (0,fun l _ => if l=j then 1 else 0)

private theorem planeVector_pairing (j : Fin k) (x : Fin (n+2*k) → A) :
    (multiHyperbolicSum D L t).h (planeVector (A := A) j) x =
      π^(t j)*((twistCoordinates.symm x).2 j 0+(twistCoordinates.symm x).2 j 1) := by
  obtain ⟨x,rfl⟩ := twistCoordinates.surjective x
  simp [planeVector,multiHyperbolicSum_pairing,mul_add,Finset.sum_add_distrib] <;> ring

private theorem planeVector_norm (j : Fin k) :
    (multiHyperbolicSum D L t).Q (planeVector (A := A) j) = 2*π^(t j) := by
  change (multiHyperbolicSum D L t).h _ _ = _
  rw [planeVector_pairing]
  simp [planeVector] <;> ring

/-- The vector u_j+v_j lies in the B_(t j). -/
def twistVector (j : Fin k) : (multiHyperbolicSum D L t).normLattice π (t j) :=
  ⟨planeVector j,by
    constructor
    · intro x
      exact ⟨(twistCoordinates.symm x).2 j 0+(twistCoordinates.symm x).2 j 1,
        planeVector_pairing D L t j x⟩
    · simpa only [planeVector_norm] using (dvd_refl (2*π^(t j)))⟩

/-- Its normalized quadratic value is exactly one. -/
theorem twistVector_integralQValue (j : Fin k) :
    (multiHyperbolicSum D L t).integralQValue π (t j) (twistVector D L t j) = 1 := by
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0)
    (pow_ne_zero _ D.uniformizer_irreducible.ne_zero))
  rw [(multiHyperbolicSum D L t).integralQValue_spec]
  change (multiHyperbolicSum D L t).Q (planeVector j) = _
  rw [planeVector_norm,mul_one]

private theorem twistVector_unit (j : Fin k) :
    IsUnit ((multiHyperbolicSum D L t).integralQValue π (t j) (twistVector D L t j)) := by
  rw [twistVector_integralQValue]
  exact isUnit_one

/-- The integral reflection, with its norm-unit proof supplied internally. -/
theorem integralReflection_twistVector (j : Fin k) :
    ((multiHyperbolicSum D L t).integralReflection π (t j)
      D.uniformizer_irreducible.ne_zero (twistVector D L t j)
      (twistVector_unit D L t j)).toLinearEquiv.toLinearMap =
      LinearMap.id-twistOperator D L t j := by
  apply LinearMap.ext
  intro x
  have hc : (multiHyperbolicSum D L t).reflectionCoefficient π (t j)
      D.uniformizer_irreducible.ne_zero (twistVector D L t j)
      (twistVector_unit D L t j) x =
        (twistCoordinates.symm x).2 j 0+(twistCoordinates.symm x).2 j 1 := by
    apply mul_left_cancel₀ (pow_ne_zero (t j) D.uniformizer_irreducible.ne_zero)
    have hs := (multiHyperbolicSum D L t).reflectionCoefficient_spec π (t j)
      D.uniformizer_irreducible.ne_zero (twistVector D L t j)
      (twistVector_unit D L t j) x
    rw [twistVector_integralQValue,mul_one] at hs
    exact hs.trans (planeVector_pairing D L t j x)
  change x-((multiHyperbolicSum D L t).reflectionCoefficient π (t j)
    D.uniformizer_irreducible.ne_zero (twistVector D L t j)
    (twistVector_unit D L t j) x) • (planeVector (A := A) (n := n) (k := k) j) =
      x-twistOperator D L t j x
  rw [hc]
  congr 1
  apply (twistCoordinates (A := A) (n := n) (k := k)).symm.injective
  simp only [map_smul,LinearEquiv.symm_apply_apply]
  apply Prod.ext
  · simp [planeVector,twistOperator]
  · funext l a
    by_cases h : l=j <;> simp [planeVector,twistOperator,h]

private def involutionMap : Module.End A (Fin (n+2*k) → A) :=
  LinearMap.id-twistOperatorSum D L t

private theorem involutionMap_coordinates
    (x : (Fin n → A) × (Fin k → Fin 2 → A)) :
    involutionMap D L t (twistCoordinates x) =
      twistCoordinates (x.1,fun j a => x.2 j a-(x.2 j 0+x.2 j 1)) := by
  rw [involutionMap,LinearMap.sub_apply,LinearMap.id_apply,sum_coordinates,← map_sub]
  congr 1
  apply Prod.ext
  · simp
  · rfl

private theorem involutionMap_involutive : Function.Involutive (involutionMap D L t) := by
  intro x
  obtain ⟨x,rfl⟩ := twistCoordinates.surjective x
  rw [involutionMap_coordinates,involutionMap_coordinates]
  apply congrArg twistCoordinates
  apply Prod.ext
  · rfl
  · funext j a
    fin_cases a <;> simp <;> ring

private theorem involutionMap_pairing (x y : Fin (n+2*k) → A) :
    (multiHyperbolicSum D L t).h (involutionMap D L t x) (involutionMap D L t y) =
      (multiHyperbolicSum D L t).h x y := by
  obtain ⟨x,rfl⟩ := twistCoordinates.surjective x
  obtain ⟨y,rfl⟩ := twistCoordinates.surjective y
  rw [involutionMap_coordinates,involutionMap_coordinates,
    multiHyperbolicSum_pairing,multiHyperbolicSum_pairing]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The author's integral involution R=I-D, on the same lattice. -/
def twistInvolution : (multiHyperbolicSum D L t).IntegralIsometry (multiHyperbolicSum D L t) where
  toLinearEquiv :=
    { toLinearMap := involutionMap D L t
      invFun := involutionMap D L t
      left_inv := involutionMap_involutive D L t
      right_inv := involutionMap_involutive D L t }
  map_app' x := involutionMap_pairing D L t x x

private def reflectionProduct (l : List (Fin k)) :
    (multiHyperbolicSum D L t).IntegralIsometry (multiHyperbolicSum D L t) :=
  l.foldr (fun j e =>
    ((multiHyperbolicSum D L t).integralReflection π (t j)
      D.uniformizer_irreducible.ne_zero (twistVector D L t j)
      (twistVector_unit D L t j)).trans e)
    (QuadraticMap.IsometryEquiv.refl _)

private theorem sum_operator_disjoint (l : List (Fin k)) (j : Fin k) (hj : j ∉ l) :
    ((l.map (twistOperator D L t)).sum).comp (twistOperator D L t j) = 0 := by
  revert hj
  induction l with
  | nil => intro hj; simp
  | cons a l ih =>
    intro hj
    have haj : a ≠ j := by intro h; subst a; exact hj (by simp)
    have hlj : j ∉ l := by intro h; exact hj (by simp [h])
    simp only [List.map_cons,List.sum_cons,LinearMap.add_comp]
    rw [twistOperator_mul_ne D L t a j haj,ih hlj]
    simp

private theorem reflectionProduct_map (l : List (Fin k)) (hl : l.Nodup) :
    (reflectionProduct D L t l).toLinearEquiv.toLinearMap =
      LinearMap.id-(l.map (twistOperator D L t)).sum := by
  revert hl
  induction l with
  | nil =>
    intro hl
    simp only [List.map_nil,List.sum_nil,sub_zero]
    rfl
  | cons j l ih =>
    intro hl
    have hn := List.nodup_cons.mp hl
    have hz := sum_operator_disjoint D L t l j hn.1
    change ((reflectionProduct D L t l).toLinearEquiv.toLinearMap).comp
      (((multiHyperbolicSum D L t).integralReflection π (t j)
        D.uniformizer_irreducible.ne_zero (twistVector D L t j)
        (twistVector_unit D L t j)).toLinearEquiv.toLinearMap) = _
    rw [ih hn.2,integralReflection_twistVector]
    simp only [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.id_comp,
      LinearMap.comp_id,List.map_cons,List.sum_cons,hz]
    abel

/-- Composition in Fin k index order equals I-sum D_j, even for repeated scales. -/
theorem twistInvolution_eq_prod :
    twistInvolution D L t = reflectionProduct D L t (List.ofFn fun j : Fin k => j) := by
  apply DFunLike.coe_injective
  funext x
  have h := reflectionProduct_map D L t (List.ofFn fun j : Fin k => j)
    (List.nodup_ofFn.mpr Function.injective_id)
  have hx := LinearMap.congr_fun h x
  change ((LinearMap.id-twistOperatorSum D L t : Module.End A (Fin (n+2*k) → A)) x) =
    (reflectionProduct D L t (List.ofFn fun j : Fin k => j)) x
  simpa [twistOperatorSum,List.map_ofFn,List.sum_ofFn] using hx.symm

/-- R composed with itself is the identity integral isometry. -/
theorem twistInvolution_sq :
    (twistInvolution D L t).trans (twistInvolution D L t) =
      QuadraticMap.IsometryEquiv.refl (multiHyperbolicSum D L t).Q := by
  apply DFunLike.coe_injective
  funext x
  exact involutionMap_involutive D L t x

private def operatorMatrix : Matrix (Fin (n+2*k)) (Fin (n+2*k)) A :=
  (twistOperatorSum D L t).toMatrix'

private theorem operatorMatrix_sq :
    operatorMatrix D L t * operatorMatrix D L t = (2 : A) • operatorMatrix D L t := by
  have h := congrArg LinearMap.toMatrix' (twistOperatorSum_sq D L t)
  simpa only [LinearMap.toMatrix'_comp,map_smul,operatorMatrix] using h

private theorem operatorMatrix_adjoint :
    (operatorMatrix D L t)ᵀ * (multiHyperbolicSum D L t).gram =
      (multiHyperbolicSum D L t).gram * operatorMatrix D L t := by
  have hb : ((multiHyperbolicSum D L t).h).compLeft (twistOperatorSum D L t) =
      ((multiHyperbolicSum D L t).h).compRight (twistOperatorSum D L t) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact twistOperatorSum_selfAdjoint D L t x y
  have h := congrArg LinearMap.BilinForm.toMatrix' hb
  simpa [LinearMap.BilinForm.toMatrix'_compLeft,LinearMap.BilinForm.toMatrix'_compRight,
    LocalDensityMass.BasedLattice.h,operatorMatrix] using h

private theorem twisted_gram (τ : A) :
    (multiTwistedSum D L t τ).gram = (multiHyperbolicSum D L t).gram+
      (2*τ) • ((multiHyperbolicSum D L t).gram*operatorMatrix D L t) := by
  have hb : (multiTwistedSum D L t τ).h = (multiHyperbolicSum D L t).h+
      (2*τ) • ((multiHyperbolicSum D L t).h.compRight (twistOperatorSum D L t)) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := twistCoordinates.surjective x
    obtain ⟨y,rfl⟩ := twistCoordinates.surjective y
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.BilinForm.compRight_apply,
      multiTwistedSum_pairing,multiHyperbolicSum_pairing,sum_coordinates]
    simp only [map_zero,zero_add,smul_eq_mul]
    rw [Finset.mul_sum]
    simp only [add_assoc]
    rw [← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have h := congrArg LinearMap.BilinForm.toMatrix' hb
  simpa [LocalDensityMass.BasedLattice.h,LinearMap.BilinForm.toMatrix'_compRight,operatorMatrix] using h

def twistPolynomial (τ : A) : A[X] := X^2+X-C τ
abbrev TwistRing (τ : A) := AdjoinRoot (twistPolynomial τ)
def theta (τ : A) : TwistRing τ := AdjoinRoot.root _

theorem theta_relation (τ : A) :
    theta τ^2+theta τ = algebraMap A (TwistRing τ) τ := by
  have h := AdjoinRoot.mk_self (f := twistPolynomial τ)
  change AdjoinRoot.mk (twistPolynomial τ) (X^2+X-C τ)=0 at h
  have hzero : (AdjoinRoot.root (twistPolynomial τ))^2+
      AdjoinRoot.root (twistPolynomial τ)-AdjoinRoot.of (twistPolynomial τ) τ=0 := by
    simpa only [map_sub,map_add,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] using h
  change theta τ^2+theta τ-algebraMap A (TwistRing τ) τ=0 at hzero
  exact sub_eq_zero.mp hzero

private def extendedOperator (τ : A) :
    Matrix (Fin (n+2*k)) (Fin (n+2*k)) (TwistRing τ) :=
  (operatorMatrix D L t).map (algebraMap A (TwistRing τ))

private theorem extendedOperator_sq (τ : A) :
    extendedOperator D L t τ * extendedOperator D L t τ =
      (2 : TwistRing τ) • extendedOperator D L t τ := by
  have h := congrArg (fun m => m.map (algebraMap A (TwistRing τ))) (operatorMatrix_sq D L t)
  rw [Matrix.map_mul (f := algebraMap A (TwistRing τ))] at h
  have hs : (((2 : A) • operatorMatrix D L t).map (algebraMap A (TwistRing τ))) =
      (2 : TwistRing τ) • extendedOperator D L t τ := by
    ext a b
    change algebraMap A (TwistRing τ) (2*operatorMatrix D L t a b) =
      2*algebraMap A (TwistRing τ) (operatorMatrix D L t a b)
    rw [map_mul,map_ofNat]
  exact h.trans hs

/-- P=I+theta D over the literal root-adjoined ring; no domain assumption on it. -/
def twistMatrixP (τ : A) : Matrix (Fin (n+2*k)) (Fin (n+2*k)) (TwistRing τ) :=
  1+theta τ • extendedOperator D L t τ

/-- S=I+2tau D over the same ring. -/
def twistMatrixS (τ : A) : Matrix (Fin (n+2*k)) (Fin (n+2*k)) (TwistRing τ) :=
  1+algebraMap A (TwistRing τ) (2*τ) • extendedOperator D L t τ

private theorem square_identity {R : Type*} [CommRing R] {m : Type*}
    [Fintype m] [DecidableEq m] (H : Matrix m m R) (hH : H*H=(2 : R) • H) (a : R) :
    (1+a • H)*(1+a • H)=1+(2*a+2*a^2) • H := by
  simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    smul_smul,hH]
  module

/-- The root equation, with D²=2D, gives P²=S. -/
theorem twistMatrixP_sq (τ : A) :
    twistMatrixP D L t τ * twistMatrixP D L t τ = twistMatrixS D L t τ := by
  change (1+theta τ • extendedOperator D L t τ)*
    (1+theta τ • extendedOperator D L t τ) = twistMatrixS D L t τ
  rw [square_identity _ (extendedOperator_sq D L t τ)]
  have hc : 2*theta τ+2*theta τ^2=algebraMap A (TwistRing τ) (2*τ) := by
    rw [map_mul,map_ofNat]
    linear_combination 2*(theta_relation τ)
  rw [hc]
  rfl

private def deltaInverse (τ : A) : A := ↑((twistDelta_isUnit D τ).unit⁻¹)
private theorem deltaInverse_spec (τ : A) : (1+4*τ)*deltaInverse D τ=1 := by
  change (1+4*τ)*(↑((twistDelta_isUnit D τ).unit⁻¹) : A)=1
  simpa only [(twistDelta_isUnit D τ).unit_spec] using
    (twistDelta_isUnit D τ).unit.mul_inv

private def matrixSInverse (τ : A) : Matrix (Fin (n+2*k)) (Fin (n+2*k)) (TwistRing τ) :=
  1-algebraMap A (TwistRing τ) (2*τ*deltaInverse D τ) • extendedOperator D L t τ

private theorem inverse_polynomial {R : Type*} [CommRing R] {m : Type*}
    [Fintype m] [DecidableEq m] (H : Matrix m m R) (hH : H*H=(2 : R) • H)
    (a b : R) (hab : a-b-2*a*b=0) : (1+a • H)*(1-b • H)=1 := by
  calc
    _ = 1+(a-b-2*a*b) • H := by
      simp only [add_mul,mul_sub,sub_mul,one_mul,mul_one,smul_mul_assoc,
        mul_smul_comm,smul_smul,hH]
      module
    _ = 1 := by rw [hab,zero_smul,add_zero]

/-- The denominator is the derived unit Delta. The inverse stays integral. -/
theorem twistMatrixS_inv (τ : A) :
    twistMatrixS D L t τ *
      (1-algebraMap A (TwistRing τ) (2*τ*deltaInverse D τ) •
        extendedOperator D L t τ) = 1 := by
  apply inverse_polynomial _ (extendedOperator_sq D L t τ)
  have h : 2*τ-(2*τ*deltaInverse D τ)-2*(2*τ)*(2*τ*deltaInverse D τ)=0 := by
    linear_combination -(2*τ)*(deltaInverse_spec D τ)
  simpa only [map_sub,map_mul,map_ofNat,map_zero] using
    congrArg (algebraMap A (TwistRing τ)) h

private theorem matrixSInverse_left (τ : A) :
    matrixSInverse D L t τ * twistMatrixS D L t τ = 1 := by
  have h := twistMatrixS_inv D L t τ
  convert h using 1
  dsimp [matrixSInverse,twistMatrixS]
  simp only [add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,
    mul_smul_comm,smul_smul]
  congr 1 <;> module

private theorem P_commutes_inverse (τ : A) :
    twistMatrixP D L t τ * matrixSInverse D L t τ =
      matrixSInverse D L t τ * twistMatrixP D L t τ := by
  dsimp [twistMatrixP,matrixSInverse]
  simp only [add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,
    mul_smul_comm,smul_smul]
  module

/-- P has the explicit integral inverse S⁻¹P, with both inverse equations. -/
theorem twistMatrixP_isUnit (τ : A) : IsUnit (twistMatrixP D L t τ) := by
  refine ⟨⟨twistMatrixP D L t τ,matrixSInverse D L t τ*twistMatrixP D L t τ,?_,?_⟩,rfl⟩
  · rw [← mul_assoc,P_commutes_inverse,mul_assoc,twistMatrixP_sq,matrixSInverse_left]
  · rw [mul_assoc,twistMatrixP_sq,matrixSInverse_left]

/-- The root substitution theta ↦ -1-theta, as an A-algebra hom. -/
def twistSigma (τ : A) : TwistRing τ →ₐ[A] TwistRing τ :=
  AdjoinRoot.liftAlgHom (twistPolynomial τ) (Algebra.ofId A (TwistRing τ))
    (-1-theta τ) (by
      have h := theta_relation τ
      simp only [twistPolynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C]
      change (-1-theta τ)^2+(-1-theta τ)-algebraMap A (TwistRing τ) τ=0
      linear_combination h)

theorem sigma_theta (τ : A) : twistSigma τ (theta τ) = -1-theta τ := by
  simp [twistSigma,theta,AdjoinRoot.liftAlgHom_root]

private theorem involution_matrix :
    (twistInvolution D L t).toLinearEquiv.toLinearMap.toMatrix' =
      1-operatorMatrix D L t := by
  change LinearMap.toMatrix' (LinearMap.id-twistOperatorSum D L t)=_
  rw [map_sub,LinearMap.toMatrix'_id]
  rfl

/-- Sigma(P)=RP for the involution, over the same AdjoinRoot. -/
theorem twistMatrixP_sigma (τ : A) :
    (twistMatrixP D L t τ).map (twistSigma τ) =
      ((twistInvolution D L t).toLinearEquiv.toLinearMap.toMatrix').map
        (algebraMap A (TwistRing τ))*twistMatrixP D L t τ := by
  have hcoeff (a : A) : twistSigma τ (AdjoinRoot.of (twistPolynomial τ) a) =
      AdjoinRoot.of (twistPolynomial τ) a := by
    change twistSigma τ (algebraMap A (TwistRing τ) a) = algebraMap A (TwistRing τ) a
    exact (twistSigma τ).commutes a
  have hs : (twistMatrixP D L t τ).map (twistSigma τ) =
      1+(-1-theta τ) • extendedOperator D L t τ := by
    ext a b
    by_cases hab : a=b <;>
      simp [twistMatrixP,extendedOperator,sigma_theta,Matrix.one_apply,hab,
        AdjoinRoot.algebraMap_eq,hcoeff]
  have hr : ((twistInvolution D L t).toLinearEquiv.toLinearMap.toMatrix').map
      (algebraMap A (TwistRing τ))=1-extendedOperator D L t τ := by
    rw [involution_matrix]
    ext a b
    by_cases hab : a=b <;> simp [extendedOperator,Matrix.one_apply,hab]
  rw [hs,hr]
  dsimp [twistMatrixP]
  simp only [sub_mul,mul_add,one_mul,mul_one,mul_smul_comm,smul_mul_assoc,
    extendedOperator_sq,smul_smul]
  module

private theorem extended_adjoint (τ : A) :
    (extendedOperator D L t τ)ᵀ * (multiHyperbolicSum D L t).gram.map
      (algebraMap A (TwistRing τ)) =
    (multiHyperbolicSum D L t).gram.map (algebraMap A (TwistRing τ)) *
      extendedOperator D L t τ := by
  have h := congrArg (fun m => m.map (algebraMap A (TwistRing τ)))
    (operatorMatrix_adjoint D L t)
  simpa [extendedOperator,Matrix.map_mul,Matrix.transpose_map] using h

private theorem isometry_polynomial {R : Type*} [CommRing R] {m : Type*}
    [Fintype m] [DecidableEq m] (H G : Matrix m m R)
    (hH : H*H=(2 : R) • H) (hadj : Hᵀ*G=G*H) (a : R) :
    (1+a • H)ᵀ*G*(1+a • H)=G+(2*a+2*a^2) • (G*H) := by
  have hh : Hᵀ*G*H=(2 : R) • (G*H) := by
    rw [hadj,mul_assoc,hH,mul_smul_comm]
  simp only [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,
    add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [hh,hadj]
  module

/-- The matrix P is an AdjoinRoot-isometry from M^tau to M. -/
theorem twistMatrixP_isometry (τ : A) :
    (twistMatrixP D L t τ)ᵀ*(multiHyperbolicSum D L t).gram.map
      (algebraMap A (TwistRing τ))*twistMatrixP D L t τ =
    (multiTwistedSum D L t τ).gram.map (algebraMap A (TwistRing τ)) := by
  change (1+theta τ • extendedOperator D L t τ)ᵀ*
    (multiHyperbolicSum D L t).gram.map (algebraMap A (TwistRing τ))*
    (1+theta τ • extendedOperator D L t τ) = _
  rw [isometry_polynomial _ _ (extendedOperator_sq D L t τ)
    (extended_adjoint D L t τ)]
  have hc : 2*theta τ+2*theta τ^2=algebraMap A (TwistRing τ) (2*τ) := by
    rw [map_mul,map_ofNat]
    linear_combination 2*(theta_relation τ)
  rw [hc,twisted_gram]
  change (multiHyperbolicSum D L t).gram.map (algebraMap A (TwistRing τ))+
    algebraMap A (TwistRing τ) (2*τ) •
      ((multiHyperbolicSum D L t).gram.map (algebraMap A (TwistRing τ))*
        (operatorMatrix D L t).map (algebraMap A (TwistRing τ))) = _
  rw [← Matrix.map_mul (f := algebraMap A (TwistRing τ))]
  ext a b
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    map_add,map_mul]

end LocalDensityMass.BasedLattice
