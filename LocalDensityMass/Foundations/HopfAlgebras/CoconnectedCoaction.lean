import LocalDensityMass.Geometry.Kernel.Unipotence.AffineUnipotentIso
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness
import LocalDensityMass.Foundations.Unipotence.AffineVerschiebungNaturality
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineClosedCoordinateSurjectivity
import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoactionCoefficients
import LocalDensityMass.Foundations.Representations.AffineRepresentationCoaction

/-! Whole coaction fixed vectors from an exhaustive augmentation-slice filtration.
This is the filtered-comodule step in Milne14.5. No point detection or reducedness
is used. Constructing the literal UT filtration remains a separate obligation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.CoconnectedCoaction
open FiniteCoordinateSubcomodule FiniteCoactionCoefficients
variable {k R V : Type u} [Field k] [AddCommGroup R] [Module k R]
  [AddCommGroup V] [Module k V] {N : ℕ} (b : Basis (Fin N) k V)

/-- A contraction commutes with the finite coordinate projection. -/
theorem coordinate_slice (φ : R →ₗ[k] k) (i : Fin N) (z : V ⊗[k] R) :
    b.coord i (slice φ z) = φ (coefficient b i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp [smul_eq_mul,mul_comm]

include b in
/-- All linear functionals detect the whole tensor, not only algebra points. -/
theorem tensor_ext (x y : V ⊗[k] R)
    (h : ∀ φ : R →ₗ[k] k, slice φ x = slice φ y) : x = y := by
  have hc : ∀ i, coefficient b i x = coefficient b i y := by
    intro i
    apply sub_eq_zero.mp
    by_contra hn
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero k hn
    apply hφ
    rw [map_sub]
    exact sub_eq_zero.mpr (by
      rw [← coordinate_slice b φ i x,← coordinate_slice b φ i y,h φ])
  rw [expansion b x,expansion b y]
  simp only [hc]

omit b in
/-- Normalizing a functional by the genuine counit retains its whole slice. -/
theorem normalized_slice (e : R) (ε φ : R →ₗ[k] k) (z : V ⊗[k] R) :
    slice (φ - (φ e) • ε) z = slice φ z - (φ e) • slice ε z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy,smul_add]; abel
  | tmul x y => simp [sub_smul,smul_smul,mul_comm]

include b in
/-- Vanishing of ALL augmentation slices is exactly whole invariance after counit. -/
theorem invariant_of_augmentation_slices (e : R) (ε : R →ₗ[k] k) (he : ε e = 1)
    (ρ : V →ₗ[k] V ⊗[k] R) (v : V) (hε : slice ε (ρ v) = v)
    (hv : ∀ φ : R →ₗ[k] k, φ e = 0 → slice φ (ρ v) = 0) : ρ v = v ⊗ₜ[k] e := by
  apply tensor_ext b
  intro φ
  have hnorm : (φ - (φ e) • ε) e = 0 := by simp [he]
  have h := hv _ hnorm
  rw [normalized_slice,hε] at h
  simpa only [slice_tmul] using sub_eq_zero.mp h

variable (δ : R →ₗ[k] R ⊗[k] R) (ρ : V →ₗ[k] V ⊗[k] R)

omit b in
/-- Whole coassociativity controls every functional translate in an arbitrary comodule. -/
theorem coaction_slice
    (hρ : ∀ v, TensorProduct.map ρ LinearMap.id (ρ v) =
      (TensorProduct.assoc k V R R).symm (TensorProduct.map LinearMap.id δ (ρ v)))
    (φ : R →ₗ[k] k) (v : V) :
    ρ (slice φ (ρ v)) = TensorProduct.map LinearMap.id ((slice φ).comp δ) (ρ v) := by
  have hl (z : V ⊗[k] R) : slice φ (TensorProduct.map ρ LinearMap.id z) = ρ (slice φ z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp
  have ha (x : V) (z : R ⊗[k] R) :
      slice φ ((TensorProduct.assoc k V R R).symm (x ⊗ₜ[k] z)) = x ⊗ₜ[k] slice φ z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul x y => simp [TensorProduct.tmul_smul]
  have hr (z : V ⊗[k] R) :
      slice φ ((TensorProduct.assoc k V R R).symm (TensorProduct.map LinearMap.id δ z)) =
        TensorProduct.map LinearMap.id ((slice φ).comp δ) z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp [ha]
  exact (hl (ρ v)).symm.trans ((congrArg (slice φ) (hρ v)).trans (hr (ρ v)))

/-- Coaction coefficient of every functional translate is a slice of its coproduct. -/
theorem coefficient_translate
    (hρ : ∀ v, TensorProduct.map ρ LinearMap.id (ρ v) =
      (TensorProduct.assoc k V R R).symm (TensorProduct.map LinearMap.id δ (ρ v)))
    (φ : R →ₗ[k] k) (i : Fin N) (v : V) :
    coefficient b i (ρ (slice φ (ρ v))) = slice φ (δ (coefficient b i (ρ v))) := by
  rw [coaction_slice δ ρ hρ φ v]
  generalize ρ v = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp

omit b ρ in
/-- An exhaustive increasing coordinate filtration lowered by every
augmentation functional. Stage zero is zero, so constants start at stage one. -/
def IsSliceFiltration (e : R) (F : ℕ → Submodule k R) : Prop :=
  F 0 = ⊥ ∧ Monotone F ∧ (∀ r : R, ∃ n : ℕ, r ∈ F n) ∧
    ∀ (n : ℕ) (r : R), r ∈ F (n+1) →
      ∀ φ : R →ₗ[k] k, φ e = 0 → slice φ (δ r) ∈ F n

/-- Finite coaction coefficients have one common filtration bound. -/
theorem coefficients_bounded (e : R) (F : ℕ → Submodule k R)
    (hF : IsSliceFiltration δ e F) (v : V) :
    ∃ n : ℕ, ∀ i : Fin N, coefficient b i (ρ v) ∈ F n := by
  classical
  choose d hd using fun i : Fin N => hF.2.2.1 (coefficient b i (ρ v))
  refine ⟨∑ i, d i,fun i => hF.2.1 ?_ (hd i)⟩
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

include b in
/-- Minimal nonzero whole-coaction stage constructs a fixed vector.
No smoothness, reducedness, characteristic or closed-field hypothesis is used. -/
theorem invariant [Nontrivial V] (e : R) (ε : R →ₗ[k] k) (he : ε e = 1)
    (hε : ∀ v, slice ε (ρ v) = v)
    (hρ : ∀ v, TensorProduct.map ρ LinearMap.id (ρ v) =
      (TensorProduct.assoc k V R R).symm (TensorProduct.map LinearMap.id δ (ρ v)))
    (F : ℕ → Submodule k R) (hF : IsSliceFiltration δ e F) :
    ∃ v : V, v ≠ 0 ∧ ρ v = v ⊗ₜ[k] e := by
  classical
  have hex : ∃ n : ℕ, ∃ v : V, v ≠ 0 ∧ ∀ i : Fin N, coefficient b i (ρ v) ∈ F n := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    obtain ⟨n,hn⟩ := coefficients_bounded b δ ρ e F hF v
    exact ⟨n,v,hv,hn⟩
  obtain ⟨v,hv,hn⟩ := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra hp
    have hz : Nat.find hex = 0 := by omega
    have hc : ∀ i : Fin N, coefficient b i (ρ v) = 0 := by
      intro i
      have h := hn i
      rw [hz,hF.1] at h
      exact h
    have hr : ρ v = 0 := by rw [expansion b (ρ v)]; simp only [hc,TensorProduct.tmul_zero,Finset.sum_const_zero]
    apply hv
    rw [← hε v,hr,map_zero]
  refine ⟨v,hv,invariant_of_augmentation_slices b e ε he ρ v (hε v) ?_⟩
  intro φ hφ
  by_contra hnonzero
  have hn' : ∃ w : V, w ≠ 0 ∧ ∀ i : Fin N, coefficient b i (ρ w) ∈ F (Nat.find hex-1) := by
    refine ⟨slice φ (ρ v),hnonzero,fun i => ?_⟩
    rw [coefficient_translate b δ ρ hρ φ i v]
    have hs := hF.2.2.2 (Nat.find hex-1) (coefficient b i (ρ v))
    apply hs
    · simpa only [Nat.sub_add_cancel hpos] using hn i
    · exact hφ
  exact Nat.find_min hex (by omega) hn'

variable {S : Type u} [AddCommGroup S] [Module k S]

omit b δ ρ in
/-- Literal coordinate maps retain ALL scalar functional contractions. -/
theorem slice_map (f : R →ₗ[k] S) (φ : S →ₗ[k] k) (z : R ⊗[k] R) :
    slice φ (TensorProduct.map f f z) = f (slice (φ.comp f) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp

omit b ρ in
/-- The same filtration passes through a surjective whole coordinate
coalgebra map. No quotient ideal is reduced or radicalized. -/
theorem quotient_filtration (e : R) (F : ℕ → Submodule k R) (hF : IsSliceFiltration δ e F)
    (f : R →ₗ[k] S) (hf : Function.Surjective f) (δS : S →ₗ[k] S ⊗[k] S)
    (hδ : ∀ r, δS (f r) = TensorProduct.map f f (δ r)) :
    IsSliceFiltration δS (f e) (fun n => (F n).map f) := by
  refine ⟨by change (F 0).map f = ⊥; rw [hF.1,Submodule.map_bot],?_,?_,?_⟩
  · intro i j hij
    exact Submodule.map_mono (hF.2.1 hij)
  · intro s
    obtain ⟨r,rfl⟩ := hf s
    obtain ⟨n,hn⟩ := hF.2.2.1 r
    exact ⟨n,r,hn,rfl⟩
  · intro n s hs φ hφ
    obtain ⟨r,hr,rfl⟩ := hs
    rw [hδ,slice_map]
    exact ⟨slice (φ.comp f) (δ r),hF.2.2.2 n r hr _ hφ,rfl⟩

end LocalDensityMass.CoconnectedCoaction

namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction FiniteCoordinateSubcomodule
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
local instance sliceAffine : IsAffine (affine (A := k) R).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- The filtered-coaction mechanism gives universal whole rational unipotence
on the affine group. The coordinate filtration is explicit. -/
theorem unipotent_of_slice_filtration (F : ℕ → Submodule k R)
    (hF : CoconnectedCoaction.IsSliceFiltration (comultiplication (A := k) R).toLinearMap (1 : R) F) :
    IsUnipotent (affine (A := k) R) := by
  intro V _ _ _ _ N b r
  obtain ⟨v,hv,h⟩ := CoconnectedCoaction.invariant b (comultiplication (A := k) R).toLinearMap
    (nativeCoaction R b r) 1 (counit (A := k) R).toLinearMap (show (counit (A := k) R) (1 : R) = 1 from map_one _)
    (nativeCoaction_counit R b r) (nativeCoaction_coassoc R b r) F hF
  exact ⟨v,hv,(invariant_iff R b r v).mp h⟩

variable (S : Type u) [CommRing S] [Algebra k S] [GrpObj (affine (A := k) S)]
local instance sliceQuotientAffine : IsAffine (affine (A := k) S).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- A surjective group-coordinate map supplies its coproduct triangle
internally and transports the whole fixed-vector conclusion. -/
theorem unipotent_of_surjective_filtered_coordinates
    (F : ℕ → Submodule k R)
    (hF : CoconnectedCoaction.IsSliceFiltration (comultiplication (A := k) R).toLinearMap (1 : R) F)
    (f : R →ₐ[k] S) [IsMonHom (affineMap f)] (hf : Function.Surjective f) :
    IsUnipotent (affine (A := k) S) := by
  have h := CoconnectedCoaction.quotient_filtration (comultiplication (A := k) R).toLinearMap
    (1 : R) F hF f.toLinearMap hf (comultiplication (A := k) S).toLinearMap (fun r =>
      AlgHom.congr_fun (AffineVerschiebungNaturality.comul_natural R f) r)
  have hs : CoconnectedCoaction.IsSliceFiltration (comultiplication (A := k) S).toLinearMap
      (1 : S) (fun n => (F n).map f.toLinearMap) := by simpa only [AlgHom.toLinearMap_apply,map_one] using h
  exact unipotent_of_slice_filtration S _ hs

/-- Closedness supplies the whole coordinate quotient. No reduced
subgroup or field-point surrogate enters this group comparison. -/
theorem unipotent_closed_subgroup_of_filtration
    (F : ℕ → Submodule k R)
    (hF : CoconnectedCoaction.IsSliceFiltration (comultiplication (A := k) R).toLinearMap (1 : R) F)
    (j : affine (A := k) S ⟶ affine (A := k) R) [IsMonHom j] [IsClosedImmersion j.left] :
    IsUnipotent (affine (A := k) S) := by
  let f := coordinates R j
  let : IsMonHom (affineMap f) := by
    change IsMonHom (affineMap (coordinates R j))
    rw [affineMap_coordinates]
    infer_instance
  exact unipotent_of_surjective_filtered_coordinates R S F hF f
    (FiniteFunctionGroup.closed_coordinates_surjective j)

end LocalDensityMass.SchemeLinear

namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
local instance sliceGlobalCoordinateGroup : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing G)) :=
  AffineFieldFlat.coordinateGroup G
local instance sliceGlobalAffine : IsAffine (affine (A := k) (NaiveOrthogonal.globalRing G)).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance sliceGlobalHom : IsMonHom (ComponentAffine.globalIso G).hom := CategoryTheory.isMonHom_ofIso _
local instance sliceGlobalInv : IsMonHom (ComponentAffine.globalIso G).inv := CategoryTheory.instIsMonHomInvOfHom _
local instance sliceGlobalSymmHom : IsMonHom (ComponentAffine.globalIso G).symm.hom := sliceGlobalInv G

/-- Whole Gamma coordinates give unipotence of same G. -/
theorem unipotent_of_global_slice_filtration
    (F : ℕ → Submodule k (NaiveOrthogonal.globalRing G))
    (hF : CoconnectedCoaction.IsSliceFiltration
      (comultiplication (A := k) (NaiveOrthogonal.globalRing G)).toLinearMap (1 : NaiveOrthogonal.globalRing G) F) :
    IsUnipotent G :=
  unipotent_of_group_iso (ComponentAffine.globalIso G).symm
    (unipotent_of_slice_filtration _ F hF)

/-- Closed group factors, including possibly nonreduced whole kernels,
inherit unipotence from a coordinate filtration of the ambient. -/
theorem unipotent_closed_factor_of_filtration
    (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
    (F : ℕ → Submodule k R)
    (hF : CoconnectedCoaction.IsSliceFiltration (comultiplication (A := k) R).toLinearMap (1 : R) F)
    (j : G ⟶ affine (A := k) R) [IsMonHom j] [IsClosedImmersion j.left] : IsUnipotent G := by
  let p : affine (A := k) (NaiveOrthogonal.globalRing G) ⟶ affine (A := k) R :=
    (ComponentAffine.globalIso G).inv ≫ j
  let : IsMonHom p := inferInstance
  let : IsClosedImmersion p.left := by
    change IsClosedImmersion ((ComponentAffine.globalIso G).inv.left ≫ j.left)
    infer_instance
  have h := unipotent_closed_subgroup_of_filtration R (NaiveOrthogonal.globalRing G) F hF p
  exact unipotent_of_group_iso (ComponentAffine.globalIso G).symm h
end LocalDensityMass.SchemeLinear


namespace LocalDensityMass.CoconnectedFiltration
open FiniteCoordinateSubcomodule
variable {k R : Type u} [Field k] [AddCommGroup R] [Module k R]

/-- Subspace generated by both tensor factors. -/
def tensorSpan (P Q : Submodule k R) : Submodule k (R ⊗[k] R) :=
  Submodule.span k {z | ∃ x ∈ P, ∃ y ∈ Q, x ⊗ₜ[k] y = z}

/-- The standard whole degree-n coproduct cut of Milne14.4(91). -/
def coproductCut (C : ℕ → Submodule k R) (n : ℕ) : Submodule k (R ⊗[k] R) :=
  ⨆ i : Fin (n+1), tensorSpan (C i.val) (C (n-i.val))

/-- Stage zero is zero. The constants become stage one. -/
def shifted (C : ℕ → Submodule k R) (n : ℕ) : Submodule k R :=
  if n=0 then ⊥ else C (n-1)

theorem tensorSpan_slice (P Q S : Submodule k R) (φ : R →ₗ[k] k)
    (h : ∀ x ∈ P, ∀ y ∈ Q, φ y • x ∈ S) :
    tensorSpan P Q ≤ S.comap (slice φ) := by
  apply Submodule.span_le.mpr
  rintro z ⟨x,hx,y,hy,rfl⟩
  exact h x hx y hy

/-- The standard full coproduct condition lowers every augmentation slice. -/
theorem standard_lowering (e : R) (δ : R →ₗ[k] R ⊗[k] R) (C : ℕ → Submodule k R)
    (hC0 : C 0 ≤ Submodule.span k {e}) (hmono : Monotone C)
    (hδ : ∀ n r, r ∈ C n → δ r ∈ coproductCut C n)
    (n : ℕ) (r : R) (hr : r ∈ C n) (φ : R →ₗ[k] k) (hφ : φ e = 0) :
    slice φ (δ r) ∈ shifted C n := by
  have hkill : Submodule.span k {e} ≤ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    intro x hx
    have he : x=e := Set.mem_singleton_iff.mp hx
    subst x
    exact hφ
  have hle : coproductCut C n ≤ (shifted C n).comap (slice φ) := by
    apply iSup_le
    intro i
    apply tensorSpan_slice
    intro x hx y hy
    have hib := i.isLt
    by_cases hi : i.val < n
    · have hn : n ≠ 0 := by omega
      have hcx : x ∈ shifted C n := by
        simp only [shifted,ite_eq_right hn]
        exact hmono (by omega) hx
      exact (shifted C n).smul_mem _ hcx
    · have hieq : i.val=n := by omega
      have hy0 : y ∈ C 0 := by simpa only [hieq,Nat.sub_self] using hy
      have hz : φ y = 0 := hkill (hC0 hy0)
      rw [hz,zero_smul]
      exact (shifted C n).zero_mem
  exact hle (hδ n r hr)

/-- A standard exhaustive coconnected filtration supplies the full
shifted slice filtration internally, without any additional slice certificate. -/
theorem shifted_slice_filtration (e : R) (δ : R →ₗ[k] R ⊗[k] R) (C : ℕ → Submodule k R)
    (hC0 : C 0 ≤ Submodule.span k {e}) (hmono : Monotone C)
    (hex : ∀ r : R, ∃ n : ℕ, r ∈ C n)
    (hδ : ∀ n r, r ∈ C n → δ r ∈ coproductCut C n) :
    CoconnectedCoaction.IsSliceFiltration δ e (shifted C) := by
  refine ⟨by simp [shifted],?_,?_,?_⟩
  · intro i j hij
    by_cases hi : i=0
    · subst i
      change (⊥ : Submodule k R) ≤ shifted C j
      exact bot_le
    · have hj : j ≠ 0 := by omega
      simp only [shifted,ite_eq_right hi,ite_eq_right hj]
      exact hmono (Nat.sub_le_sub_right hij 1)
  · intro r
    obtain ⟨n,hn⟩ := hex r
    exact ⟨n+1,by simpa [shifted] using hn⟩
  · intro n r hr φ hφ
    have hr' : r ∈ C n := by simpa [shifted] using hr
    exact standard_lowering e δ C hC0 hmono hδ n r hr' φ hφ
end LocalDensityMass.CoconnectedFiltration

namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
local instance coconnectedAffine : IsAffine (affine (A := k) R).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- Milne14.5(c)⇒(a) for the coordinate group and the standard
whole coconnected coproduct filtration, with no extra fixed-vector hypothesis. -/
theorem unipotent_of_coconnected_filtration (C : ℕ → Submodule k R)
    (hC0 : C 0 = Submodule.span k {(1 : R)}) (hmono : Monotone C)
    (hex : ∀ r : R, ∃ n : ℕ, r ∈ C n)
    (hδ : ∀ n r, r ∈ C n → comultiplication (A := k) R r ∈ CoconnectedFiltration.coproductCut C n) :
    IsUnipotent (affine (A := k) R) :=
  unipotent_of_slice_filtration R (CoconnectedFiltration.shifted C)
    (CoconnectedFiltration.shifted_slice_filtration 1 (comultiplication (A := k) R).toLinearMap
      C hC0.le hmono hex hδ)

/-- Whole closed subgroup transport from the STANDARD ambient
coconnected filtration. Closedness supplies the coordinate quotient. -/
theorem unipotent_closed_factor_of_coconnected_filtration
    (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
    (C : ℕ → Submodule k R)
    (hC0 : C 0 = Submodule.span k {(1 : R)}) (hmono : Monotone C)
    (hex : ∀ r : R, ∃ n : ℕ, r ∈ C n)
    (hδ : ∀ n r, r ∈ C n → comultiplication (A := k) R r ∈ CoconnectedFiltration.coproductCut C n)
    (j : G ⟶ affine (A := k) R) [IsMonHom j] [IsClosedImmersion j.left] : IsUnipotent G :=
  unipotent_closed_factor_of_filtration G R (CoconnectedFiltration.shifted C)
    (CoconnectedFiltration.shifted_slice_filtration 1 (comultiplication (A := k) R).toLinearMap
      C hC0.le hmono hex hδ) j
end LocalDensityMass.SchemeLinear
