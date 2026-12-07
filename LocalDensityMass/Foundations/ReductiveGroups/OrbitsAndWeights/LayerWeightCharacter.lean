import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.TriangularLayerConjugation
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DiagonalDefectCoboundary

/-! # The descended weight is a character on every torus, and the series binding (background for Milne 17.61)

* `exists_character`: on `D(X) = affine k[X]` with its GIVEN group and `hΔ` (`k` a field), a regular
 function `v : D(X) ⟶ Ga` that is multiplicative and sends the unit to `1` on every test is a
 character `v = character χ`. Its value `c` satisfies `Δ c = c ⊗ c` at the universal pair
 `inl, inr` (`inl_conv_inr`), `ε c = 1` by Mathlib's counit law and `c ≠ 0`, so `c` is group-like
 and Mathlib `MonoidAlgebra.isGroupLikeElem_iff_mem_range_of` gives `c = of χ`.
* `ratio_mul`, `weight_mul`, `weight_one`: the triangular layer conjugation ratio is multiplicative on `G`; its descent
 `weight` to the quotient by a normal kernel subgroup is multiplicative and unit-normalized on every
 test (faithfully flat reflection along `p ⊗ p`, as in `conj_value`).
* `weight_character`: for every group map `s₀ : D(X) ⟶ Q`, `s₀ ≫ weight = character χ` for some `χ`
 (the literal `hw` of `exists_lift`).
* `series_binding`: at every step of series, every group map `a : Q0 ⟶ Q1` with
 `p0 ≫ a = p1` is flat and surjective and has the whole kernel square (`QuotientSeries.successor`). -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerWeight

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaLayerWeight {k : Type u} [CommRing k] : GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

section Character

variable {k : Type u} [Field k] {X : Type u} [CommGroup X]

/-- The monoid structure underlying the commutative group X. -/
local instance (priority := 10000) monoidOfCommGroupLayerWeight : Monoid X := CommMonoid.toMonoid

/-- The convolution of the two tensor inclusions is the comultiplication of `k[X]`. -/
theorem inl_conv_inr :
    (WithConv.toConv (Algebra.TensorProduct.includeLeft :
        MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X ⊗[k] MonoidAlgebra k X) *
      WithConv.toConv (Algebra.TensorProduct.includeRight :
        MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X ⊗[k] MonoidAlgebra k X)).ofConv =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X) := by
  refine MonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  rw [← MonoidAlgebra.of_apply, convMul_of, WithConv.ofConv_toConv, WithConv.ofConv_toConv,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact (MonoidAlgebra.isGroupLikeElem_of (R := k) (A := k) x).comul_eq_tmul_self.symm

variable [GrpObj (affine (A := k) (MonoidAlgebra k X))]
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))

include hΔ in
/-- **A multiplicative unit-normalized regular function on `D(X)` is a character.** -/
theorem exists_character (v : affine (A := k) (MonoidAlgebra k X) ⟶ AdditiveGroupScheme.object k)
    (hmul : ∀ (Y : Over (NaiveOrthogonal.Base (A := k)))
      (g h : Y ⟶ affine (A := k) (MonoidAlgebra k X)),
      TwistedDefect.val ((g * h) ≫ v) = TwistedDefect.val (g ≫ v) * TwistedDefect.val (h ≫ v))
    (hone : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))),
      TwistedDefect.val ((1 : Y ⟶ affine (A := k) (MonoidAlgebra k X)) ≫ v) = 1) :
    ∃ χ : X, v = DiagonalDefect.character χ := by
  set c := OverGaExtension.gaVal v with hc
  have hv : v = OverGaExtension.gaPt c := (OverGaExtension.gaPt_gaVal v).symm
  -- The comultiplication law at the universal pair `inl, inr`.
  have hcomul : Coalgebra.comul (R := k) c = c ⊗ₜ[k] c := by
    have h := hmul _ (affineMap (Algebra.TensorProduct.includeLeft :
        MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X ⊗[k] MonoidAlgebra k X))
      (affineMap (Algebra.TensorProduct.includeRight :
        MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X ⊗[k] MonoidAlgebra k X))
    have hm := DiagonalDefect.mul_affineMap hΔ
      (WithConv.toConv (Algebra.TensorProduct.includeLeft :
        MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X ⊗[k] MonoidAlgebra k X))
      (WithConv.toConv (Algebra.TensorProduct.includeRight :
        MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X ⊗[k] MonoidAlgebra k X))
    rw [WithConv.ofConv_toConv, WithConv.ofConv_toConv, inl_conv_inr] at hm
    rw [hm, DiagonalDefect.val_affine, DiagonalDefect.val_affine, DiagonalDefect.val_affine,
      ← map_mul] at h
    have h' := OverGaExtension.globalUnit_injective h
    rw [hv, OverGaExtension.gaPt_comp, OverGaExtension.gaPt_comp, OverGaExtension.gaPt_comp,
      OverGaExtension.gaVal_gaPt, OverGaExtension.gaVal_gaPt, OverGaExtension.gaVal_gaPt,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h'
    exact h'
  -- `c ≠ 0` from the unit law at the test `affine k`.
  have hne : c ≠ 0 := by
    intro h0
    have h1 := hone (affine (A := k) k)
    rw [hv, h0, OverGaExtension.gaPt_zero, MonObj.comp_one, DiagonalDefect.val_affine] at h1
    have h2 : OverGaExtension.gaVal (1 : affine (A := k) k ⟶ AdditiveGroupScheme.object k) = 0 := by
      rw [← OverGaExtension.gaPt_zero (k := k) (T := k), OverGaExtension.gaVal_gaPt]
    rw [h2, ← map_one (OverGaExtension.globalUnit (k := k) k)] at h1
    exact zero_ne_one (OverGaExtension.globalUnit_injective h1)
  -- The counit law.
  have hcounit : Coalgebra.counit (R := k) c = 1 := by
    have h := Coalgebra.rTensor_counit_comul (R := k) c
    rw [hcomul, LinearMap.rTensor_tmul] at h
    have h' := congrArg (TensorProduct.lid k (MonoidAlgebra k X)) h
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at h'
    have h'' : (Coalgebra.counit (R := k) c - 1) • c = 0 := by rw [sub_smul, h', one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h'').resolve_right hne)
  obtain ⟨χ, hχ⟩ := MonoidAlgebra.isGroupLikeElem_iff_mem_range_of.mp
    (⟨hcounit, hcomul⟩ : IsGroupLikeElem k c)
  exact ⟨χ, by rw [hv, ← hχ]; rfl⟩

end Character

section Weight

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D] [IsAffine G.left]
  [Smooth G.hom] (q : G ⟶ D) [IsMonHom q]

local instance weightKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) :=
  GroupSchemeKernel.groupObject (k := k) q
local instance weightKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) :=
  GroupSchemeKernel.inclusion_isMonHom (k := k) q

variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Module.Basis (Fin n) k V) (c : Module.Basis (Fin N) k V)
  (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (g : Y ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ Y g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ Y g).inverse)

local instance weightUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (x : Y ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N Y (x ≫ f)).val =
      TriangularCharacters.arrays G b c ρ Y (x ≫ GroupSchemeKernel.inclusion (k := k) q))
  {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] [IsAffine H.left]
  (s : H ⟶ GroupSchemeKernel.object (k := k) q) [IsMonHom s]
  (hN : ∀ Y : Over (NaiveOrthogonal.Base (A := k)),
    (GroupSchemeKernel.pointHom (s ≫ GroupSchemeKernel.inclusion (k := k) q) Y).range.Normal)
  (I J : Fin N)

/-- The monoid structure underlying the commutative group X. -/
local instance (priority := 10000) monoidOfCommGroupLayerWeightSeries {X : Type u} [CommGroup X] :
    Monoid X :=
  CommMonoid.toMonoid

local notation "Q" => RightInvariantAffine.object (s ≫ GroupSchemeKernel.inclusion (k := k) q)
local notation "pr" => RightInvariantAffine.projection (s ≫ GroupSchemeKernel.inclusion (k := k) q)
local notation "wt" => TriangularLayer.weight q b c ρ ht f hf s I J

omit [IsAlgClosed k] [IsAffine G.left] [Smooth G.hom] in
/-- The triangular layer conjugation ratio `χ_J / χ_I` is multiplicative on every test. -/
theorem ratio_mul (Y : Over (NaiveOrthogonal.Base (A := k))) (g h : Y ⟶ G) :
    TwistedDefect.val ((g * h) ≫ TriangularLayer.ratio b c ρ ht I J) =
      TwistedDefect.val (g ≫ TriangularLayer.ratio b c ρ ht I J) *
        TwistedDefect.val (h ≫ TriangularLayer.ratio b c ρ ht I J) := by
  rw [TriangularLayer.ratio_diagonal, TriangularLayer.ratio_diagonal, TriangularLayer.ratio_diagonal,
    map_mul, Pi.mul_apply, Pi.mul_apply, mul_inv, Units.val_mul, Units.val_mul]
  ring

include hN in
/-- **The descended weight is multiplicative** on every test of the quotient. -/
theorem weight_mul :
    letI : IsMonHom (s ≫ GroupSchemeKernel.inclusion (k := k) q) :=
      CategoryTheory.instIsMonHomComp _ _
    letI := RightInvariantAffine.group (s ≫ GroupSchemeKernel.inclusion (k := k) q) hN
    ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (g h : Y ⟶ Q),
      TwistedDefect.val ((g * h) ≫ wt) = TwistedDefect.val (g ≫ wt) * TwistedDefect.val (h ≫ wt) := by
  letI : IsMonHom (s ≫ GroupSchemeKernel.inclusion (k := k) q) :=
    CategoryTheory.instIsMonHomComp _ _
  letI := RightInvariantAffine.group (s ≫ GroupSchemeKernel.inclusion (k := k) q) hN
  letI := RightInvariantAffine.projection_isMonHom (s ≫ GroupSchemeKernel.inclusion (k := k) q) hN
  letI : IsAffine (Q).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (G ⊗ G).left := AffineKernelCharacterDefectDescent.product_affine G G
  letI : IsAffine ((Q) ⊗ (Q)).left := AffineKernelCharacterDefectDescent.product_affine _ _
  letI : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨hpf, hps⟩ :=
    ClosedFieldInvariantQuotient.flat_surjective (s ≫ GroupSchemeKernel.inclusion (k := k) q) hN
  obtain ⟨hf2, hs2⟩ := AffineFaithfulFlatReflection.tensor_cover pr pr hpf hps hpf hps
  have hff := AffineFaithfulFlatReflection.cover_coordinates (pr ⊗ₘ pr) hf2 hs2
  have hL : (pr ⊗ₘ pr) ≫ μ[Q] ≫ wt = (fst G G * snd G G) ≫ TriangularLayer.ratio b c ρ ht I J := by
    rw [← Category.assoc, ← IsMonHom.mul_hom, Category.assoc, TriangularLayer.weight_triangle,
      MonObj.mul_eq_mul]
  have hfst : (pr ⊗ₘ pr) ≫ fst (Q) (Q) ≫ wt = fst G G ≫ TriangularLayer.ratio b c ρ ht I J := by
    rw [← Category.assoc, tensorHom_fst, Category.assoc, TriangularLayer.weight_triangle]
  have hsnd : (pr ⊗ₘ pr) ≫ snd (Q) (Q) ≫ wt = snd G G ≫ TriangularLayer.ratio b c ρ ht I J := by
    rw [← Category.assoc, tensorHom_snd, Category.assoc, TriangularLayer.weight_triangle]
  have hm : μ[Q] ≫ wt = TwistedDefect.pt ((Q) ⊗ (Q))
      (TwistedDefect.val (fst (Q) (Q) ≫ wt) * TwistedDefect.val (snd (Q) (Q) ≫ wt)) := by
    apply AffineFaithfulFlatReflection.hom_ext (pr ⊗ₘ pr) hff
    apply TwistedDefect.val_injective
    rw [hL, TwistedDefect.val_comp (pr ⊗ₘ pr) (TwistedDefect.pt _ _), TwistedDefect.val_pt, map_mul,
      ← TwistedDefect.val_comp, ← TwistedDefect.val_comp, hfst, hsnd]
    exact ratio_mul b c ρ ht I J (G ⊗ G) (fst G G) (snd G G)
  have hval : TwistedDefect.val (μ[Q] ≫ wt) =
      TwistedDefect.val (fst (Q) (Q) ≫ wt) * TwistedDefect.val (snd (Q) (Q) ≫ wt) := by
    rw [hm, TwistedDefect.val_pt]
  intro Y g h
  have hv := congrArg (NaiveOrthogonal.globalPullback (lift g h)) hval
  rw [map_mul, ← TwistedDefect.val_comp, ← TwistedDefect.val_comp, ← TwistedDefect.val_comp,
    lift_fst_assoc, lift_snd_assoc, ← Category.assoc, ← Hom.mul_def] at hv
  exact hv

omit [IsAlgClosed k] [Smooth G.hom] in
include hN in
/-- The descended weight sends the unit to `1` on every test. -/
theorem weight_one :
    letI : IsMonHom (s ≫ GroupSchemeKernel.inclusion (k := k) q) :=
      CategoryTheory.instIsMonHomComp _ _
    letI := RightInvariantAffine.group (s ≫ GroupSchemeKernel.inclusion (k := k) q) hN
    ∀ Y : Over (NaiveOrthogonal.Base (A := k)), TwistedDefect.val ((1 : Y ⟶ Q) ≫ wt) = 1 := by
  letI : IsMonHom (s ≫ GroupSchemeKernel.inclusion (k := k) q) :=
    CategoryTheory.instIsMonHomComp _ _
  letI := RightInvariantAffine.group (s ≫ GroupSchemeKernel.inclusion (k := k) q) hN
  letI := RightInvariantAffine.projection_isMonHom (s ≫ GroupSchemeKernel.inclusion (k := k) q) hN
  intro Y
  have h1 : (1 : Y ⟶ Q) = (1 : Y ⟶ G) ≫ pr := by rw [MonObj.one_comp]
  rw [h1, Category.assoc, TriangularLayer.weight_triangle, TriangularLayer.ratio_diagonal, map_one,
    Pi.one_apply, Pi.one_apply, inv_one, Units.val_one, mul_one]

include hN in
/-- **`hw` for the descended weight**: along every group map `s₀ : D(X) ⟶ Q` (GIVEN group, `hΔ`),
the weight is a character of `D(X)`. -/
theorem weight_character {X : Type u} [CommGroup X]
    [GrpObj (affine (A := k) (MonoidAlgebra k X))]
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X)) :
    letI : IsMonHom (s ≫ GroupSchemeKernel.inclusion (k := k) q) :=
      CategoryTheory.instIsMonHomComp _ _
    letI := RightInvariantAffine.group (s ≫ GroupSchemeKernel.inclusion (k := k) q) hN
    ∀ (s₀ : affine (A := k) (MonoidAlgebra k X) ⟶ Q) [IsMonHom s₀],
      ∃ χ : X, s₀ ≫ wt = DiagonalDefect.character χ := by
  letI : IsMonHom (s ≫ GroupSchemeKernel.inclusion (k := k) q) :=
    CategoryTheory.instIsMonHomComp _ _
  letI := RightInvariantAffine.group (s ≫ GroupSchemeKernel.inclusion (k := k) q) hN
  intro s₀ _
  refine exists_character hΔ (s₀ ≫ wt) (fun Y g h => ?_) (fun Y => ?_)
  · have hw := weight_mul q b c ρ ht f hf s hN I J Y (g ≫ s₀) (h ≫ s₀)
    rw [← MonObj.mul_comp] at hw
    simpa only [Category.assoc] using hw
  · rw [← Category.assoc, MonObj.one_comp]
    exact weight_one q b c ρ ht f hf s hN I J Y

end Weight

section Series

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [Smooth G.hom]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]

local instance seriesKernelGroup : GrpObj (GroupSchemeKernel.object q) :=
  GroupSchemeKernel.groupObject q
local instance seriesKernelHom : IsMonHom (GroupSchemeKernel.inclusion q) :=
  GroupSchemeKernel.inclusion_isMonHom q
local instance seriesKernelClosed : IsClosedImmersion (GroupSchemeKernel.inclusion q).left :=
  GroupSchemeKernel.inclusion_closed q

variable {N : ℕ}

local instance seriesUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

variable (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N) [IsMonHom f]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Module.Basis (Fin n) k V) (c : Module.Basis (Fin N) k V)
  (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (g : Y ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ Y g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ Y g).inverse)
  (hf : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (x : Y ⟶ GroupSchemeKernel.object q),
    (Unitriangular.schemePointsMulEquiv k N Y (x ≫ f)).val =
      TriangularCharacters.arrays G b c ρ Y (x ≫ GroupSchemeKernel.inclusion q))
  (r i : ℕ) (hi : i + 1 < (Unitriangular.Preimage.LeadingGlobal.series f r).length)

local notation "J0" => Unitriangular.Preimage.LeadingGlobal.node f r
  (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))
local notation "J1" => Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (i + 1) hi)
local notation "j0" => WholeCharacterIntersection.Stage.inclusion
  (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))) ≫
    GroupSchemeKernel.inclusion q
local notation "j1" => WholeCharacterIntersection.Stage.inclusion
  (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (i + 1) hi)) ≫ GroupSchemeKernel.inclusion q
local notation "hn0" => TriangularLeadingGlobal.node_normal q b c ρ ht f hf r
  (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))
local notation "hn1" => TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk (i + 1) hi)
local notation "Q0" => RightInvariantAffine.object j0
local notation "Q1" => RightInvariantAffine.object j1
local notation "p0" => RightInvariantAffine.projection j0
local notation "p1" => RightInvariantAffine.projection j1

include ht hf in
/-- At every step of the series, every group map `a : Q0 ⟶ Q1`
with `p0 ≫ a = p1` is flat and surjective and has the whole kernel square. -/
theorem series_binding :
    letI := (J0).group
    letI := (J1).group
    letI := (J0).isMonHom
    letI := (J1).isMonHom
    letI := (J0).closed
    letI := (J1).closed
    letI : IsMonHom j0 := CategoryTheory.instIsMonHomComp _ _
    letI : IsMonHom j1 := CategoryTheory.instIsMonHomComp _ _
    letI : IsClosedImmersion (j0).left := by
      change IsClosedImmersion ((J0).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsClosedImmersion (j1).left := by
      change IsClosedImmersion ((J1).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsAffine (J0).object.left := isAffine_of_isAffineHom (j0).left
    letI : IsAffine (J1).object.left := isAffine_of_isAffineHom (j1).left
    letI := RightInvariantAffine.group j0 hn0
    letI := RightInvariantAffine.group j1 hn1
    ∀ a : Q0 ⟶ Q1, IsMonHom a → p0 ≫ a = p1 →
      Flat a.left ∧ Surjective a.left ∧
        IsPullback (GroupSchemeKernel.inclusion a) (toUnit _) a η[Q1] := by
  try dsimp only
  letI := (J0).group
  letI := (J1).group
  letI := (J0).isMonHom
  letI := (J1).isMonHom
  letI := (J0).closed
  letI := (J1).closed
  letI : IsMonHom j0 := CategoryTheory.instIsMonHomComp _ _
  letI : IsMonHom j1 := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion (j0).left := by
    change IsClosedImmersion ((J0).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsClosedImmersion (j1).left := by
    change IsClosedImmersion ((J1).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsAffine (J0).object.left := isAffine_of_isAffineHom (j0).left
  letI : IsAffine (J1).object.left := isAffine_of_isAffineHom (j1).left
  letI := RightInvariantAffine.group j0 hn0
  letI := RightInvariantAffine.group j1 hn1
  intro a _ he
  obtain ⟨_, _, _, _, a', _, _, hu, _, _, hflat, hsurj, _, _⟩ :=
    TriangularLeadingQuotientSeries.successor (q := q) (f := f) (b := b) (c := c) (ρ := ρ)
      (ht := ht) (hf := hf) (r := r) (i := i) (hi := hi)
  have haa : a = a' := hu a he
  subst a
  exact ⟨hflat, hsurj, (show pullback.snd a' η[Q1] = toUnit (GroupSchemeKernel.object a') from
    Subsingleton.elim _ _) ▸ IsPullback.of_hasPullback a' η[Q1]⟩

end Series

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerWeight
