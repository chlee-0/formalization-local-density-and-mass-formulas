import LocalDensityMass.Geometry.Smoothening.SmoothInitialCenterFactorization
import LocalDensityMass.Geometry.Smoothening.DilatationSchemeFactorization

/-! Smooth affine opens supply the local full-centre condition on every
smooth scheme. The existing flat-section uniqueness/sheaf gluing constructs
saturated factors, without affine/quasi-compact/finite-type restrictions
on the entire test scheme or any containment/gluing certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace LocalDensityMass.SmoothSchemeCenterFactorization
open NaiveOrthogonal
universe u
variable {A : Type u} [CommRing A] [IsDomain A]

omit [IsDomain A] in
/-- Geometric Smooth gives Smooth of the scalar map on each
affine open, preserving its base-section algebra. -/
theorem sectionScalarMap_smooth (X : Over (Base (A := A))) [Smooth X.hom]
    (U : X.left.Opens) (hU : IsAffineOpen U) : (sectionScalarMap X U).Smooth := by
  have h := X.hom.smooth_appLE (isAffineOpen_top (Base (A := A))) hU
    (by simp only [Scheme.Hom.preimage_top]; exact le_top)
  have hi := RingHom.Smooth.of_bijective
    (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.bijective
  have hc := hi.comp h
  have he : X.hom.appTop ≫
      X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op =
        X.hom.appLE ⊤ U (by simp only [Scheme.Hom.preimage_top]; exact le_top) := by
    dsimp only [Scheme.Hom.appTop]
    rw [Scheme.Hom.app_eq_appLE]
    exact X.hom.appLE_map (U := ⊤) (V := X.hom ⁻¹ᵁ ⊤) le_rfl
      (homOfLE (show U ≤ ⊤ from le_top)).op
  convert hc using 1
  ext a
  change (X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op)
    (globalHomEquiv X.left (CommRingCat.of A) X.hom a) = _
  rw [globalHomEquiv_eq]
  exact congrArg (fun f : Γ(Base (A := A), ⊤) ⟶ Γ(X.left, U) =>
    f ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) he

variable (R : Type u) [CommRing R] [Algebra A R]
variable {σ : Type} (g : σ → R) (π : A)

omit [IsDomain A] in
/-- Each point has a smooth affine neighborhood giving section divisions of every retained finite-family generator. -/
theorem locallyDivisible (X : Over (Base (A := A))) [Smooth X.hom]
    (haff : ∀ (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S]
      (φ : R →ₐ[A] S), AffineDilatation.CenterCondition A R π g φ)
    (f : X ⟶ AffineEtaleReduction.affine (A := A) R) (j : σ) :
    AffineDilatation.LocallyDivisible X π (affineOverHomEquiv R X f (g j)) := by
  intro x
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.left.Opens) from trivial)
  letI : Algebra A Γ(X.left, U) := (sectionScalarMap X U).toAlgebra
  letI : Algebra.Smooth A Γ(X.left, U) :=
    RingHom.smooth_algebraMap.mp (sectionScalarMap_smooth X U hU)
  let res : globalRing X →ₐ[A] Γ(X.left, U) := {
    __ := (X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
    commutes' := fun _ => rfl }
  obtain ⟨t, ht⟩ := haff Γ(X.left, U) (res.comp (affineOverHomEquiv R X f)) j
  exact ⟨U, hxU, t, ht.symm⟩

/-- Flat-section gluing derives entire global generator divisions on
every smooth scheme. Global sections are not assumed a smooth algebra. -/
theorem centerCondition (hπ : π ≠ 0)
    (X : Over (Base (A := A))) [Smooth X.hom]
    (haff : ∀ (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S]
      (φ : R →ₐ[A] S), AffineDilatation.CenterCondition A R π g φ)
    (f : X ⟶ AffineEtaleReduction.affine (A := A) R) :
    AffineDilatation.CenterCondition A R π g (affineOverHomEquiv R X f) := by
  intro j
  obtain ⟨t, ht, _⟩ := AffineDilatation.existsUnique_globalDivision X π hπ _
    (locallyDivisible R g π X haff f j)
  exact ⟨t, ht.symm⟩

omit [IsDomain A] in
/-- Postcomposition coordinates for the exact affine map on every scheme. -/
theorem coordinates_postcompose {U : Type u} [CommRing U] [Algebra A U]
    (X : Over (Base (A := A))) (φ : R →ₐ[A] U)
    (h : X ⟶ AffineEtaleReduction.affine (A := A) U) :
    affineOverHomEquiv R X (h ≫ AffineEtaleReduction.affineMap φ) =
      (affineOverHomEquiv U X h).comp φ := by
  apply AlgHom.ext
  intro r
  exact congrArg (fun ψ : CommRingCat.of R ⟶ globalRing X => ψ r)
    (globalHomEquiv_spec_comp X.left (CommRingCat.of R) (CommRingCat.of U) h.left
      (CommRingCat.ofHom φ.toRingHom))

variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

/-- Smooth affine restrictions and flat-section gluing construct
all saturated factors. The finite index is preserved. No centre or gluing
certificate is supplied by a source application. -/
theorem existsUnique_lift (hπ : π ≠ 0)
    (haff : ∀ (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S]
      (φ : R →ₐ[A] S), AffineDilatation.CenterCondition A R π g φ)
    (X : Over (Base (A := A))) [Smooth X.hom]
    (f : X ⟶ AffineEtaleReduction.affine (A := A) R) :
    ∃! h : X ⟶ AffineEtaleReduction.affine (A := A) (AffineDilatation.Ring A F R π g),
      h ≫ AffineEtaleReduction.affineMap (AffineDilatation.comparison A F R π g) = f := by
  letI := globalRing_isTorsionFree X
  obtain ⟨h, hh, uh⟩ := AffineDilatation.existsUnique_lift A F R π g hπ
    (affineOverHomEquiv R X f) (centerCondition R g π hπ X haff f)
  let e := affineOverHomEquiv (AffineDilatation.Ring A F R π g) X
  refine ⟨e.symm h, ?_, ?_⟩
  · apply (affineOverHomEquiv R X).injective
    rw [coordinates_postcompose, Equiv.apply_symm_apply, hh]
  · intro h' hh'
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply uh
    rw [← coordinates_postcompose, hh']

end LocalDensityMass.SmoothSchemeCenterFactorization

namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A) (F : Type u) [Field F]
  [Algebra A F] [IsFractionRing A F] (k : Type u) [Field k] [Algebra A k]
  (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)
local instance smoothClosureScalars : Algebra A (AlgebraicClosure k) :=
  ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
local instance smoothResidueScalars : Algebra k (AlgebraicClosure k) := AlgebraicClosure.instAlgebra k
local instance smoothClosureAction : SMul A (AlgebraicClosure k) := Algebra.toSMul
local instance smoothResidueAction : SMul k (AlgebraicClosure k) := Algebra.toSMul
local instance smoothClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance smoothSchemeCoordinateCommRing : CommRing (CoordinateRing H F) := Ideal.Quotient.commRing _

include hk in
/-- All smooth schemes lift uniquely through the FIRST specialized
full-centre step. The affine centre theorem constructs the local condition. -/
theorem existsUnique_smoothSchemeLift (π : A) (hπ : Irreducible π)
    (X : Over (Base (A := A))) [Smooth X.hom]
    (f : X ⟶ AffineEtaleReduction.affine (A := A) (CoordinateRing H F)) :
    ∃! h : X ⟶ AffineEtaleReduction.affine (A := A) (Ring H F k (AlgebraicClosure k) π),
      h ≫ AffineEtaleReduction.affineMap (AffineDilatation.comparison A F
        (CoordinateRing H F) π (generators H F k (AlgebraicClosure k))) = f := by
  have h := SmoothSchemeCenterFactorization.existsUnique_lift (CoordinateRing H F)
    (generators H F k (AlgebraicClosure k)) π F hπ.ne_zero
    (fun S _ _ _ φ => smoothTest_centerCondition H F k hk π hπ φ) X f
  exact h

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation

namespace LocalDensityMass.AffineEtaleReduction.Chain
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k : Type u) [Field k] [Algebra A k] [Fintype k]
variable (hk : Function.Surjective (algebraMap A k)) (π : A) (hπ : Irreducible π)
variable (hr : RingHom.ker (algebraMap A k) = maximalIdeal A)
local instance smoothClosureScalars : Algebra A (AlgebraicClosure k) :=
  ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
local instance smoothResidueScalars : Algebra k (AlgebraicClosure k) := AlgebraicClosure.instAlgebra k
local instance smoothClosureAction : SMul A (AlgebraicClosure k) := Algebra.toSMul
local instance smoothResidueAction : SMul k (AlgebraicClosure k) := Algebra.toSMul
local instance smoothClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance smoothClosureAlgebraic : Algebra.IsAlgebraic k (AlgebraicClosure k) :=
  AlgebraicClosure.isAlgebraic k
variable (G : GroupAlgebra A)

/-- Each full-centre saturated group step has the entire smooth-scheme
unique lifting property. No affine or finite-type restriction on X. -/
theorem existsUnique_smoothScheme_stepLift
    (X : Over (NaiveOrthogonal.Base (A := A))) [Smooth X.hom]
    (f : X ⟶ affine (A := A) G.carrier) :
    ∃! h : X ⟶ affine (A := A)
      (step F k (AlgebraicClosure k) hk π (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G).carrier,
      h ≫ affineMap (stepMap F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G) = f := by
  have h := SmoothSchemeCenterFactorization.existsUnique_lift G.carrier
    (Dilatation.generators (A := A) G.carrier k (AlgebraicClosure k)) π F hπ.ne_zero
    (fun S _ _ _ φ => SmoothTestCenterFactorization.centerCondition G.carrier k hr π hπ φ) X f
  exact h

/-- Local section factors and their uniqueness compose through every
finite chain, retaining the scheme comparison/zero stage/empty tests. -/
theorem existsUnique_smoothScheme_chainLift (m : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := A))) [Smooth X.hom]
    (f : X ⟶ affine (A := A) G.carrier) :
    ∃! h : X ⟶ affine (A := A)
      (stage F k (AlgebraicClosure k) hk π (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G m).carrier,
      h ≫ comparison F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G m = f := by
  induction m with
  | zero =>
    have hc : comparison F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G 0 =
        (𝟙 (affine (A := A) G.carrier)) :=
      comparison_zero F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G
    refine ⟨f, ?_, ?_⟩
    · exact (congrArg (fun q : affine (A := A) G.carrier ⟶ affine (A := A) G.carrier =>
        f ≫ q) hc).trans (Category.comp_id f)
    · intro h hh
      let t : X ⟶ affine (A := A) G.carrier := h
      have ht : t ≫ (𝟙 (affine (A := A) G.carrier)) = f :=
        (congrArg (fun q : affine (A := A) G.carrier ⟶ affine (A := A) G.carrier =>
          t ≫ q) hc).symm.trans hh
      exact (Category.comp_id t).symm.trans ht
  | succ m ih =>
    obtain ⟨ψ, hψ, uψ⟩ := ih
    let B := stage F k (AlgebraicClosure k) hk π
      (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G m
    let C := step F k (AlgebraicClosure k) hk π
      (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero B
    let p : affine (A := A) C.carrier ⟶ affine (A := A) B.carrier :=
      affineMap (stepMap F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero B)
    let c : affine (A := A) B.carrier ⟶ affine (A := A) G.carrier :=
      comparison F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G m
    have hc : (comparison F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G (m + 1) :
        affine (A := A) C.carrier ⟶ affine (A := A) G.carrier) = p ≫ c :=
      comparison_succ F k (AlgebraicClosure k) hk π
        (hr.trans hπ.maximalIdeal_eq) hπ.ne_zero G m
    obtain ⟨h, hh, uh⟩ := existsUnique_smoothScheme_stepLift F k hk π hπ hr B X ψ
    refine ⟨h, ?_, ?_⟩
    · have he : h ≫ (p ≫ c) = f :=
        (Category.assoc h p c).symm.trans
          ((congrArg (fun q : X ⟶ affine (A := A) B.carrier => q ≫ c) hh).trans hψ)
      exact (congrArg (fun q : affine (A := A) C.carrier ⟶ affine (A := A) G.carrier =>
        h ≫ q) hc).trans he
    · intro h' hh'
      apply uh
      apply uψ
      let t : X ⟶ affine (A := A) C.carrier := h'
      have ht : t ≫ (p ≫ c) = f :=
        (congrArg (fun q : affine (A := A) C.carrier ⟶ affine (A := A) G.carrier =>
          t ≫ q) hc).symm.trans hh'
      exact (Category.assoc t p c).trans ht

end LocalDensityMass.AffineEtaleReduction.Chain
