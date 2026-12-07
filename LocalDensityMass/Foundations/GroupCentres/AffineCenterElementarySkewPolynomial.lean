import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveSkewPolynomialEquiv
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryPrimitiveSkewFree
import LocalDensityMass.Foundations.Unipotence.FiniteAdditiveProductCoordinates

/-! Same constructed source chooses its finite skew basis and constructs
polynomial coordinates and a group iso to the finite Ga product. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]
  (hG : SchemeLinear.IsUnipotent G)
local instance polynomialSourceHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance polynomialSourceAlgebra : Algebra κ (centralElementaryGamma G) :=
  (centralElementaryHopf G).toHopfAlgebraStruct.toBialgebra.toAlgebra
local instance polynomialSourceAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance polynomialSourceGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance polynomialSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

variable {n : ℕ} (b : @Module.Basis (Fin n) (SkewPolynomial κ)
  (centralPrimitives G) inferInstance inferInstance
    (centralPrimitiveSkewModule G))

/-- Polynomial algebra equivalence from a skew basis. -/
def centralPolynomialEquiv :
    MvPolynomial (Fin n) κ ≃ₐ[κ] centralElementaryGamma G :=
  (PrimitiveSkewPolynomialEquiv.algebraEquiv (k := κ) (R := centralElementaryGamma G) b).symm.trans
    (centralEnvelopingEvaluationEquiv G hG)

include hG in
theorem centralPolynomialEquiv_X (i : Fin n) :
    centralPolynomialEquiv G hG b (MvPolynomial.X i) =
      (b i : centralElementaryGamma G) := by
  change centralEnvelopingEvaluation G
    ((PrimitiveSkewPolynomialEquiv.algebraEquiv (k := κ) (R := centralElementaryGamma G) b).symm (MvPolynomial.X i)) = _
  exact (congrArg (centralEnvelopingEvaluation G)
    (PrimitiveSkewPolynomialEquiv.algebraEquiv_symm_X
      (k := κ) (R := centralElementaryGamma G) b i)).trans
        (centralEnvelopingEvaluation_generator G (b i))

include hG in
/-- Entire coproduct in the constructed polynomial coordinates. -/
theorem centralPolynomialEquiv_delta :
    (Bialgebra.comulAlgHom κ (centralElementaryGamma G)).comp
      (centralPolynomialEquiv G hG b).toAlgHom =
        (Algebra.TensorProduct.map (centralPolynomialEquiv G hG b).toAlgHom
          (centralPolynomialEquiv G hG b).toAlgHom).comp
            (PrimitiveSkewPolynomialEquiv.polynomialDelta (I := Fin n) (k := κ)) := by
  apply MvPolynomial.algHom_ext
  intro i
  let e := centralPolynomialEquiv G hG b
  let t : MvPolynomial (Fin n) κ ⊗[κ] MvPolynomial (Fin n) κ →ₐ[κ]
      (centralElementaryGamma G) ⊗[κ]
        (centralElementaryGamma G) :=
    Algebra.TensorProduct.map e.toAlgHom e.toAlgHom
  change (Bialgebra.comulAlgHom κ (centralElementaryGamma G))
    (e (MvPolynomial.X i)) = t ((PrimitiveSkewPolynomialEquiv.polynomialDelta (k := κ)) (MvPolynomial.X i))
  have hx : e (MvPolynomial.X i) = (b i : centralElementaryGamma G) :=
    centralPolynomialEquiv_X G hG b i
  have hleft : t (1 ⊗ₜ[κ] MvPolynomial.X i) =
      1 ⊗ₜ[κ] (b i : centralElementaryGamma G) :=
    (Algebra.TensorProduct.map_tmul e.toAlgHom e.toAlgHom 1 (MvPolynomial.X i)).trans
      (congrArg₂ (fun x y : centralElementaryGamma G => x ⊗ₜ[κ] y)
        e.map_one hx)
  have hright : t (MvPolynomial.X i ⊗ₜ[κ] 1) =
      (b i : centralElementaryGamma G) ⊗ₜ[κ] 1 :=
    (Algebra.TensorProduct.map_tmul e.toAlgHom e.toAlgHom (MvPolynomial.X i) 1).trans
      (congrArg₂ (fun x y : centralElementaryGamma G => x ⊗ₜ[κ] y)
        hx e.map_one)
  have ht := (t.map_add (1 ⊗ₜ[κ] MvPolynomial.X i) (MvPolynomial.X i ⊗ₜ[κ] 1)).trans
    (congrArg₂ (fun x y : (centralElementaryGamma G) ⊗[κ]
      (centralElementaryGamma G) => x+y) hleft hright)
  have hp : (PrimitiveSkewPolynomialEquiv.polynomialDelta (k := κ)) (MvPolynomial.X i) =
      1 ⊗ₜ[κ] MvPolynomial.X i + MvPolynomial.X i ⊗ₜ[κ] 1 :=
    MvPolynomial.aeval_X (fun j : Fin n => 1 ⊗ₜ[κ] MvPolynomial.X j + MvPolynomial.X j ⊗ₜ[κ] 1) i
  exact ((congrArg (Bialgebra.comulAlgHom κ (centralElementaryGamma G)) hx).trans
    (b i).property.comul_eq_tmul_add_tmul).trans
      (ht.symm.trans ((congrArg t hp).symm))

include hG in
/-- Entire counit in the same polynomial coordinates. -/
theorem centralPolynomialEquiv_epsilon :
    (Bialgebra.counitAlgHom κ (centralElementaryGamma G)).comp
      (centralPolynomialEquiv G hG b).toAlgHom =
        PrimitiveSkewPolynomialEquiv.polynomialEpsilon (I := Fin n) (k := κ) := by
  apply MvPolynomial.algHom_ext
  intro i
  have he := (congrArg (Bialgebra.counitAlgHom κ (centralElementaryGamma G))
    (centralPolynomialEquiv_X G hG b i)).trans (b i).property.counit_eq_zero
  exact he.trans (MvPolynomial.aeval_X (fun _ : Fin n => (0 : κ)) i).symm

/-- Base-field scheme iso to the categorical finite Ga product. -/
def centralAdditiveProductIso :
    centralElementaryObject G ≅ FiniteAdditiveProductCoordinates.object κ n :=
  ((ComponentAffine.globalIso (centralElementaryObject G)).trans
    (ComponentAffine.algebraIso (centralPolynomialEquiv G hG b))).trans
      (FiniteAdditiveProductCoordinates.iso κ n).symm

include hG in
theorem centralAdditiveProductIso_projection (i : Fin n) :
    (centralAdditiveProductIso G hG b).hom ≫
      Pi.π (FiniteAdditiveProductCoordinates.factors κ n) i =
        centralPrimitiveMap G (b i) := by
  change ((ComponentAffine.globalIso (centralElementaryObject G)).hom ≫
    AffineEtaleReduction.affineMap (centralPolynomialEquiv G hG b).toAlgHom) ≫
    (FiniteAdditiveProductCoordinates.iso κ n).inv ≫ Pi.π _ i = _
  rw [Category.assoc,FiniteAdditiveProductCoordinates.iso_inv_projection]
  change (ComponentAffine.globalIso (centralElementaryObject G)).hom ≫
    AffineEtaleReduction.affineMap _ ≫ FiniteAdditiveProductCoordinates.projection κ n i = _
  apply congrArg (fun f => (ComponentAffine.globalIso (centralElementaryObject G)).hom ≫ f)
  let g := (centralPolynomialEquiv G hG b).toAlgHom
  let f : AdditiveGroupScheme.Ring κ →ₐ[κ] MvPolynomial (Fin n) κ :=
    MvPolynomial.aeval (fun _ => MvPolynomial.X i)
  have hf : g.comp f = AffinePrimitiveAdditiveMap.coordinateMap
      (centralElementaryGamma G) (b i) := by
    apply MvPolynomial.algHom_ext
    intro j
    have he : g (f (MvPolynomial.X j)) = (b i : centralElementaryGamma G) :=
      (congrArg g (MvPolynomial.aeval_X (fun _ : AdditiveGroupScheme.Index => MvPolynomial.X i) j)).trans
        (centralPolynomialEquiv_X G hG b i)
    exact he.trans (MvPolynomial.aeval_X
      (fun _ : AdditiveGroupScheme.Index => (b i : centralElementaryGamma G)) j).symm
  exact (AffineEtaleReduction.affineMap_comp f g).symm.trans
    (congrArg (fun h : AdditiveGroupScheme.Ring κ →ₐ[κ]
      centralElementaryGamma G => AffineEtaleReduction.affineMap h) hf)

include hG in
/-- Both group directions;group preservation is proved through every
projection and primitive character, not transported as a premise. -/
theorem centralAdditiveProductIso_group :
    letI target := ProductGroup.groupObject (FiniteAdditiveProductCoordinates.factors κ n)
    IsMonHom (centralAdditiveProductIso G hG b).hom ∧
      IsMonHom (centralAdditiveProductIso G hG b).inv := by
  letI target := ProductGroup.groupObject (FiniteAdditiveProductCoordinates.factors κ n)
  let cs : Fin n → (centralElementaryObject G ⟶ AdditiveGroupScheme.object κ) :=
    fun i => centralPrimitiveMap G (b i)
  letI (i : Fin n) : IsMonHom (cs i) :=
    centralPrimitiveMap_isMonHom G (b i) (b i).property
  have he : (centralAdditiveProductIso G hG b).hom = Pi.lift cs := by
    apply Pi.hom_ext
    intro i
    exact (centralAdditiveProductIso_projection G hG b i).trans
      (Pi.lift_comp_π cs i).symm
  have hh : IsMonHom (centralAdditiveProductIso G hG b).hom := by
    rw [he]
    exact ProductGroup.lift_isMonHom _ cs
  letI := hh
  exact ⟨hh,CategoryTheory.instIsMonHomInvOfHom _⟩

include hG in
/-- Same constructed full inputs choose finite skew basis and
produce both algebra inverses and the polynomial coordinate equivalence. -/
theorem central_exists_polynomial_equiv :
    ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) κ ≃ₐ[κ] centralElementaryGamma G) := by
  obtain ⟨n,⟨b⟩⟩ := centralPrimitiveSkew_exists_basis G hG
  exact ⟨n,⟨centralPolynomialEquiv G hG b⟩⟩

include hG in
/-- Milne14.54 for same constructed E, with base-field scheme iso and
both group morphisms. Zero rank retained. No classification/basis certificate. -/
theorem central_exists_additiveProduct_group_iso :
    ∃ n : ℕ, ∃ e : centralElementaryObject G ≅
      FiniteAdditiveProductCoordinates.object κ n,
      letI target := ProductGroup.groupObject (FiniteAdditiveProductCoordinates.factors κ n)
      IsMonHom e.hom ∧ IsMonHom e.inv := by
  obtain ⟨n,⟨b⟩⟩ := centralPrimitiveSkew_exists_basis G hG
  exact ⟨n,centralAdditiveProductIso G hG b,
    centralAdditiveProductIso_group G hG b⟩

end LocalDensityMass.AffineCenter
