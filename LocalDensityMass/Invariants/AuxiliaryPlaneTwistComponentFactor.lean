import LocalDensityMass.Invariants.HyperbolicResidueEvaluation
import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentMapCore
import LocalDensityMass.Geometry.Components.RationalDescent.FiniteEtaleComponentQuotient

/-! In Lemma 7.9 (`lem:auxiliary-plane-twist`), the ordered extension transports
the relation on the reduced-kernel components. The normalized plane reflections
then evaluate the relation in the ambient group. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Matrix
open scoped BigOperators CategoryTheory.Obj CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice AffineEtaleReduction NaiveOrthogonal

universe u

attribute [local instance] Over.cartesianMonoidalCategory

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

variable {A F κ : Type u} [commRingA : CommRing A] [domainA : IsDomain A]
  [dvrA : IsDiscreteValuationRing A] [completeA : IsAdicComplete (maximalIdeal A) A]
  [charZeroA : CharZero A] [fieldF : Field F] [algebraAF : Algebra A F]
  [fractionF : IsFractionRing A F] [fieldκ : Field κ] [finiteκ : Fintype κ]
  [charTwoκ : CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local notation "Bound(" K ", " i ")" =>
  (@BasedLattice.geometricDilatationStage_identityDefect A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D 0 ≤ i)
local notation "Stage(" K ", " i ")" =>
  affine (A := A) (GroupAlgebra.carrier (BasedLattice.geometricDilatationStage K D i))
local notation "Res(" K ", " i ")" =>
  (@BasedLattice.componentResidueObject A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i)
local notation "U(" K ", " i ", " h ")" =>
  (@BasedLattice.residualReducedKernelObject A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "Incl(" K ", " i ", " h ")" =>
  (@BasedLattice.residualReducedKernelSourceInclusion A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "UG(" K ", " i ", " h ")" =>
  (@BasedLattice.residualReducedKernelGroup A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "Family(" t ")" =>
  (@multiHyperbolicSum A F κ commRingA domainA dvrA charZeroA fieldF algebraAF fractionF
    fieldκ finiteκ charTwoκ n _ D L t)
local notation "XBase" => Over (NaiveOrthogonal.Base (A := κ))
local notation "Hom(" X ", " Y ")" => (@Quiver.Hom XBase _ X Y)
local notation "FamilyArrow(" t ", " i ", " j ", " hi ")" =>
  (@hyperbolicFamily_residueExtension A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ n D L _ t i j hi)
local notation "P(" K ", " i ", " h ")" =>
  (@BasedLattice.reducedKernelComponentInvariantScheme A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "C(" K ", " i ")" =>
  (@BasedLattice.componentTargetObject A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i)
local notation "AMap(" K ", " i ")" =>
  (@BasedLattice.residueComponentGroupMap A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i)
local notation "PMap(" K ", " i ", " h ")" =>
  (@BasedLattice.reducedKernelComponentProjection A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "BMap(" K ", " i ", " h ")" =>
  (@BasedLattice.reducedKernelComponentsToAmbient A F κ commRingA domainA dvrA completeA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ _ K D i h)
local notation "Reduction" => Spec.map (CommRingCat.ofHom D.reduction)
local notation "X" => affine (A := κ) κ

/-- The ordered reduced-kernel extension consists of a morphism satisfying the
inclusion triangle and the group law. Its construction is given by the empty
and successor equations. -/
def TwistOrderedKernelExtension : Prop :=
  ∀ (k : ℕ) (t : Fin k → ℕ) (i j : ℕ) (hi : Bound(L, i))
    (hj : Bound(Family(t), j)),
    let M := Family(t)
    letI := UG(L, i, hi)
    letI := UG(M, j, hj)
    ∃ f : Hom(U(L, i, hi), U(M, j, hj)),
      f ≫ Incl(M, j, hj) =
        Incl(L, i, hi) ≫ hyperbolicFamily_residueExtension D L t i j hi ∧ IsMonHom f

-- The map on reduced-kernel component schemes is obtained by the universal
-- quotient of the reduced kernel, not by the ambient relation calculation.
section Terminal

attribute [local irreducible] BasedLattice.residualReducedKernelObject
  BasedLattice.residualReducedKernelSourceInclusion
  BasedLattice.geometricDilatationStage_identityDefect BasedLattice.multiHyperbolicSum

variable {k : ℕ} (t : Fin k → ℕ) (i j : ℕ)

local notation "M" =>
  (@multiHyperbolicSum A F κ commRingA domainA dvrA charZeroA fieldF algebraAF fractionF
    fieldκ finiteκ charTwoκ n k D L t)
local notation "BoundL" =>
  (@BasedLattice.geometricDilatationStage_identityDefect A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ n L D 0 ≤ i)
local notation "BoundM" =>
  (@BasedLattice.geometricDilatationStage_identityDefect A F κ commRingA domainA dvrA
    charZeroA fieldF algebraAF fractionF fieldκ finiteκ charTwoκ (n + 2 * k) M D 0 ≤ j)
local notation "aL" => AMap(L, i)
local notation "aM" => AMap(M, j)


-- Factor the ordered morphism and the ambient comparison separately, before
-- any reflection labels enter the calculation.
set_option diagnostics true in
theorem orderedKernelComponentFactor (hi : BoundL) (hj : BoundM)
    (v : Hom(U(L, i, hi), U(M, j, hj)))
    (hvMon :
      letI := UG(L, i, hi)
      letI := UG(M, j, hj)
      IsMonHom v) :
    letI := L.reducedKernelComponentTargetGroup D i hi
    letI := (M).reducedKernelComponentTargetGroup D j hj
    ∃ f : Hom(P(L, i, hi), P(M, j, hj)),
      PMap(L, i, hi) ≫ f = v ≫ PMap(M, j, hj) ∧ IsMonHom f := by
  letI : GrpObj (U(L, i, hi)) := UG(L, i, hi)
  letI : GrpObj (U(M, j, hj)) := UG(M, j, hj)
  letI : IsMonHom v := hvMon
  letI : GrpObj (P(L, i, hi)) := L.reducedKernelComponentTargetGroup D i hi
  letI : GrpObj (P(M, j, hj)) := (M).reducedKernelComponentTargetGroup D j hj
  let B := (M).reducedKernelComponentInvariantAlgebra D j hj
  letI : GrpObj (affine (A := κ) B) := (M).reducedKernelComponentTargetGroup D j hj
  let hB := (M).reducedKernelComponentInvariant_finiteEtale D j hj
  letI : Module.Finite κ B := hB.1
  letI : Algebra.Etale κ B := hB.2
  let p : Hom(U(M, j, hj), affine (A := κ) B) := PMap(M, j, hj)
  letI : IsMonHom p := (M).reducedKernelComponentProjection_isMonHom D j hj
  let w : Hom(U(L, i, hi), affine (A := κ) B) := v ≫ p
  letI : IsMonHom w := CategoryTheory.instIsMonHomComp v p
  obtain ⟨f, hf, _⟩ :=
    L.reducedKernelComponentAffine_group_existsUnique (T := B) D i hi w
  exact ⟨f, hf⟩

theorem orderedAmbientComponentFactor (hi : BoundL) :
    ∃ g : Hom(C(L, i), C(M, j)), aL ≫ g = FamilyArrow(t, i, j, hi) ≫ aM := by
  letI := L.componentResidueRingAlgebra D i
  let B := (M).invariantComponentAlgebra D j
  let hB := (M).invariantComponentAlgebra_finiteEtale D j
  letI : Module.Finite κ B := hB.1
  letI : Algebra.Etale κ B := hB.2
  let w : Hom(affine (A := κ) (L.componentResidueRing D i), affine (A := κ) B) :=
    FamilyArrow(t, i, j, hi) ≫ aM
  let φ : B →ₐ[κ] L.componentResidueRing D i := coordinates B w
  let ψ : B →ₐ[κ] L.invariantComponentAlgebra D i :=
    L.residueFiniteEtaleFactor D i B φ
  have hψ : (L.residueComponentCoordinateMap D i).comp
      ψ = φ := L.residueFiniteEtaleFactor_comp D i B φ
  refine ⟨affineMap ψ, ?_⟩
  change affineMap (L.residueComponentCoordinateMap D i) ≫ affineMap ψ = w
  rw [← affineMap_comp, hψ]
  exact affineMap_coordinates B w

-- The conclusion follows by a diagram chase on the reduced-kernel components.
private theorem cancelKernelSquare {Cat : Type*} [Category Cat]
    {U₁ U₂ P₁ P₂ R₁ R₂ C₁ C₂ : Cat}
    (p₁ : U₁ ⟶ P₁) (p₂ : U₂ ⟶ P₂) [Epi p₁]
    (i₁ : U₁ ⟶ R₁) (i₂ : U₂ ⟶ R₂)
    (b₁ : P₁ ⟶ C₁) (b₂ : P₂ ⟶ C₂)
    (a₁ : R₁ ⟶ C₁) (a₂ : R₂ ⟶ C₂)
    (v : U₁ ⟶ U₂) (f : P₁ ⟶ P₂) (g : C₁ ⟶ C₂) (r : R₁ ⟶ R₂)
    (hv : v ≫ i₂ = i₁ ≫ r) (hf : p₁ ≫ f = v ≫ p₂)
    (hg : a₁ ≫ g = r ≫ a₂)
    (hL : p₁ ≫ b₁ = i₁ ≫ a₁) (hM : p₂ ≫ b₂ = i₂ ≫ a₂) :
    f ≫ b₂ = b₁ ≫ g := by
  apply (cancel_epi p₁).mp
  calc
    _ = v ≫ (p₂ ≫ b₂) := by rw [← Category.assoc, hf, Category.assoc]
    _ = i₁ ≫ (r ≫ a₂) := by rw [hM, ← Category.assoc, hv, Category.assoc]
    _ = _ := by rw [← hg, ← Category.assoc, ← hL, Category.assoc]

theorem orderedComponentSquare (hi : BoundL) (hj : BoundM)
    (v : Hom(U(L, i, hi), U(M, j, hj)))
    (f : Hom(P(L, i, hi), P(M, j, hj)))
    (g : Hom(C(L, i), C(M, j)))
    (hv : v ≫ Incl(M, j, hj) = Incl(L, i, hi) ≫ FamilyArrow(t, i, j, hi))
    (hf : PMap(L, i, hi) ≫ f = v ≫ PMap(M, j, hj)) (hg : aL ≫ g = FamilyArrow(t, i, j, hi) ≫ aM) :
    f ≫ BMap(M, j, hj) = BMap(L, i, hi) ≫ g := by
  let p : Hom(U(L, i, hi), P(L, i, hi)) := PMap(L, i, hi)
  let q : Hom(U(M, j, hj), P(M, j, hj)) := PMap(M, j, hj)
  let b : Hom(P(L, i, hi), C(L, i)) := BMap(L, i, hi)
  let c : Hom(P(M, j, hj), C(M, j)) := BMap(M, j, hj)
  let r : Hom(Res(L, i), Res(M, j)) := FamilyArrow(t, i, j, hi)
  letI : Flat p.left := L.reducedKernelComponentProjection_flat D i hi
  letI : Surjective p.left := L.reducedKernelComponentProjection_surjective D i hi
  letI : Epi p.left := Flat.epi_of_flat_of_surjective p.left
  letI : Epi p := Over.epi_of_epi_left p
  have hL : p ≫ b = Incl(L, i, hi) ≫ aL :=
    L.reducedKernelComponentsToAmbient_triangle D i hi
  have hM : q ≫ c = Incl(M, j, hj) ≫ aM :=
    (M).reducedKernelComponentsToAmbient_triangle D j hj
  exact cancelKernelSquare p q (Incl(L, i, hi)) (Incl(M, j, hj)) b c aL aM v f g r hv hf hg hL hM

end Terminal

end LocalDensityMass.Manuscript.Section07
