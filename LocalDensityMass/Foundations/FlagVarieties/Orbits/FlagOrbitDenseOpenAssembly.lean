import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitPrincipalOpen
import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitFiniteClosure

/-! Nonaffine dense-open assembly from explicit affine normalizations.
The chart embeddings remain a hypothesis, not a proved normalization theorem. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.DenseOpenAssembly
variable {k : Type u} [Field k]

/-- The affine chart retains the structural map to Spec k. -/
def affineChart (Z : Over (NaiveOrthogonal.Base (A := k))) (V : Z.left.affineOpens) :
    Over (NaiveOrthogonal.Base (A := k)) := Over.mk (V.1.ι ≫ Z.hom)

/-- Explicit integral polynomial embeddings into the whole chart Gamma rings.
This predicate has no dimension, dense-open equality or closedness field. -/
def HasAffinePolynomialEmbeddings (Z : Over (NaiveOrthogonal.Base (A := k))) : Prop :=
  ∀ V : Z.left.affineOpens, (V.1 : Set Z.left).Nonempty →
    ∃ n : ℕ, ∃ g : MvPolynomial (Fin n) k →ₐ[k] NaiveOrthogonal.globalRing (affineChart Z V),
      Function.Injective g ∧ g.toRingHom.IsIntegral

variable [IsAlgClosed k]
/-- Gamma-Spec transport proves open dimension equality for this affine Scheme.
The supplied embedding is explicit and refers to its Gamma algebra. -/
theorem affine_open_eq (Z : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine Z.left] [IsIntegral Z.left]
    (n : ℕ) (g : MvPolynomial (Fin n) k →ₐ[k] NaiveOrthogonal.globalRing Z)
    (hg : Function.Injective g) (hi : g.toRingHom.IsIntegral)
    (U : Z.left.Opens) (hU : (U : Set Z.left).Nonempty) :
    topologicalKrullDim U.toScheme = topologicalKrullDim Z.left := by
  let e := Z.left.isoSpec.hom.homeomorph
  let W : (Spec (CommRingCat.of (NaiveOrthogonal.globalRing Z))).Opens :=
    ⟨e.symm ⁻¹' U,e.symm.continuous.isOpen_preimage _ U.isOpen⟩
  have hW : (W : Set (Spec (CommRingCat.of (NaiveOrthogonal.globalRing Z)))).Nonempty := by
    obtain ⟨x,hx⟩ := hU
    exact ⟨e x,by change e.symm (e x) ∈ U; rwa [e.symm_apply_apply]⟩
  let eu : U.toScheme ≃ₜ W.toScheme := e.subtype (fun x => by
    change x ∈ U ↔ e.symm (e x) ∈ U
    rw [e.symm_apply_apply])
  exact (eu.isHomeomorph.topologicalKrullDim_eq _).trans
    ((PrincipalOpenDimension.open_dimension_eq_of_embedding n g hg hi W hW).trans
      (e.isHomeomorph.topologicalKrullDim_eq _).symm)

/-- Nonempty affine charts meet the open in an integral Scheme. Their exact
normalization data therefore give equality of the whole nonaffine dimensions. -/
theorem global_open_eq (Z : Over (NaiveOrthogonal.Base (A := k))) [IsIntegral Z.left]
    (hN : HasAffinePolynomialEmbeddings Z) (U : Z.left.Opens)
    (hU : (U : Set Z.left).Nonempty) :
    topologicalKrullDim U.toScheme = topologicalKrullDim Z.left := by
  refine le_antisymm U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le ?_
  apply OpenChartDimension.le_of_affine_basis Z.left
  intro V
  by_cases hV : (V.1 : Set Z.left).Nonempty
  · letI : Nonempty V.1.toScheme := ⟨⟨hV.choose,hV.choose_spec⟩⟩
    letI : IsIntegral V.1.toScheme := isIntegral_of_isOpenImmersion V.1.ι
    letI : IsAffine (affineChart Z V).left := V.2
    letI : IsIntegral (affineChart Z V).left := by
      change IsIntegral V.1.toScheme
      infer_instance
    obtain ⟨n,g,hg,hi⟩ := hN V hV
    let W : V.1.toScheme.Opens := V.1.ι ⁻¹ᵁ U
    have hW : (W : Set V.1.toScheme).Nonempty := by
      obtain ⟨x,hx⟩ := (IrreducibleSpace.isIrreducible_univ Z.left).2
        (U : Set Z.left) (V.1 : Set Z.left) U.isOpen V.1.isOpen
        (by simpa using hU) (by simpa using hV)
      exact ⟨⟨x,hx.2.2⟩,hx.2.1⟩
    have hd := affine_open_eq (affineChart Z V) n g hg hi W hW
    let j : W.toScheme ⟶ U.toScheme := V.1.ι.resLE U W le_rfl
    letI : IsOpenImmersion (j ≫ U.ι) := by
      change IsOpenImmersion (V.1.ι.resLE U W le_rfl ≫ U.ι)
      rw [Scheme.Hom.resLE_comp_ι]
      infer_instance
    letI : IsOpenImmersion j := IsOpenImmersion.of_comp j U.ι
    exact hd.symm.trans_le j.isOpenEmbedding.isInducing.topologicalKrullDim_le
  · letI : IsEmpty V.1.toScheme := ⟨fun x => hV ⟨x.val,x.property⟩⟩
    apply iSup_le
    intro chain
    obtain ⟨x,-⟩ := (chain 0).isIrreducible.nonempty
    exact isEmptyElim x
end LocalDensityMass.DenseOpenAssembly

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]

open SubspaceGraphChart Module Opposite
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {X Y Z : Over (NaiveOrthogonal.Base (A := K))}

variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (Module.finrank K (s.get t))) ⊕ (Fin (Module.finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))


local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))



attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group



/-- CONDITIONAL assembly for the same C and O. The affine
normalization embeddings remain an explicit hypothesis and are not proved here. -/
theorem quotientFieldFlagOrbitClosure_dimension_eq_orbit_of_affine_embeddings
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hN : DenseOpenAssembly.HasAffinePolynomialEmbeddings
      (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q)) :
    topologicalKrullDim (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q).left =
      topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left := by
  let C := L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q
  let O := L.quotientFieldFlagOrbitScheme D m hm K s bs q
  let U : C.left.Opens := ReducedLocallyClosedImage.openPart
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
    (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)
  letI : IsIntegral C.left := L.quotientFieldFlagOrbitClosure_integral D m hm K s bs q
  letI : IsIntegral O.left := L.quotientFieldFlagOrbitScheme_integral D m hm K s bs q
  have hU : (U : Set C.left).Nonempty := by
    let x : O.left := Classical.arbitrary O.left
    exact ⟨x.val,x.property⟩
  exact (DenseOpenAssembly.global_open_eq C hN U hU).symm

/-- CONDITIONAL strict boundary-vs-orbit drop for the same schemes.
No normalization premise is discharged and no Borel is substituted. -/
theorem quotientFieldFlagOrbitBoundary_dimension_lt_orbit_of_affine_embeddings
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hN : DenseOpenAssembly.HasAffinePolynomialEmbeddings
      (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q)) :
    topologicalKrullDim (L.quotientFieldFlagOrbitBoundaryScheme D m hm K s bs q).left <
      topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left :=
  (L.quotientFieldFlagOrbitBoundary_dimension_lt_closure D m hm K s bs q).trans_eq
    (L.quotientFieldFlagOrbitClosure_dimension_eq_orbit_of_affine_embeddings D m hm K s bs q hN)
end LocalDensityMass.BasedLattice
