import LocalDensityMass.Foundations.FlagVarieties.Families.GlobalDomainComparison
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GlobalQuotientComparison

/-! Entire global quotient comparison for every rank and basis. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct
universe u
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


variable (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
open SubspaceGraphChart

open Module
variable (X : Over (NaiveOrthogonal.Base (A := K)))
  (v : X ⟶ basisGluedOver (k := K) (V := L.quotientFieldBorelLineIndex D m hm K → K)
    (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W))))
  (M : X.left.Modules)
  (i : M ⟶ nativeFamilyCarrier (V := L.quotientFieldBorelLineIndex D m hm K → K) X)
  (hv : LocallyPresented v M i)
  {Q : X.left.Modules}
  (π : nativeFamilyCarrier (V := L.quotientFieldBorelLineIndex D m hm K → K) X ⟶ Q)
  (hπ : i ≫ π = 0) (hc : IsColimit (CokernelCofork.ofπ π hπ))

/-- Same whole universal quotient at every rank. -/
abbrev quotientFieldUniversalQuotient := nativeUniversalQuotient v

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
def quotientFieldUniversalProjection : nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X ⟶ nativeUniversalQuotient v :=
  nativeUniversalProjection v

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldUniversal_zero : nativeUniversalInclusion v ≫ nativeUniversalProjection v = 0 :=
  nativeUniversal_zero v

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
def quotientFieldUniversalIsCokernel :
    IsColimit (CokernelCofork.ofπ (nativeUniversalProjection v) (nativeUniversal_zero v)) :=
  nativeUniversalIsCokernel v

include hv in

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldGlobalFamily_quotient_zero : i ≫ nativeUniversalProjection v = 0 :=
  nativeGlobalFamily_quotient_zero v M i hv

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
def quotientFieldGlobalFamilyIsCokernel :
    IsColimit (CokernelCofork.ofπ (nativeUniversalProjection v)
      (nativeGlobalFamily_quotient_zero v M i hv)) :=
  nativeGlobalFamilyIsCokernel v M i hv

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
def quotientFieldGlobalQuotientIso : Q ≅ nativeUniversalQuotient v :=
  nativeGlobalQuotientIso v M i hv π hπ hc

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldGlobalQuotientIso_hom_projection :
    π ≫ (nativeGlobalQuotientIso v M i hv π hπ hc).hom = nativeUniversalProjection v :=
  nativeGlobalQuotientIso_hom_projection v M i hv π hπ hc

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldGlobalQuotientIso_inv_projection :
    nativeUniversalProjection v ≫ (nativeGlobalQuotientIso v M i hv π hπ hc).inv = π :=
  nativeGlobalQuotientIso_inv_projection v M i hv π hπ hc

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldGlobalQuotientIso_unique
    (d : Q ≅ nativeUniversalQuotient v) (hd : π ≫ d.hom = nativeUniversalProjection v) :
    d = nativeGlobalQuotientIso v M i hv π hπ hc :=
  nativeGlobalQuotientIso_unique v M i hv π hπ hc d hd

include hv hπ hc in

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldGlobalQuotientIso_existsUnique :
    ∃! d : Q ≅ nativeUniversalQuotient v, π ≫ d.hom = nativeUniversalProjection v :=
  nativeGlobalQuotientIso_existsUnique v M i hv π hπ hc

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldGlobalQuotientIso_hom_projection_explicit :
    π ≫ (nativeGlobalQuotientIso v M i hv π hπ hc).hom =
      (canonicalCarrierSheafTestChangeIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) v).inv ≫
        (Scheme.Modules.pullback v.left).map atlasQuotientProjection :=
  nativeGlobalQuotientIso_hom_projection_explicit v M i hv π hπ hc

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldGlobalQuotientIso_inv_projection_explicit :
    (canonicalCarrierSheafTestChangeIso (V := (L.quotientFieldBorelLineIndex D m hm K → K)) v).inv ≫
      (Scheme.Modules.pullback v.left).map atlasQuotientProjection ≫
        (nativeGlobalQuotientIso v M i hv π hπ hc).inv = π :=
  nativeGlobalQuotientIso_inv_projection_explicit v M i hv π hπ hc

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldGlobalQuotientIso_pullback_hom {Y : Scheme.{u}} (f : Y ⟶ X.left) :
    (Scheme.Modules.pullback f).map π ≫
      ((Scheme.Modules.pullback f).mapIso (nativeGlobalQuotientIso v M i hv π hπ hc)).hom =
        (Scheme.Modules.pullback f).map (nativeUniversalProjection v) :=
  nativeGlobalQuotientIso_pullback_hom v M i hv π hπ hc f

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldGlobalQuotientIso_pullback_inv {Y : Scheme.{u}} (f : Y ⟶ X.left) :
    (Scheme.Modules.pullback f).map (nativeUniversalProjection v) ≫
      ((Scheme.Modules.pullback f).mapIso (nativeGlobalQuotientIso v M i hv π hπ hc)).inv =
        (Scheme.Modules.pullback f).map π :=
  nativeGlobalQuotientIso_pullback_inv v M i hv π hπ hc f

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
def quotientFieldFamilyCokernelPullback {Y : Scheme.{u}} (f : Y ⟶ X.left) :
    IsColimit ((CokernelCofork.ofπ π hπ).map (Scheme.Modules.pullback f)) :=
  nativeFamilyCokernel_pullback M i π hπ hc f

include hv in

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldGlobalFamily_mono : Mono i :=
  nativeGlobalFamily_mono v M i hv

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
def quotientFieldGlobalFamilyKernel : IsLimit (KernelFork.ofι i hπ) :=
  nativeGlobalFamilyKernel v M i hv π hπ hc

include hv hπ hc in

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldGlobalFamily_comparisons_existsUnique :
    (∃! e : M ≅ nativeUniversalSource v, e.hom ≫ nativeUniversalInclusion v = i) ∧
    (∃! d : Q ≅ nativeUniversalQuotient v, π ≫ d.hom = nativeUniversalProjection v) :=
  nativeGlobalFamily_comparisons_existsUnique v M i hv π hπ hc

include hπ hc in

/-- Same ramified family, every W/ranks/all bases/whole cokernel diagrams. -/
theorem quotientFieldFamily_existsUnique_globalSourceQuotient
    (b : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K)) (hs : HasAffineSplitFrames (Fin (Module.finrank K W)) X M i) :
    ∃! w : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))),
      LocallyPresented w M i ∧
      (∃! e : M ≅ nativeUniversalSource w, e.hom ≫ nativeUniversalInclusion w = i) ∧
      (∃! d : Q ≅ nativeUniversalQuotient w, π ≫ d.hom = nativeUniversalProjection w) :=
  nativeFamily_existsUnique_globalSourceQuotient M i π hπ hc b hs

end LocalDensityMass.BasedLattice
