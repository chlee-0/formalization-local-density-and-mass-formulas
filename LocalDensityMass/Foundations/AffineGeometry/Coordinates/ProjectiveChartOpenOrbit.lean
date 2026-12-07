import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ProjectiveChartOpen

/-! Principal opens of same affine source and exact old chart maps. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  (r : SchemeLinear.Representation E b) (v : Fin n → k)

/-- Principal open on the same scheme, not a replacement affine model. -/
def orbitSourceOpen (i : Fin n) : E.left.Opens :=
  E.left.basicOpen (RepresentationOrbit.coefficients E b r v i)

variable [IsAffine E.left]

/-- Localization iso for ANY global section,on same affine source. -/
def principalOpenIso (a : NaiveOrthogonal.globalRing E) :
    (E.left.basicOpen a).toScheme ≅ (affine (A := k) (Localization.Away a)).left :=
E.left.isoOfEq (Scheme.map_PrimeSpectrum_basicOpen_of_affine E.left
      a).symm ≪≫
    E.left.isoSpec.hom.preimageIso (PrimeSpectrum.basicOpen a) ≪≫
    localizationOpenIso (k := k) a

/-- Exact inclusion for the same generic principal-open iso. -/
theorem principalOpenIso_fac (a : NaiveOrthogonal.globalRing E) :
    (principalOpenIso E a).hom ≫ (localizationInclusion (k := k) a).left ≫
      E.left.isoSpec.inv = (E.left.basicOpen a).ι := by
  simp only [principalOpenIso,Iso.trans_hom,Category.assoc]
  rw [← Category.assoc (localizationOpenIso (k := k) a).hom
    (localizationInclusion (k := k) a).left E.left.isoSpec.inv]
  rw [localizationOpenIso_fac (k := k) a]
  have he := Scheme.Hom.preimageIso_hom_ι E.left.isoSpec.hom
    (PrimeSpectrum.basicOpen a)
  have hc := congrArg (fun f =>
    (E.left.isoOfEq (Scheme.map_PrimeSpectrum_basicOpen_of_affine E.left
      a).symm).hom ≫ f ≫ E.left.isoSpec.inv) he
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at hc
  exact hc.trans (Scheme.isoOfEq_hom_ι _ _)

/-- Source open is the same old coefficient localization. -/
def orbitSourceOpenIso (i : Fin n) :
    (orbitSourceOpen E b r v i).toScheme ≅
      (affine (A := k) (coordinateLocalization E b r v i)).left :=
  principalOpenIso E (RepresentationOrbit.coefficients E b r v i)

/-- Exact inclusion,via both Gamma-Spec maps. -/
theorem orbitSourceOpenIso_fac (i : Fin n) :
    (orbitSourceOpenIso E b r v i).hom ≫
      (localizationInclusion (k := k) (RepresentationOrbit.coefficients E b r v i)).left ≫
      E.left.isoSpec.inv = (orbitSourceOpen E b r v i).ι :=
  principalOpenIso_fac E _

/-- Whole coefficient unit ideal derives an open cover of E. -/
theorem orbitSourceOpen_cover (hv : PrimitiveProjective.Primitive v) :
    ⨆ i,orbitSourceOpen E b r v i = ⊤ := by
  have hc : ⨆ i,PrimeSpectrum.basicOpen (RepresentationOrbit.coefficients E b r v i) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr
      (RepresentationProjectiveOrbit.coefficients_span_eq_top E b r v hv)
  have he := E.left.isoSpec.hom.iSup_preimage_eq_top hc
  simpa only [Scheme.map_PrimeSpectrum_basicOpen_of_affine,orbitSourceOpen] using he

/-- The previous ratio chart morphism on the source open. -/
def orbitSourceOpenChart (i : Fin n) :
    (orbitSourceOpen E b r v i).toScheme ⟶ (affine (A := k) (chartRing (k := k) i)).left :=
  (orbitSourceOpenIso E b r v i).hom ≫ (orbitChartMorphism E b r v i).left

/-- Both inverse maps retain the same chart morphism. -/
theorem orbitSourceOpenChart_recover (i : Fin n) :
    (orbitSourceOpenIso E b r v i).inv ≫ orbitSourceOpenChart E b r v i =
      (orbitChartMorphism E b r v i).left := by
  rw [orbitSourceOpenChart,Iso.inv_hom_id_assoc]

/-- Source double intersection,using coefficient product. -/
theorem orbitSourceOpen_pair (i j : Fin n) :
    E.left.basicOpen (RepresentationOrbit.coefficients E b r v i * RepresentationOrbit.coefficients E b r v j) =
      orbitSourceOpen E b r v i ⊓ orbitSourceOpen E b r v j := by
  exact E.left.basicOpen_mul _ _

end LocalDensityMass.RepresentationProjectiveCharts
