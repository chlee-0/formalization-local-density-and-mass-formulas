import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Action

/-! # Line comparison for translation on a retained projective orbit

An equality between translated points of the retained orbit identifies their
ambient lines. The representatives may come from independent counit images.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.Comodule WithConv

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitLineTransport

universe u

/-- A translated point equals the target point exactly when the translated
source line equals the target line, using their independent counit representatives. -/
theorem projectiveOrbitTranslation_apply_eq_iff_span_eq {k H M : Type u}
    [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m) (g : WithConv (H →ₐ[k] k))
    (a b : M) (ha : Module.IsUnimodular k a) (hb : Module.IsUnimodular k b)
    (x y : projectiveOrbitScheme (H := H) m hm)
    (hx : projectiveOrbitι (H := H) m hm x = projectiveOrbitMap (H := H) a ha
      (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)))
    (hy : projectiveOrbitι (H := H) m hm y = projectiveOrbitMap (H := H) b hb
      (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H))) :
    (projectiveOrbitTranslation (H := H) m hm g).hom x = y ↔
      k ∙ basePointsRepresentation (H := H) M g a = k ∙ b := by
  let j := projectiveOrbitι (H := H) m hm
  have hj : Function.Injective j := j.isEmbedding.injective
  have he := congrArg (fun f : projectiveOrbitScheme (H := H) m hm ⟶ _ ↦ f x)
    (projectiveOrbitTranslation_hom_ι m hm g)
  simp only [Scheme.Hom.comp_apply] at he
  have h1 : (1 : WithConv (H →ₐ[k] k)).ofConv = Bialgebra.counitAlgHom k H := by
    simp only [AlgHom.convOne_def, ofConv_toConv, Algebra.ofId_self, AlgHom.id_comp]
  rw [← hj.eq_iff, he, hx, hy, ← h1,
    projectivePointTranslation_projectiveOrbitMap_kernelPoint, mul_one]
  simpa only [map_one, Module.End.one_apply] using
    projectiveOrbitMap_kernelPoint_eq_iff_span_eq a ha b hb g 1

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitLineTransport
