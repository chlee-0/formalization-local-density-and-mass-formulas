import LocalDensityMass.Geometry.Components.ComponentSchemes.SplitComponentUniversal

/-! Splitting of finite reduced algebras over algebraically closed fields,
and of finite-etale scalar extensions, including empty residue products. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FiniteEtaleGeometric
universe u
variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
  [Module.Finite K E]

/-- Every finite residue field is identified with the closed field. -/
def fieldEquiv : E ≃ₐ[K] K := by
  let τ : E →ₐ[K] K := IsAlgClosed.lift
  apply AlgEquiv.ofBijective τ
  refine ⟨τ.injective, ?_⟩
  intro a
  refine ⟨algebraMap K E a, ?_⟩
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using τ.commutes a

/-- Artinian residue product gives a true scalar splitting equivalence. -/
def reducedSplit {R : Type u} [CommRing R] [Algebra K R]
    [Module.Finite K R] [IsReduced R] : R ≃ₐ[K] (MaximalSpectrum R → K) := by
  letI : IsArtinianRing R := IsArtinianRing.of_finite K R
  letI (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) :=
    IsArtinianRing.fieldOfSubtypeIsMaximal R m
  exact ((IsArtinianRing.equivPi R).restrictScalars K).trans
    (AlgEquiv.piCongrRight (fun m : MaximalSpectrum R => fieldEquiv (K := K) (E := R ⧸ m.asIdeal)))

/-- Same K tensor_k target has finite scalar splitting, with
reducedness derived from etaleness and smooth field foundations. -/
def scalarSplit {k T : Type u} [Field k] [Algebra k K] [CommRing T] [Algebra k T]
    [Module.Finite k T] [Algebra.Etale k T] :
    K ⊗[k] T ≃ₐ[K] (MaximalSpectrum (K ⊗[k] T) → K) := by
  letI : IsReduced (K ⊗[k] T) := SmoothFieldReduced.reduced_of_isAlgClosed (K := K) (R := K ⊗[k] T)
  exact reducedSplit

omit [IsAlgClosed K] in
/-- Every finite-etale target scalar product index is ACTUALLY finite. -/
theorem scalarSplit_index_finite {k T : Type u} [Field k] [Algebra k K]
    [CommRing T] [Algebra k T] [Module.Finite k T] :
    Finite (MaximalSpectrum (K ⊗[k] T)) := by
  letI : IsArtinianRing (K ⊗[k] T) := IsArtinianRing.of_finite K (K ⊗[k] T)
  infer_instance

end LocalDensityMass.FiniteEtaleGeometric
