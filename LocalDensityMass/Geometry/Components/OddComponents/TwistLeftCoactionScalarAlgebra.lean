import Mathlib.RingTheory.TensorProduct.Maps

/-! Scalar extension in the acted-on factor of a left coaction. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u


variable {k B H R S : Type u} [CommRing k] [CommRing B] [CommRing H]
  [CommRing R] [CommRing S] [Algebra k B] [Algebra k H] [Algebra k R] [Algebra k S]

/-- Extend a left coaction in its acted-on factor, leaving the scalar
coefficient in that factor. -/
def scalarLeftCoaction (c : R →ₐ[k] H ⊗[k] R) :
    B ⊗[k] R →ₐ[k] H ⊗[k] (B ⊗[k] R) :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeRight : B ⊗[k] R →ₐ[k] H ⊗[k] (B ⊗[k] R)).comp
      Algebra.TensorProduct.includeLeft)
    ((Algebra.TensorProduct.map (AlgHom.id k H)
      (Algebra.TensorProduct.includeRight : R →ₐ[k] B ⊗[k] R)).comp c)
    (fun _ _ => Commute.all _ _)

theorem scalarLeftCoaction_tmul (c : R →ₐ[k] H ⊗[k] R) (b : B) (x : R) :
    scalarLeftCoaction c (b ⊗ₜ[k] x) =
      ((1 : H) ⊗ₜ[k] (b ⊗ₜ[k] (1 : R))) *
        Algebra.TensorProduct.map (AlgHom.id k H)
          (Algebra.TensorProduct.includeRight : R →ₐ[k] B ⊗[k] R) (c x) := by
  rw [scalarLeftCoaction, Algebra.TensorProduct.lift_tmul]
  rfl

/-- Tensoring a quotient square extends the whole action by scalar
coefficients. -/
theorem scalarLeftCoaction_comp (c : R →ₐ[k] H ⊗[k] R) (d : S →ₐ[k] H ⊗[k] S)
    (q : R →ₐ[k] S)
    (hq : (Algebra.TensorProduct.map (AlgHom.id k H) q).comp c = d.comp q) :
    (Algebra.TensorProduct.map (AlgHom.id k H)
      (Algebra.TensorProduct.map (AlgHom.id k B) q)).comp (scalarLeftCoaction c) =
      (scalarLeftCoaction d).comp (Algebra.TensorProduct.map (AlgHom.id k B) q) := by
  let jR : R →ₐ[k] B ⊗[k] R := Algebra.TensorProduct.includeRight
  let jS : S →ₐ[k] B ⊗[k] S := Algebra.TensorProduct.includeRight
  let mapH := fun {V W : Type u} [CommRing V] [CommRing W] [Algebra k V] [Algebra k W]
    (g : V →ₐ[k] W) => Algebra.TensorProduct.map (AlgHom.id k H) g
  let qB := Algebra.TensorProduct.map (AlgHom.id k B) q
  have hright : (mapH qB).comp ((mapH jR).comp c) = ((mapH jS).comp d).comp q := by
    dsimp only [mapH, qB]
    rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_id_comp,
      show (Algebra.TensorProduct.map (AlgHom.id k B) q).comp jR = jS.comp q from
        by rw [Algebra.TensorProduct.map_comp_includeRight],
      Algebra.TensorProduct.map_id_comp, AlgHom.comp_assoc, hq, ← AlgHom.comp_assoc]
  apply Algebra.TensorProduct.ext'
  intro b x
  have hx := AlgHom.congr_fun hright x
  simp only [AlgHom.comp_apply] at hx
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    scalarLeftCoaction_tmul, map_mul, map_one]
  exact congrArg (((1 : H) ⊗ₜ[k] (b ⊗ₜ[k] (1 : S))) * ·) hx

end LocalDensityMass.BasedLattice
