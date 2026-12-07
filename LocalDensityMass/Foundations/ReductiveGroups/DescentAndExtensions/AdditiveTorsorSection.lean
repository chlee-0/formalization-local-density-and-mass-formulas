import LocalDensityMass.Foundations.Unipotence.AffineAdditiveTorsorAlgebra

/-! # The tensor-square data and section of an additive torsor (background for Milne 17.61)

Let `S` be an `R'`-algebra. An `AdditiveTorsorAction R' S` is an action of `Ga` on the `S`-points
over `R'`, given as a family `act A g a` over all `R'`-algebras `A : Type u` (receiving algebras
may be nonreduced), natural in `A`, additive, and free and transitive on each fibre. From these
action data alone (no tensor isomorphism, cocycle, trivialization or section is assumed):

* `univDiff` is the universal translation parameter: `includeRight = act includeLeft univDiff`.
* `tensorEquiv : S ⊗[R'] S ≃ₐ[S] MvPolynomial Unit S` (left `S`-structure), with forward map
 `a ⊗ b ↦ C a * act(g₀, X)(b)`, `tensorEquiv_symm_X : tensorEquiv.symm X = univDiff`.
* `differential_univDiff`: `AdditiveDescentCocycle.differential R' S univDiff = 0`, from
 `δ₁₃ = δ₁₂ + δ₂₃` at the universal triple (right-associated triple tensor).
* With `Module.FaithfullyFlat R' S`, `exists_polynomial_algEquiv` applied to the same
 `tensorEquiv` gives `S ≅ R'[t]`; `sectionCoordinates : S →ₐ[R'] R'` (evaluation at `0` after one
 chosen equivalence) splits the structure map, and `pointSection x = x ∘ sectionCoordinates`
 is a natural set-section of the `R'`-points (not a group-law splitting).

`AffineGaExtensionPolynomial` / `AffineGaExtensionDescent` / `GaExtensionSection`
construct the analogous data for `Over` group-object extensions. This generic leaf only
requires the action family above.
-/

open scoped TensorProduct
open Algebra.TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u

variable (R' S : Type u) [CommRing R'] [CommRing S] [Algebra R' S]

/-- A natural, additive, free and transitive action of `Ga` on the `S`-points over `R'`. -/
structure AdditiveTorsorAction where
  /-- The action of `a : A` on an `A`-point `g` of `S` over `R'`. -/
  act : ∀ (A : Type u) [CommRing A] [Algebra R' A], (S →ₐ[R'] A) → A → (S →ₐ[R'] A)
  act_comp : ∀ (A B : Type u) [CommRing A] [Algebra R' A] [CommRing B] [Algebra R' B]
    (f : A →ₐ[R'] B) (g : S →ₐ[R'] A) (a : A), f.comp (act A g a) = act B (f.comp g) (f a)
  act_add : ∀ (A : Type u) [CommRing A] [Algebra R' A] (g : S →ₐ[R'] A) (a b : A),
    act A (act A g a) b = act A g (a + b)
  act_zero : ∀ (A : Type u) [CommRing A] [Algebra R' A] (g : S →ₐ[R'] A), act A g 0 = g
  act_injective : ∀ (A : Type u) [CommRing A] [Algebra R' A] (g : S →ₐ[R'] A) (a b : A),
    act A g a = act A g b → a = b
  act_surjective : ∀ (A : Type u) [CommRing A] [Algebra R' A] (g g' : S →ₐ[R'] A),
    ∃ a : A, g' = act A g a

namespace AdditiveTorsorAction

variable {R' S}
variable (P : AdditiveTorsorAction R' S)

/-- The universal translation parameter at the two tensor inclusions. -/
noncomputable def univDiff : S ⊗[R'] S :=
  Classical.choose (P.act_surjective (S ⊗[R'] S) includeLeft includeRight)

theorem univDiff_spec :
    (includeRight : S →ₐ[R'] S ⊗[R'] S) =
      P.act (S ⊗[R'] S) includeLeft P.univDiff :=
  Classical.choose_spec (P.act_surjective (S ⊗[R'] S) includeLeft includeRight)

/-- The base point `S → S[t]`. -/
noncomputable abbrev basePt : S →ₐ[R'] MvPolynomial Unit S :=
  IsScalarTower.toAlgHom R' S (MvPolynomial Unit S)

/-- The universal action `act(g₀, X)`. -/
noncomputable def univAct : S →ₐ[R'] MvPolynomial Unit S :=
  P.act (MvPolynomial Unit S) basePt (MvPolynomial.X ())

/-- The forward map `a ⊗ b ↦ C a * act(g₀, X)(b)`. -/
noncomputable def forward : S ⊗[R'] S →ₐ[S] MvPolynomial Unit S :=
  lift (Algebra.ofId S (MvPolynomial Unit S)) P.univAct (fun _ _ => Commute.all _ _)

/-- The backward map `X ↦ univDiff`. -/
noncomputable def backward : MvPolynomial Unit S →ₐ[S] S ⊗[R'] S :=
  MvPolynomial.aeval fun _ => P.univDiff

theorem forward_tmul (a b : S) :
    P.forward (a ⊗ₜ[R'] b) = MvPolynomial.C a * P.univAct b := by
  rw [forward, lift_tmul]
  rfl

theorem forward_comp_includeLeft :
    (P.forward.restrictScalars R').comp includeLeft = basePt := by
  ext s
  simp [forward_tmul, MvPolynomial.algebraMap_eq]

theorem forward_comp_includeRight :
    (P.forward.restrictScalars R').comp includeRight = P.univAct := by
  ext s
  simp [forward_tmul]

theorem backward_comp_basePt :
    (P.backward.restrictScalars R').comp basePt = includeLeft := by
  ext s
  simp [backward, MvPolynomial.algebraMap_eq]

theorem forward_univDiff : P.forward P.univDiff = MvPolynomial.X () := by
  apply P.act_injective (MvPolynomial Unit S) basePt
  have h := P.act_comp (S ⊗[R'] S) (MvPolynomial Unit S) (P.forward.restrictScalars R')
    includeLeft P.univDiff
  rw [← P.univDiff_spec, forward_comp_includeRight, forward_comp_includeLeft,
    AlgHom.restrictScalars_apply] at h
  rw [← h]
  rfl

theorem backward_comp_univAct :
    (P.backward.restrictScalars R').comp P.univAct = includeRight := by
  have h := P.act_comp (MvPolynomial Unit S) (S ⊗[R'] S) (P.backward.restrictScalars R')
    basePt (MvPolynomial.X ())
  rw [backward_comp_basePt] at h
  rw [univAct, h, P.univDiff_spec]
  congr 1
  simp [backward]

/-- **The tensor-square isomorphism** of the torsor (left `S`-structure). -/
noncomputable def tensorEquiv : S ⊗[R'] S ≃ₐ[S] MvPolynomial Unit S :=
  AlgEquiv.ofAlgHom P.forward P.backward
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp [backward, forward_univDiff])
    (by
      apply Algebra.TensorProduct.ext'
      intro a b
      rw [AlgHom.comp_apply, forward_tmul, map_mul, AlgHom.id_apply]
      have h := congrArg (fun φ : S →ₐ[R'] S ⊗[R'] S => φ b) P.backward_comp_univAct
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
      rw [h, backward, MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply,
        includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl)

theorem tensorEquiv_symm_X : P.tensorEquiv.symm (MvPolynomial.X ()) = P.univDiff := by
  simp [tensorEquiv, backward]

section Cocycle

/-- The three insertions into the right-associated triple tensor. -/
noncomputable abbrev ins₁ : S →ₐ[R'] S ⊗[R'] (S ⊗[R'] S) := includeLeft
noncomputable abbrev ins₂ : S →ₐ[R'] S ⊗[R'] (S ⊗[R'] S) := includeRight.comp includeLeft
noncomputable abbrev ins₃ : S →ₐ[R'] S ⊗[R'] (S ⊗[R'] S) := includeRight.comp includeRight

/-- The face map determined by two insertions. -/
noncomputable abbrev face (q r : S →ₐ[R'] S ⊗[R'] (S ⊗[R'] S)) :
    S ⊗[R'] S →ₐ[R'] S ⊗[R'] (S ⊗[R'] S) :=
  lift q r (fun _ _ => Commute.all _ _)

/-- The image of the universal parameter under a face map is the translation parameter between
the two insertions. -/
theorem face_univDiff (q r : S →ₐ[R'] S ⊗[R'] (S ⊗[R'] S)) :
    r = P.act (S ⊗[R'] (S ⊗[R'] S)) q (face q r P.univDiff) := by
  have h := P.act_comp (S ⊗[R'] S) (S ⊗[R'] (S ⊗[R'] S)) (face q r) includeLeft P.univDiff
  rw [← P.univDiff_spec] at h
  have hl : (face q r).comp includeLeft = q := by ext s; simp
  have hr : (face q r).comp includeRight = r := by ext s; simp
  rw [hl, hr] at h
  exact h

/-- `δ₁₃ = δ₁₂ + δ₂₃` at the universal triple. -/
theorem univDiff_add :
    face ins₁ ins₃ P.univDiff = face ins₁ ins₂ P.univDiff + face ins₂ ins₃ P.univDiff := by
  apply P.act_injective (S ⊗[R'] (S ⊗[R'] S)) ins₁
  rw [← P.act_add, ← face_univDiff, ← face_univDiff, ← face_univDiff]

/-- `AdditiveDescentCocycle.differential` is `d₂₃ - d₁₃ + d₁₂`. -/
theorem differential_eq_faces (z : S ⊗[R'] S) :
    LocalDensityMass.AdditiveDescentCocycle.differential R' S z =
      face ins₂ ins₃ z - face ins₁ ins₃ z + face ins₁ ins₂ z := by
  refine TensorProduct.inductionOn z (fun a b => ?_) (fun x y hx hy => ?_)
  · rw [LocalDensityMass.AdditiveDescentCocycle.differential_tmul]
    simp
  · rw [map_add, hx, hy, map_add, map_add, map_add]; abel

/-- **The descent cocycle condition** for the universal parameter. -/
theorem differential_univDiff :
    LocalDensityMass.AdditiveDescentCocycle.differential R' S P.univDiff = 0 := by
  rw [differential_eq_faces, P.univDiff_add]
  abel

end Cocycle

section Section

variable [Module.FaithfullyFlat R' S]

include P

/-- **`S` is a polynomial ring in one variable over `R'`** (2.72 core applied to the same
`tensorEquiv`). -/
theorem exists_polynomialEquiv : Nonempty (MvPolynomial Unit R' ≃ₐ[R'] S) :=
  LocalDensityMass.AffineAdditiveTorsorAlgebra.exists_polynomial_algEquiv R' S P.tensorEquiv
    (by rw [tensorEquiv_symm_X]; exact P.differential_univDiff)

/-- One chosen polynomial equivalence. -/
noncomputable def polynomialEquiv : MvPolynomial Unit R' ≃ₐ[R'] S :=
  Classical.choice P.exists_polynomialEquiv

/-- The section coordinates: evaluation at `0` after the chosen equivalence. -/
noncomputable def sectionCoordinates : S →ₐ[R'] R' :=
  (MvPolynomial.aeval fun _ : Unit => (0 : R')).comp P.polynomialEquiv.symm.toAlgHom

/-- The section coordinates split the structure map. -/
theorem sectionCoordinates_algebraMap (r : R') :
    P.sectionCoordinates (algebraMap R' S r) = r :=
  P.sectionCoordinates.commutes r

variable {R : Type*} [CommRing R] [Algebra R R'] [Algebra R S] [IsScalarTower R R' S]

/-- The natural set-section of the `R'`-points: `x ↦ x ∘ sectionCoordinates`. -/
noncomputable def pointSection {A : Type*} [CommRing A] [Algebra R A] (x : R' →ₐ[R] A) :
    S →ₐ[R] A :=
  x.comp (P.sectionCoordinates.restrictScalars R)

/-- Projection law: the section lies over `x` (for the same structure map). -/
theorem pointSection_comp {A : Type*} [CommRing A] [Algebra R A] (x : R' →ₐ[R] A) :
    (P.pointSection x).comp (IsScalarTower.toAlgHom R R' S) = x := by
  ext r
  simp [pointSection]

/-- Naturality under post-composition. -/
theorem comp_pointSection {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (x : R' →ₐ[R] A) :
    f.comp (P.pointSection x) = P.pointSection (f.comp x) := by
  simp [pointSection, AlgHom.comp_assoc]

end Section

end AdditiveTorsorAction

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
