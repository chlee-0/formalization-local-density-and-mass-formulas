import LocalDensityMass.Geometry.Components.OddComponents.TwistLangPoint
import LocalDensityMass.Geometry.Components.OddComponents.TwistResidueEmbedding

/-! Rationality of the Lang point in `lem:auxiliary-plane-twist`.

Let B = TwistRing τ with θ² + θ = τ, κ an A-algebra with Tr(τ̄) = 1, and
e : B ⊗[A] κ → κ̄ the injective residue embedding (image {x | x^(q²) = x}).
* `pointsMap_injective`: pulling back points of an affine group along an injective algebra map
 is injective.
* `residueEmbeddingKappa`, `twistSigmaKappa`: e and σ as κ-algebra maps (right κ-structure on
 B ⊗[A] κ, the retained κ-structure on κ̄); e ∘ σ = (q-power) ∘ e.
* `exists_residue_lift`: a κ-algebra map R → κ̄ with every value fixed by x ↦ x^(q²) factors
 (uniquely, e being injective) through e.
* `twistRationalLangPoint_exists`: the κ̄ Lang point of the same twist identity point q descends
 to a B ⊗[A] κ-point a of the identity-kernel group with Lang(e_* a) = q_κ̄ and σ_*(a) · q_B = a,
 the paper's descent equation σ(a)R̄ = a in the identity kernel. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory

section Points
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (AffineEtaleReduction.affine (A := k) R)]

/-- Pulling back points along an injective algebra map is injective. -/
theorem pointsMap_injective {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
    (f : T →ₐ[k] U) (hf : Function.Injective f) :
    Function.Injective (AffineEtaleReduction.pointsMap (A := k) R f) := by
  intro x y h
  apply (AffineEtaleReduction.coordinatesEquiv (A := k) R).injective
  apply AlgHom.ext
  intro b
  have h' := congrArg (fun z => AffineEtaleReduction.coordinates R z b) h
  change AffineEtaleReduction.coordinates R (AffineEtaleReduction.affineMap f ≫ x) b =
    AffineEtaleReduction.coordinates R (AffineEtaleReduction.affineMap f ≫ y) b at h'
  rw [AffineEtaleReduction.coordinates_comp, AffineEtaleReduction.coordinates_comp] at h'
  simp only [AlgHom.comp_apply] at h'
  exact hf h'

end Points

section Residue
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A] (τ : A)
  (κ : Type u) [Field κ] [Fintype κ] [CharP κ 2] [Algebra A κ]

local instance twistRationalZMod : Algebra (ZMod 2) κ := ZMod.algebra κ 2
local instance twistRationalKappa : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance twistRationalRight : Algebra κ (TwistRing τ ⊗[A] κ) :=
  Algebra.TensorProduct.rightAlgebra

/-- The residue embedding as a κ-algebra map. -/
def residueEmbeddingKappa : TwistRing τ ⊗[A] κ →ₐ[κ] AlgebraicClosure κ :=
  { (residueEmbedding τ κ).toRingHom with
    commutes' := fun c => by
      change residueEmbedding τ κ (Algebra.TensorProduct.includeRight c) = _
      exact residueEmbedding_includeRight τ κ c }

theorem residueEmbeddingKappa_apply (z : TwistRing τ ⊗[A] κ) :
    residueEmbeddingKappa τ κ z = residueEmbedding τ κ z := rfl

/-- σ on B ⊗[A] κ as a κ-algebra map. -/
def twistSigmaKappa : TwistRing τ ⊗[A] κ →ₐ[κ] TwistRing τ ⊗[A] κ :=
  { (twistSigmaT τ κ).toRingHom with
    commutes' := fun c => by
      change twistSigmaT τ κ (Algebra.TensorProduct.includeRight c) =
        Algebra.TensorProduct.includeRight c
      rw [twistSigmaT, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
        map_one, AlgHom.id_apply] }

theorem twistSigmaKappa_apply (z : TwistRing τ ⊗[A] κ) :
    twistSigmaKappa τ κ z = twistSigmaT τ κ z := rfl

theorem residueEmbeddingKappa_injective
    (hτ : Algebra.trace (ZMod 2) κ (algebraMap A κ τ) = 1) :
    Function.Injective (residueEmbeddingKappa τ κ) :=
  residueEmbedding_injective τ κ hτ

/-- e ∘ σ = (q-power) ∘ e. -/
theorem residueEmbeddingKappa_sigma (hτ : Algebra.trace (ZMod 2) κ (algebraMap A κ τ) = 1)
    (z : TwistRing τ ⊗[A] κ) :
    residueEmbeddingKappa τ κ (twistSigmaKappa τ κ z) =
      residueEmbeddingKappa τ κ z ^ Fintype.card κ :=
  residueEmbedding_sigma τ κ hτ z

/-- A κ-algebra map to κ̄ whose values are fixed by the q²-power map factors through e. -/
theorem exists_residue_lift (hτ : Algebra.trace (ZMod 2) κ (algebraMap A κ τ) = 1)
    {R : Type u} [CommRing R] [Algebra κ R]
    (φ : R →ₐ[κ] AlgebraicClosure κ) (hφ : ∀ b, φ b ^ (Fintype.card κ ^ 2) = φ b) :
    ∃ ψ : R →ₐ[κ] TwistRing τ ⊗[A] κ, (residueEmbeddingKappa τ κ).comp ψ = φ := by
  have hinj := residueEmbeddingKappa_injective τ κ hτ
  let e := AlgEquiv.ofInjective (residueEmbeddingKappa τ κ) hinj
  have hmem : ∀ b, φ b ∈ (residueEmbeddingKappa τ κ).range := fun b => by
    obtain ⟨z, hz⟩ := mem_range_residueEmbedding τ κ hτ (φ b) (hφ b)
    exact (AlgHom.mem_range _).mpr ⟨z, hz⟩
  refine ⟨e.symm.toAlgHom.comp (φ.codRestrict _ hmem), ?_⟩
  apply AlgHom.ext
  intro b
  change residueEmbeddingKappa τ κ (e.symm ⟨φ b, hmem b⟩) = φ b
  exact congrArg Subtype.val (e.apply_symm_apply ⟨φ b, hmem b⟩)

end Residue

section Twist
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local instance twistRationalPointZMod : Algebra (ZMod 2) κ := ZMod.algebra κ 2
local instance twistRationalPointKappa : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance twistRationalKernelRing :
    CommRing ((multiHyperbolicSum D L t).identityKernelRing D m) := inferInstance
local instance twistRationalKernelAlgebra :
    Algebra κ ((multiHyperbolicSum D L t).identityKernelRing D m) := inferInstance
local instance twistRationalKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m)) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m
local instance twistRationalKernelObjectGroup :
    GrpObj ((multiHyperbolicSum D L t).identityKernelObject D m) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m

/-- With κ an A-algebra through the same residue map D.reduction and Tr(τ̄) = 1, the κ̄ Lang point
of the same twist identity point q descends to a B ⊗[A] κ-point a with Lang(e_* a) = q_κ̄ and
σ_*(a) · q_B = a. -/
theorem twistRationalLangPoint_exists
    (hm : (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0 ≤ m)
    (hR : (multiHyperbolicSum D L t).integralIsometryComponentHom D m
      (twistInvolutionNaivePoint D L t) = 1)
    (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1) :
    letI := D.reduction.toAlgebra
    letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
    ∃ a : AffineEtaleReduction.affine (A := κ) (TwistRing τ ⊗[A] κ) ⟶
        AffineEtaleReduction.affine (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m),
      (multiHyperbolicSum D L t).identityKernelSchemeLang D m
          (AffineEtaleReduction.pointsMap (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m)
            (residueEmbeddingKappa τ κ) a) =
        (multiHyperbolicSum D L t).identityKernelClosurePoint D m (twistIdentityPoint D L t m hm hR) ∧
      AffineEtaleReduction.pointsMap (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m)
          (twistSigmaKappa τ κ) a *
        AffineEtaleReduction.pointsMap (A := κ) ((multiHyperbolicSum D L t).identityKernelRing D m)
          (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) (twistIdentityPoint D L t m hm hR) = a := by
  letI := D.reduction.toAlgebra
  letI : Algebra κ (TwistRing τ ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
  replace hτ : Algebra.trace (ZMod 2) κ (algebraMap A κ τ) = 1 := hτ
  obtain ⟨p, hp, hF, -, hcoord⟩ := twistLangPoint_exists D L t m hm hR
  set R := (multiHyperbolicSum D L t).identityKernelRing D m with hRdef
  set q := twistIdentityPoint D L t m hm hR with hqdef
  set c := (multiHyperbolicSum D L t).identityKernelClosurePoint D m q with hcdef
  obtain ⟨ψ, hψ⟩ := exists_residue_lift τ κ hτ (AffineEtaleReduction.coordinates R p) hcoord
  let a : AffineEtaleReduction.affine (A := κ) (TwistRing τ ⊗[A] κ) ⟶
      AffineEtaleReduction.affine (A := κ) R := AffineEtaleReduction.affineMap ψ
  have hpa : AffineEtaleReduction.pointsMap (A := κ) R (residueEmbeddingKappa τ κ) a = p := by
    apply (AffineEtaleReduction.coordinatesEquiv (A := κ) R).injective
    change AffineEtaleReduction.coordinates R
        (AffineEtaleReduction.affineMap (residueEmbeddingKappa τ κ) ≫ AffineEtaleReduction.affineMap ψ) =
      AffineEtaleReduction.coordinates R p
    rw [← AffineEtaleReduction.affineMap_comp, AffineEtaleReduction.coordinates_affineMap]
    exact hψ
  have hσ : AffineEtaleReduction.pointsMap (A := κ) R (residueEmbeddingKappa τ κ)
      (AffineEtaleReduction.pointsMap (A := κ) R (twistSigmaKappa τ κ) a) =
      (multiHyperbolicSum D L t).identityKernelSchemeFrobenius D m p := by
    apply (AffineEtaleReduction.coordinatesEquiv (A := κ) R).injective
    apply AlgHom.ext
    intro b
    change AffineEtaleReduction.coordinates R (AffineEtaleReduction.affineMap (residueEmbeddingKappa τ κ) ≫
        (AffineEtaleReduction.affineMap (twistSigmaKappa τ κ) ≫ AffineEtaleReduction.affineMap ψ)) b =
      AffineEtaleReduction.coordinates R
        ((multiHyperbolicSum D L t).identityKernelSchemeFrobenius D m p) b
    rw [identityKernelSchemeFrobenius_coordinates, ← AffineEtaleReduction.affineMap_comp,
      ← AffineEtaleReduction.affineMap_comp, AffineEtaleReduction.coordinates_affineMap]
    simp only [AlgHom.comp_apply]
    rw [residueEmbeddingKappa_sigma τ κ hτ]
    exact congrArg (· ^ Fintype.card κ) (congrArg (fun φ => φ b) hψ)
  have hqB : AffineEtaleReduction.pointsMap (A := κ) R (residueEmbeddingKappa τ κ)
      (AffineEtaleReduction.pointsMap (A := κ) R (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) q) = c := by
    apply (AffineEtaleReduction.coordinatesEquiv (A := κ) R).injective
    apply AlgHom.ext
    intro b
    change AffineEtaleReduction.coordinates R (AffineEtaleReduction.affineMap (residueEmbeddingKappa τ κ) ≫
        (AffineEtaleReduction.affineMap (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) ≫ q)) b =
      AffineEtaleReduction.coordinates R c b
    rw [hcdef, identityKernelClosurePoint_coordinates]
    have h1 := AffineEtaleReduction.coordinates_comp (A := κ) R (residueEmbeddingKappa τ κ)
      (AffineEtaleReduction.affineMap (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) ≫ q)
    have h2 := AffineEtaleReduction.coordinates_comp (A := κ) R
      (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) q
    calc AffineEtaleReduction.coordinates R
          (AffineEtaleReduction.affineMap (residueEmbeddingKappa τ κ) ≫
            (AffineEtaleReduction.affineMap (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) ≫ q)) b
        = residueEmbeddingKappa τ κ (AffineEtaleReduction.coordinates R
            (AffineEtaleReduction.affineMap (Algebra.ofId κ (TwistRing τ ⊗[A] κ)) ≫ q) b) :=
          congrArg (fun φ => φ b) h1
      _ = residueEmbeddingKappa τ κ (algebraMap κ (TwistRing τ ⊗[A] κ)
            (AffineEtaleReduction.coordinates R q b)) :=
          congrArg (residueEmbeddingKappa τ κ) (congrArg (fun φ => φ b) h2)
      _ = algebraMap κ (AlgebraicClosure κ) (AffineEtaleReduction.coordinates R q b) :=
          (residueEmbeddingKappa τ κ).commutes _
  have hcc : c * c = 1 := by
    rw [hcdef, hqdef, ← map_mul, twistIdentityPoint_mul_self D L t m hm hR, map_one]
  refine ⟨a, ?_, ?_⟩
  · rw [hpa]
    exact hp
  · apply pointsMap_injective R (residueEmbeddingKappa τ κ) (residueEmbeddingKappa_injective τ κ hτ)
    rw [map_mul, hσ, hqB, hpa]
    calc (multiHyperbolicSum D L t).identityKernelSchemeFrobenius D m p * c
        = p * c * c := by rw [hF]
      _ = p := by rw [mul_assoc, hcc, mul_one]

end Twist
end LocalDensityMass.BasedLattice
