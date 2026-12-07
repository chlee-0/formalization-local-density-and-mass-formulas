import LocalDensityMass.Foundations.GroupSchemes.GroupCommutatorFamily
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic

/-! Finite products of commutators and their tensor coordinate
sources. Padding retains the entire morphism, not only field points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj commutatorElement
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]

/-- The 2n-fold product, with the empty product retained. -/
@[reducible] def power : ℕ → Over (NaiveOrthogonal.Base (A := k))
  | 0 => 𝟙_ _
  | n+1 => G ⊗ (G ⊗ power n)

/-- The literal word [x1,y1]...[xn,yn]. -/
def word : (n : ℕ) → power G n ⟶ G
  | 0 => 1
  | n+1 => ⁅fst G (G ⊗ power G n),snd G (G ⊗ power G n) ≫ fst G (power G n)⁆ *
      (snd G (G ⊗ power G n) ≫ snd G (power G n) ≫ word n)

/-- Tuple substitution recovers both factors and the entire remaining word. -/
theorem word_lift (n : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (x y : X ⟶ G) (p : X ⟶ power G n) :
    lift x (lift y p) ≫ word G (n+1) = ⁅x,y⁆ * (p ≫ word G n) := by
  simp only [word,MonObj.comp_mul,GroupCommutatorFamily.precomp,
    ← Category.assoc,lift_fst,lift_snd]

/-- Identity-pair padding, without assuming word maps are group homomorphisms. -/
def padding (n : ℕ) : power G n ⟶ power G (n+1) := lift 1 (lift 1 (𝟙 _))

theorem padding_word (n : ℕ) : padding G n ≫ word G (n+1) = word G n := by
  simpa only [padding,commutatorElement_def,mul_one,inv_one,one_mul,Category.id_comp]
    using word_lift G n (power G n) 1 1 (𝟙 _)


variable [IsAffine G.left]

/-- Coordinate algebras of these finite powers. -/
def coordinateAlgebra : ℕ → CommAlgCat k
  | 0 => CommAlgCat.of k k
  | n+1 => CommAlgCat.of k (NaiveOrthogonal.globalRing G ⊗[k]
      (NaiveOrthogonal.globalRing G ⊗[k] coordinateAlgebra n))

abbrev algebra (n : ℕ) : Type u := coordinateAlgebra G n

/-- Both tensor-product inverses over the base field. -/
def tensorIso (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] :
    affine (A := k) (R ⊗[k] S) ≅ affine (A := k) R ⊗ affine (A := k) S :=
  (Over.isoMk (pullbackSpecIso k R S) (by
    change (pullbackSpecIso k R S).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (R ⊗[k] S))) =
      CategoryTheory.Limits.pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))
    apply (cancel_epi (pullbackSpecIso k R S).inv).mp
    rw [Iso.inv_hom_id_assoc,← Category.assoc,pullbackSpecIso_inv_fst,← Spec.map_comp]
    rfl)).symm

/-- Coordinate identification of the whole 2n-fold scheme product. -/
def wordProductIso (n : ℕ) : affine (A := k) (algebra G n) ≅ power G n := by
  induction n with
  | zero =>
    exact Over.isoMk (Iso.refl (Spec (CommRingCat.of k))) (by
      change 𝟙 _ ≫ 𝟙 _ = Spec.map (𝟙 (CommRingCat.of k))
      rw [Category.id_comp,Spec.map_id])
  | succ n ih =>
    change affine (A := k) (NaiveOrthogonal.globalRing G ⊗[k]
      (NaiveOrthogonal.globalRing G ⊗[k] algebra G n)) ≅ G ⊗ (G ⊗ power G n)
    exact tensorIso (k := k) (NaiveOrthogonal.globalRing G)
      (NaiveOrthogonal.globalRing G ⊗[k] algebra G n) ≪≫
      MonoidalCategory.tensorIso (ComponentAffine.globalIso G).symm
        (tensorIso (k := k) (NaiveOrthogonal.globalRing G) (algebra G n) ≪≫
          MonoidalCategory.tensorIso (ComponentAffine.globalIso G).symm ih)

/-- The entire word coordinate map,including nilpotent coefficients. -/
def coordinates (n : ℕ) : NaiveOrthogonal.globalRing G →ₐ[k] algebra G n :=
  AffineEtaleReduction.coordinates _ ((wordProductIso G n).hom ≫ word G n ≫ (ComponentAffine.globalIso G).hom)

def ideal (n : ℕ) : Ideal (NaiveOrthogonal.globalRing G) :=
  RingHom.ker (coordinates G n).toRingHom

/-- Word kernel ordering,derived from padding. -/
theorem ideal_succ_le (n : ℕ) : ideal G (n+1) ≤ ideal G n := by
  let p : affine (A := k) (algebra G n) ⟶ affine (A := k) (algebra G (n+1)) :=
    (wordProductIso G n).hom ≫ padding G n ≫ (wordProductIso G (n+1)).inv
  have he : (coordinates G n) =
      (AffineEtaleReduction.coordinates _ p).comp (coordinates G (n+1)) := by
    unfold coordinates
    rw [← AffineEtaleReduction.coordinates_comp]
    congr 1
    rw [affineMap_coordinates]
    dsimp only [p]
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    rw [← Category.assoc (padding G n) (word G (n+1)) (ComponentAffine.globalIso G).hom,padding_word]
  intro r hr
  change coordinates G n r = 0
  rw [he,AlgHom.comp_apply]
  exact (congrArg (AffineEtaleReduction.coordinates _ p) hr).trans (map_zero _)

/-- Every later whole word kernel lies in the earlier one. -/
theorem ideal_antitone : Antitone (ideal G) :=
  antitone_nat_of_succ_le (ideal_succ_le G)
end LocalDensityMass.CommutatorWords
