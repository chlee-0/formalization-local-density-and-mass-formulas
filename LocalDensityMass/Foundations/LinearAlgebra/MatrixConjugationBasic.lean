import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateGroupEmbedding

/-! Geometric unitriangular entries reflect to entire reduced coordinate algebras.
The matrices are conjugates of the same universal coordinate representation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.LoweringBasis
variable {K W : Type u} [Field K] [AddCommGroup W] [Module K W]
  {d N : ℕ} (a : Basis (Fin d) K W) (b : Basis (Fin N) K W)

/-- Change of ordered basis in the entire scalar coefficient algebra. -/
def conjugate (T : Type u) [CommRing T] [Algebra K T]
    (M : Matrix (Fin d) (Fin d) T) : Matrix (Fin N) (Fin N) T :=
  (LinearMap.toMatrix a b LinearMap.id).map (algebraMap K T) * M *
    (LinearMap.toMatrix b a LinearMap.id).map (algebraMap K T)

/-- Every receiving algebra map preserves ALL conjugated matrix entries. -/
theorem conjugate_map {T S : Type u} [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] (f : T →ₐ[K] S) (M : Matrix (Fin d) (Fin d) T) :
    (conjugate a b T M).map f = conjugate a b S (M.map f) := by
  have he : (f : T → S) ∘ algebraMap K T = algebraMap K S := funext f.commutes
  simp only [conjugate,Matrix.map_mul,Matrix.map_map,he]

/-- The scalar-self conjugate is the matrix of the same operator. -/
theorem conjugate_self (f : Module.End K W) :
    conjugate a b K (LinearMap.toMatrix a a f) = LinearMap.toMatrix b b f := by
  simp only [conjugate,Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id]
  rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
  rfl

end LocalDensityMass.LoweringBasis
