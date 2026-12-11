import Mathlib

open scoped BigOperators

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

abbrev Point := Fin 9 → ℝ
abbrev Vertices := Fin 10 → Point

def dot (x y : Point) : ℝ := ∑ k : Fin 9, x k * y k

/-- The centroid is the center of mass of a uniformly dense simplex. -/
def centroid (v : Vertices) : Point :=
  fun k => (∑ j : Fin 10, (v j) k) / 10

def barycentricPoint (v : Vertices) (a : Fin 10 → ℝ) : Point :=
  fun k => ∑ j : Fin 10, a j * (v j) k

/-- An equilibrium lies in the relative interior of the facet opposite i
  precisely when its surviving barycentric coordinates are all positive.
  Orthogonality to all facet vertex differences says it is the foot of
  the perpendicular from the centroid to the affine span of that facet. -/
def stableFacet (v : Vertices) (i : Fin 10) : Prop :=
  ∃ a : Fin 10 → ℝ,
    (∑ j, a j) = 1 ∧ a i = 0 ∧
    (∀ j, j ≠ i → 0 < a j) ∧
    (∀ j k, j ≠ i → k ≠ i →
      dot (centroid v - barycentricPoint v a) (v j - v k) = 0)

/-- Does a nondegenerate homogeneous nine-dimensional simplex exist
  whose centroid projection is strictly inside exactly one facet? -/
theorem main :
    ∃ v : Vertices, AffineIndependent ℝ v ∧
      (∃! i : Fin 10, stableFacet v i) := by
  sorry

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
