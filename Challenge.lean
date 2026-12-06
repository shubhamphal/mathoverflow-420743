module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Mathoverflow420743

/-- A subset `F` of a finite vertex set `V` in `R^n` is a facet of the convex polytope with
vertices `V` if `F` is cut out from `V` by a supporting hyperplane and its affine span has
codimension `1` in `R^n`. -/
def IsPolytopeFacet {n : ℕ} (V F : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (u : EuclideanSpace ℝ (Fin n)) (d : ℝ),
    ‖u‖ = 1 ∧
    (∀ v ∈ V, inner ℝ u v ≤ d) ∧
    (∀ v, v ∈ F ↔ v ∈ V ∧ inner ℝ u v = d) ∧
    Module.finrank ℝ (affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin n)))).direction + 1 = n

/-- Recursive definition of a convex uniform `n`-polytope given by its finite vertex set `V` in
`R^n`: a singleton for `n = 0`, a two-point segment for `n = 1`, and for `n = k + 2` a nonempty
full-dimensional vertex set on which Euclidean affine isometries act transitively, all of whose
facets are congruent to uniform `(k + 1)`-polytopes, and (at `n = 2`, to enforce polygon regularity
and exclude non-square rectangles) all of whose facets share a common positive side length. -/
def IsUniformPolytope : ∀ (n : ℕ), Finset (EuclideanSpace ℝ (Fin n)) → Prop
  | 0, V => V.card = 1
  | 1, V => V.card = 2
  | k + 2, V =>
    V.Nonempty ∧
    Module.finrank ℝ
      (affineSpan ℝ (V : Set (EuclideanSpace ℝ (Fin (k + 2))))).direction = k + 2 ∧
    (∀ v ∈ V, ∀ w ∈ V,
      ∃ e : EuclideanSpace ℝ (Fin (k + 2)) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (k + 2)),
        (∀ x, x ∈ V ↔ e x ∈ V) ∧ e v = w) ∧
    (∀ F : Finset (EuclideanSpace ℝ (Fin (k + 2))), IsPolytopeFacet V F →
      ∃ (f : EuclideanSpace ℝ (Fin (k + 1)) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (k + 2)))
        (F' : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
        (F : Set (EuclideanSpace ℝ (Fin (k + 2)))) =
          f '' (F' : Set (EuclideanSpace ℝ (Fin (k + 1)))) ∧
        IsUniformPolytope (k + 1) F') ∧
    (k = 0 → ∃ a : ℝ, 0 < a ∧ ∀ F : Finset (EuclideanSpace ℝ (Fin (k + 2))),
      IsPolytopeFacet V F → ∀ x ∈ F, ∀ y ∈ F, x ≠ y → dist x y = a)

/-- A point `c` in `R^n` is a circumcenter of `V` if every vertex of `V` lies at a common positive
Euclidean distance from `c`. -/
def IsCircumcenter {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ v ∈ V, dist v c = R

/-- A finite vertex set `V` in `R^n` is a hemipolytope if it has a circumcenter lying on the affine
span of at least one of its facets. -/
def IsHemipolytope {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin n), IsCircumcenter V c ∧
    ∃ F : Finset (EuclideanSpace ℝ (Fin n)), IsPolytopeFacet V F ∧
      c ∈ affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin n)))

/-- Minkowski bilinear form of signature `(-, +, ..., +)` on `R x R^n`. -/
noncomputable def minkowskiInner {n : ℕ}
    (x y : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  -x.1 * y.1 + inner ℝ x.2 y.2

/-- A linear operator `g` on `R x R^n` belongs to the orthochronous Lorentz group `O^+(1, n)`
(the full isometry group of hyperbolic `n`-space, including reflections) if it preserves
`minkowskiInner` and maps the future sheet to itself. -/
def IsHyperbolicIsometry (n : ℕ)
    (g : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x y : ℝ × EuclideanSpace ℝ (Fin n), minkowskiInner (g x) (g y) = minkowskiInner x y) ∧
  0 < (g (1, 0)).1

/-- The Beltrami-Klein open unit ball model of hyperbolic `n`-space. -/
def kleinBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Projective action of an orthochronous Lorentz operator `g` on the Beltrami-Klein model. -/
noncomputable def kleinAct {n : ℕ}
    (g : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((g (1, x)).1)⁻¹ • (g (1, x)).2

/-- A unit vector `u` and scalar `d` form a `c`-centered facet support pair of `V` if the
hyperplane `<u, x - c> = d` supports `V` and cuts out a facet of `V`. -/
def IsFacetSupport {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (c u : EuclideanSpace ℝ (Fin n)) (d : ℝ) : Prop :=
  ∃ F : Finset (EuclideanSpace ℝ (Fin n)),
    ‖u‖ = 1 ∧
    (∀ v ∈ V, inner ℝ u (v - c) ≤ d) ∧
    (∀ v, v ∈ F ↔ v ∈ V ∧ inner ℝ u (v - c) = d) ∧
    Module.finrank ℝ (affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin n)))).direction + 1 = n

/-- Projective hyperbolic realization of `(V, c)` in `kleinBall n` at radial scale `s > 0`,
encompassing compact (`s * R < 1`), ideal paracompact (`s * R = 1`), and hyperideal noncompact
(`1 < s * R`, with `s * d < 1` on all facets) realizations. -/
def hypTile {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ kleinBall n | ∀ u d, IsFacetSupport V c u d → inner ℝ u x ≤ s * d}

/-- Open interior of `hypTile V c s` in `kleinBall n`. -/
def hypTileInterior {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ kleinBall n | ∀ u d, IsFacetSupport V c u d → inner ℝ u x < s * d}

/-- Facet of `hypTile V c s` supported by the hyperbolic hyperplane `<u, x> = s * d`. -/
def hypFacet {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (d : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ hypTile V c s | inner ℝ u x = s * d}

/-- A finite vertex set `V` in `R^n` tiles hyperbolic `n`-space on its own (allowing compact,
paracompact, and noncompact tilings) if for some circumcenter `c` and scale `s > 0` at which every
facet hyperplane intersects `kleinBall n` in a nonempty facet of `hypTile V c s`, there is a
locally finite facet-to-facet family of `O^+(1, n)`-congruent copies of `hypTile V c s` covering
`kleinBall n` with pairwise disjoint interiors. -/
def TilesHyperbolicSpace (n : ℕ) (V : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) (ι : Type)
    (g : ι → (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))),
    IsCircumcenter V c ∧
    0 < s ∧
    (∀ u d, IsFacetSupport V c u d → s * d < 1 ∧ (hypFacet V c s u d).Nonempty) ∧
    (∀ i : ι, IsHyperbolicIsometry n (g i)) ∧
    (∀ x ∈ kleinBall n, ∃ i : ι, x ∈ kleinAct (g i) '' hypTile V c s) ∧
    (∀ x ∈ kleinBall n, ∃ r : ℝ, 0 < r ∧
      ({i : ι | (Metric.ball x r ∩ (kleinAct (g i) '' hypTile V c s)).Nonempty}).Finite) ∧
    (∀ i j : ι, i ≠ j →
      Disjoint (kleinAct (g i) '' hypTileInterior V c s)
        (kleinAct (g j) '' hypTileInterior V c s)) ∧
    (∀ (i : ι) (u : EuclideanSpace ℝ (Fin n)) (d : ℝ), IsFacetSupport V c u d →
      ∃ (j : ι) (u' : EuclideanSpace ℝ (Fin n)) (d' : ℝ),
        j ≠ i ∧ IsFacetSupport V c u' d' ∧
        kleinAct (g i) '' hypFacet V c s u d = kleinAct (g j) '' hypFacet V c s u' d')

/-- Interior hyperbolic dihedral angle between two facet hyperplanes `<u_1, x> = s * d_1` and
`<u_2, x> = s * d_2` whose unit outward normals satisfy `<u_1, u_2> = c`. -/
noncomputable def hypDihedralAngle (s d1 d2 c : ℝ) : ℝ :=
  Real.arccos
    ((s ^ 2 * d1 * d2 - c) /
      (Real.sqrt (1 - s ^ 2 * d1 ^ 2) * Real.sqrt (1 - s ^ 2 * d2 ^ 2)))

/-- Vertex `(i, j)` of the uniform `(p, q)`-duoprism in `R^4` of common Euclidean edge length `2`.
-/
noncomputable def duoprismVertex (p q : ℕ) (i : Fin p) (j : Fin q) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k : Fin 4 =>
    match k.1 with
    | 0 => (Real.sin (Real.pi / (p : ℝ)))⁻¹ * Real.cos (2 * Real.pi * (i.1 : ℝ) / (p : ℝ))
    | 1 => (Real.sin (Real.pi / (p : ℝ)))⁻¹ * Real.sin (2 * Real.pi * (i.1 : ℝ) / (p : ℝ))
    | 2 => (Real.sin (Real.pi / (q : ℝ)))⁻¹ * Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
    | _ => (Real.sin (Real.pi / (q : ℝ)))⁻¹ * Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))

/-- Finite vertex set of the uniform `(p, q)`-duoprism in `R^4` of edge length `2`. -/
noncomputable def duoprism (p q : ℕ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  (Set.finite_range (fun ij : Fin p × Fin q => duoprismVertex p q ij.1 ij.2)).toFinset

/-- Vertex `(i, j, eps)` of the `n`-dimensional uniform duoprismatic hyperprism
`D_{p, q} x [-1, 1]^(n - 4)` in `R^n` of edge length `2`. -/
noncomputable def duoprismHyperprismVertex (n p q : ℕ) (i : Fin p) (j : Fin q)
    (eps : Fin (n - 4) → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n =>
    if hk : k.1 < 4 then
      (duoprismVertex p q i j).ofLp ⟨k.1, hk⟩
    else
      if hsub : k.1 - 4 < n - 4 then
        if eps ⟨k.1 - 4, hsub⟩ then (1 : ℝ) else (-1 : ℝ)
      else 0

/-- Finite vertex set of the uniform duoprismatic hyperprism `D_{p, q} x [-1, 1]^(n - 4)` in `R^n`.
-/
noncomputable def duoprismHyperprism (n p q : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  (Set.finite_range
    (fun t : Fin p × Fin q × (Fin (n - 4) → Bool) =>
      duoprismHyperprismVertex n p q t.1 t.2.1 t.2.2)).toFinset

/-- The golden ratio `phi = (1 + sqrt 5) / 2`. -/
noncomputable def goldenRatio : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- Proper-ridge facet-to-facet dihedral integrality for the equal uniform duoprism `duoprism p p`
at radial scale `s > 0`: every ridge meets the closed Beltrami-Klein ball (`2 * s^2 * d_p^2 <= 1`
with `d_p = cot (pi / p)`), every `p`-gon ridge angle is `2 * pi / k` for some integer `k >= 3`,
and every square ridge either is ideal (`2 * s^2 * d_p^2 = 1`) or has angle `2 * pi / m` for some
integer `m >= 3` (allowing mixed angle sums `k * theta_{pp} = 2 * pi` when `p = 4`). -/
def IsEqualDuoprismProperAdmissible (p : ℕ) (s : ℝ) : Prop :=
  let dp : ℝ := (Real.tan (Real.pi / (p : ℝ)))⁻¹
  0 < s ∧
  2 * s ^ 2 * dp ^ 2 ≤ 1 ∧
  (∃ k : ℕ, 3 ≤ k ∧
    hypDihedralAngle s dp dp (Real.cos (2 * Real.pi / (p : ℝ))) = 2 * Real.pi / (k : ℝ)) ∧
  (2 * s ^ 2 * dp ^ 2 = 1 ∨
    ∃ m : ℕ, 3 ≤ m ∧ hypDihedralAngle s dp dp 0 = 2 * Real.pi / (m : ℝ))

/-- A `(p, q)`-indexed vertex family `W` in projective Beltrami-Klein `4`-space is an intrinsically
uniform projective-hyperbolic `(p, q)`-duoprism realization (compact, ideal, or hyperideal) if a
nonempty finite multiplication-closed subgroup `G` of `O^+(1, 4)` acts on `W` via orthogonal planar
`p`-fold and `q`-fold rotations and all `p`-edges and `q`-edges have equal `O^+(1, 4)`-invariant
projective Lorentz edge invariant (relative to any `G`-fixed future timelike basepoint, agreeing
with `cosh d_H` on compact and polar-truncated hyperideal realizations and with normalized
horospherical chord length on ideal realizations). -/
def IsProjectiveUniformDuoprism (p q : ℕ)
    (W : Fin p → Fin q → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∃ (G : Finset ((ℝ × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 4))))
    (e1 e2 e3 e4 : ℝ × EuclideanSpace ℝ (Fin 4)) (r1 r2 : ℝ),
    G.Nonempty ∧
    (∀ g ∈ G, IsHyperbolicIsometry 4 g) ∧
    (∀ g1 ∈ G, ∀ g2 ∈ G, g1.comp g2 ∈ G) ∧
    (∀ (i : Fin p) (j : Fin q), ∀ g ∈ G,
      ∃ (i' : Fin p) (j' : Fin q), 0 < (g (1, W i j)).1 ∧ kleinAct g (W i j) = W i' j') ∧
    0 < r1 ∧ 0 < r2 ∧
    (∀ z : ℝ × EuclideanSpace ℝ (Fin 4),
      minkowskiInner z z = -1 → 0 < z.1 → (∀ g ∈ G, g z = z) →
        minkowskiInner e1 z = 0 ∧ minkowskiInner e2 z = 0 ∧
        minkowskiInner e3 z = 0 ∧ minkowskiInner e4 z = 0 ∧
        minkowskiInner e1 e1 = 1 ∧ minkowskiInner e2 e2 = 1 ∧
        minkowskiInner e3 e3 = 1 ∧ minkowskiInner e4 e4 = 1 ∧
        minkowskiInner e1 e2 = 0 ∧ minkowskiInner e1 e3 = 0 ∧ minkowskiInner e1 e4 = 0 ∧
        minkowskiInner e2 e3 = 0 ∧ minkowskiInner e2 e4 = 0 ∧ minkowskiInner e3 e4 = 0 ∧
        (∀ (i : Fin p) (j : Fin q), ∃ t : ℝ, 0 < t ∧
          ((1 : ℝ), W i j) = t • (z +
            (r1 * Real.cos (2 * Real.pi * (i.1 : ℝ) / (p : ℝ))) • e1 +
            (r1 * Real.sin (2 * Real.pi * (i.1 : ℝ) / (p : ℝ))) • e2 +
            (r2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))) • e3 +
            (r2 * Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))) • e4)) ∧
        (∀ (i0 i1 : Fin p) (j0 j1 : Fin q),
          i1.1 = (i0.1 + 1) % p → j1.1 = (j0.1 + 1) % q →
            minkowskiInner (1, W i0 j0) (1, W i1 j0) /
              (minkowskiInner (1, W i0 j0) z * minkowskiInner (1, W i1 j0) z) =
            minkowskiInner (1, W i0 j0) (1, W i0 j1) /
              (minkowskiInner (1, W i0 j0) z * minkowskiInner (1, W i0 j1) z)))

/-- Lorentz-Cartan fixed-point theorem: every nonempty finite multiplication-closed family in the
orthochronous Lorentz group `O^+(1, n)` fixes a point `p` of `kleinBall n`, and a single boost
`h` in `O^+(1, n)` with two-sided inverse `hInv` sends `p` to `0` and conjugates every element of
`G` into a norm-preserving linear orthogonal transformation of `R^n`. -/
theorem lorentz_cartan_fixed_point (n : ℕ)
    (G : Finset ((ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))))
    (hGne : G.Nonempty)
    (hGiso : ∀ g ∈ G, IsHyperbolicIsometry n g)
    (hGmul : ∀ g1 ∈ G, ∀ g2 ∈ G, g1.comp g2 ∈ G) :
    ∃ (p : EuclideanSpace ℝ (Fin n))
      (h hInv : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))),
      p ∈ kleinBall n ∧
      (∀ g ∈ G, kleinAct g p = p) ∧
      IsHyperbolicIsometry n h ∧
      IsHyperbolicIsometry n hInv ∧
      h.comp hInv = LinearMap.id ∧
      hInv.comp h = LinearMap.id ∧
      kleinAct h p = 0 ∧
      (∀ g ∈ G, ∃ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ x : EuclideanSpace ℝ (Fin n),
          ((h.comp (g.comp hInv)) (1, x)).1 = 1 ∧
          kleinAct (h.comp (g.comp hInv)) x = L x) := by
  sorry

/-- Intrinsic projective-hyperbolic rigidity of uniform `(p, q)`-duoprisms: every compact, ideal,
or hyperideal realization `W` satisfying `IsProjectiveUniformDuoprism p q W` (`3 <= p`, `3 <= q`)
is mapped pointwise by an explicit element `h` of `O^+(1, 4)` onto `s * duoprismVertex p q` for a
positive radial scale `s > 0` (so its vertex set becomes `s * duoprism p q` with no extra moduli).
-/
theorem projective_duoprism_hyperbolic_rigidity (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (W : Fin p → Fin q → EuclideanSpace ℝ (Fin 4))
    (hW : IsProjectiveUniformDuoprism p q W) :
    ∃ (h : (ℝ × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 4))) (s : ℝ),
      IsHyperbolicIsometry 4 h ∧ 0 < s ∧
      (∀ (i : Fin p) (j : Fin q),
        0 < (h (1, W i j)).1 ∧ kleinAct h (W i j) = s • duoprismVertex p q i j) := by
  sorry

/-- Universal two-dimensional positive theorem: every non-hemi convex uniform `2`-polytope (every
convex regular polygon) tiles the hyperbolic plane `H^2` on its own. -/
theorem uniform_polygon_tiles_hyperbolic_plane
    (V : Finset (EuclideanSpace ℝ (Fin 2)))
    (hV : IsUniformPolytope 2 V) (hnhemi : ¬ IsHemipolytope V) :
    TilesHyperbolicSpace 2 V := by
  sorry

/-- Universal three-dimensional positive theorem (confirming Ian Agol's 2022 conjecture in full
generality without case classification): every non-hemi convex uniform `3`-polytope (including all
Platonic solids, all Archimedean solids, all uniform prisms, and all uniform antiprisms) tiles
hyperbolic `3`-space `H^3` on its own via a locally finite noncompact facet-to-facet reflection
tiling. -/
theorem uniform_polyhedron_tiles_hyperbolic_three_space
    (V : Finset (EuclideanSpace ℝ (Fin 3)))
    (hV : IsUniformPolytope 3 V) (hnhemi : ¬ IsHemipolytope V) :
    TilesHyperbolicSpace 3 V := by
  sorry

/-- For every `p >= 7` and `q >= 3` with
`cot(pi / p)^2 <= (2 * cos(2 * pi / p) - 1) * cot(pi / q)^2`, the uniform `(p, q)`-duoprism has
`p * q` vertices, is a convex uniform `4`-polytope, is not a hemipolytope, and admits no
monohedral tiling of `H^4` (compact, paracompact, or noncompact); for every `p >= 7` this holds
for infinitely many `q`, including the `98`-vertex witness `(p, q) = (7, 14)`. -/
theorem duoprism_uniform_nonhemi_and_no_hyperbolic_tiling :
    (∀ p q : ℕ, 7 ≤ p → 3 ≤ q →
      (Real.tan (Real.pi / (p : ℝ)))⁻¹ ^ 2 ≤
        (2 * Real.cos (2 * Real.pi / (p : ℝ)) - 1) * (Real.tan (Real.pi / (q : ℝ)))⁻¹ ^ 2 →
      (duoprism p q).card = p * q ∧
      IsUniformPolytope 4 (duoprism p q) ∧
      ¬ IsHemipolytope (duoprism p q) ∧
      ¬ TilesHyperbolicSpace 4 (duoprism p q)) ∧
    (∀ p : ℕ, 7 ≤ p →
      Set.Infinite {q : ℕ | 3 ≤ q ∧
        IsUniformPolytope 4 (duoprism p q) ∧
        ¬ IsHemipolytope (duoprism p q) ∧
        ¬ TilesHyperbolicSpace 4 (duoprism p q)}) ∧
    ((duoprism 7 14).card = 98 ∧
      IsUniformPolytope 4 (duoprism 7 14) ∧
      ¬ IsHemipolytope (duoprism 7 14) ∧
      ¬ TilesHyperbolicSpace 4 (duoprism 7 14)) := by
  sorry

/-- In every dimension `n >= 4`, the uniform duoprismatic hyperprism `duoprismHyperprism n 7 14`
is a non-hemi convex uniform `n`-polytope that admits no monohedral tiling of `H^n`. -/
theorem duoprism_hyperprism_no_hyperbolic_tiling (n : ℕ) (hn : 4 ≤ n) :
    IsUniformPolytope n (duoprismHyperprism n 7 14) ∧
    ¬ IsHemipolytope (duoprismHyperprism n 7 14) ∧
    ¬ TilesHyperbolicSpace n (duoprismHyperprism n 7 14) := by
  sorry

/-- Among all equal uniform duoprisms `duoprism p p` (`p >= 3`), proper-ridge dihedral
integrality holds if and only if `p in {4, 6, 8}`, realized at `s = sqrt (phi^(-3))` for
`p = 4` (the compact order-`5` hypercubic `{4, 3, 3, 5}` honeycomb, angle `2 * pi / 5`), at
`s = 1 / sqrt 6` for `p = 6` (right-angled hexagonal ridges with ideal square ridges), and at
`s = sqrt (5 * sqrt 2 - 7)` for `p = 8` (compact octagonal duoprism scale with angles `2 * pi / 3`
and `pi / 4`). -/
theorem equal_duoprism_proper_ridge_classification :
    (∀ p : ℕ, 3 ≤ p →
      ((∃ s : ℝ, IsEqualDuoprismProperAdmissible p s) ↔ p = 4 ∨ p = 6 ∨ p = 8)) ∧
    (let s4 : ℝ := Real.sqrt (goldenRatio⁻¹ ^ 3)
     IsEqualDuoprismProperAdmissible 4 s4 ∧
     hypDihedralAngle s4 1 1 0 = 2 * Real.pi / 5) ∧
    (let s6 : ℝ := (Real.sqrt 6)⁻¹
     let d6 : ℝ := (Real.tan (Real.pi / 6))⁻¹
     IsEqualDuoprismProperAdmissible 6 s6 ∧
     2 * s6 ^ 2 * d6 ^ 2 = 1 ∧
     hypDihedralAngle s6 d6 d6 (Real.cos (2 * Real.pi / 6)) = Real.pi / 2) ∧
    (let s8 : ℝ := Real.sqrt (5 * Real.sqrt 2 - 7)
     let d8 : ℝ := (Real.tan (Real.pi / 8))⁻¹
     IsEqualDuoprismProperAdmissible 8 s8 ∧
     hypDihedralAngle s8 d8 d8 (Real.cos (2 * Real.pi / 8)) = 2 * Real.pi / 3 ∧
     hypDihedralAngle s8 d8 d8 0 = Real.pi / 4) := by
  sorry

/-- Golden dihedral resonance and tetrahedral-ridge Diophantine isolation for the Conway-Guy grand
antiprism: across all radial Beltrami-Klein scales `0 < s < 2 * sqrt 2 / phi^2` at which all `320`
facet hyperplanes meet the open unit ball, `s_* = sqrt (4 / phi^3) = 2 * sqrt (sqrt 5 - 2)` is the
unique scale making the pentagonal-ridge dihedral angle between adjacent pentagonal antiprism facets
an integer submultiple `2 * pi / k` (`k >= 3`); at `s_*` the three grand-antiprism ridge angles and
the `120`-cell dodecahedral angle at facet distance `d_2` lock simultaneously to `2 * pi / 3`,
`3 * pi / 5`, `4 * pi / 5`, and `pi / 2`; and any integer dihedral angle sum `2 * pi` around a
tetrahedral-tetrahedral ridge (including any `k_4` flat summands of `pi`) forces the unique
multiplicity tuple `(k_1, k_2, k_3, k_4) = (0, 2, 0, 0)` requiring two pentagonal-antiprism sectors.
-/
theorem grand_antiprism_golden_resonance :
    let d1 : ℝ := goldenRatio / 2; let d2 : ℝ := goldenRatio ^ 2 / (2 * Real.sqrt 2)
    let c1 : ℝ := goldenRatio / 2; let c2 : ℝ := Real.sqrt (5 / 8)
    let c3 : ℝ := (1 + 3 * Real.sqrt 5) / 8; let sStar : ℝ := Real.sqrt (4 / goldenRatio ^ 3)
    (sStar ^ 2 = 4 * (Real.sqrt 5 - 2) ∧ 0 < sStar ∧ sStar < 1 ∧
      sStar < 2 * Real.sqrt 2 / goldenRatio ^ 2) ∧
    (∀ s : ℝ, 0 < s → s < 2 * Real.sqrt 2 / goldenRatio ^ 2 →
      ((∃ k : ℕ, 3 ≤ k ∧ hypDihedralAngle s d1 d1 c1 = 2 * Real.pi / (k : ℝ)) ↔ s = sStar)) ∧
    hypDihedralAngle sStar d1 d1 c1 = 2 * Real.pi / 3 ∧
    hypDihedralAngle sStar d1 d2 c2 = 3 * Real.pi / 5 ∧
    hypDihedralAngle sStar d2 d2 c3 = 4 * Real.pi / 5 ∧
    hypDihedralAngle sStar d2 d2 c1 = Real.pi / 2 ∧
    (∀ k1 k2 k3 k4 : ℕ,
      (k1 : ℝ) * hypDihedralAngle sStar d1 d1 c1 +
        (k2 : ℝ) * hypDihedralAngle sStar d1 d2 c2 +
        ((k3 + 1 : ℕ) : ℝ) * hypDihedralAngle sStar d2 d2 c3 +
        (k4 : ℝ) * Real.pi = 2 * Real.pi ↔
      k1 = 0 ∧ k2 = 2 ∧ k3 = 0 ∧ k4 = 0) := by
  sorry

/-- Sharp dimension dichotomy for monohedral hyperbolic tilings by non-hemi convex uniform
polytopes across dimensions `n >= 2`: every non-hemi uniform `n`-polytope tiles hyperbolic
`n`-space if and only if `n = 2` or `n = 3`. -/
theorem hyperbolic_tiling_dimension_dichotomy (n : ℕ) (hn : 2 ≤ n) :
    (∀ V : Finset (EuclideanSpace ℝ (Fin n)),
      IsUniformPolytope n V → ¬ IsHemipolytope V → TilesHyperbolicSpace n V) ↔
    n = 2 ∨ n = 3 := by
  sorry

/-- Negative answer to the question whether every non-hemi uniform polytope tiles hyperbolic space
on its own (allowing compact, paracompact, and noncompact tilings): it is false that every non-hemi
convex uniform `n`-polytope (`n >= 2`) admits a monohedral locally finite facet-to-facet tiling of
hyperbolic `n`-space, witnessed in dimension `4` by infinitely many uniform `(p, q)`-duoprisms
(starting at the `98`-vertex `duoprism 7 14`) and in every dimension `n >= 4` by the uniform
duoprismatic hyperprism `duoprismHyperprism n 7 14`. -/
theorem not_every_nonhemi_uniform_polytope_tiles_hyperbolic_space :
    ¬ (∀ (n : ℕ), 2 ≤ n →
      ∀ (V : Finset (EuclideanSpace ℝ (Fin n))),
        IsUniformPolytope n V → ¬ IsHemipolytope V → TilesHyperbolicSpace n V) := by
  sorry

end Mathoverflow420743

end
