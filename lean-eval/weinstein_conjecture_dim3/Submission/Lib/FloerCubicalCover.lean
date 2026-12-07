-- Adapted from: here:o028
import Mathlib

/-! # Floer towers from the cubical universal cover of a torus

The lifted cellular boundary contracts onto the origin. A perturbation lowering
skeletal dimension by at least two leaves every nonzero fiber coefficient at
the origin nontrivial in homology. -/

noncomputable section

namespace Submission.Lib.FloerCubicalCover

/-- A cell in the product cell structure on the integer lattice. In the
new coordinate it is either a vertex at k or the edge from k to k+1. -/
inductive Cell : ℕ → Type
  | point : Cell 0
  | vert {n} : ℤ → Cell n → Cell (n+1)
  | edge {n} : ℤ → Cell n → Cell (n+1)

def Cell.dim : {n : ℕ} → Cell n → ℕ
  | _, .point => 0
  | _, .vert _ c => c.dim
  | _, .edge _ c => c.dim + 1

def origin : (n : ℕ) → Cell n
  | 0 => .point
  | n+1 => .vert 0 (origin n)

abbrev Chain (W : Type*) [AddCommGroup W] (n : ℕ) := Cell n →₀ W

private def pathSum {A : Type*} [AddCommGroup A] (f : ℤ → A) : ℤ → A
  | .ofNat n => ∑ j ∈ Finset.range n, f j
  | .negSucc n => -(∑ j ∈ Finset.range (n+1), f (-(j:ℤ)-1))

private theorem pathSum_zero {A : Type*} [AddCommGroup A] (f : ℤ → A) : pathSum f 0 = 0 := by
  simp [pathSum]

private theorem pathSum_succ {A : Type*} [AddCommGroup A] (f : ℤ → A) (k : ℤ) :
    pathSum f (k+1) = pathSum f k + f k := by
  cases k with
  | ofNat n => exact Finset.sum_range_succ _ _
  | negSucc n =>
    cases n with
    | zero => simp [pathSum, Int.negSucc_eq]
    | succ n =>
      change -(∑ j ∈ Finset.range (n+1), f (-(j:ℤ)-1)) =
        -(∑ j ∈ Finset.range (n+1+1), f (-(j:ℤ)-1)) + f _
      rw [Finset.sum_range_succ _ (n+1)]
      simp only [Nat.cast_add, Nat.cast_one, Int.negSucc_eq]
      rw [show -((n:ℤ)+1)-1 = -((n+1)+1) by ring]
      abel

variable {W : Type*} [AddCommGroup W] {n : ℕ}

/-- Place a chain above a vertex in the first coordinate. -/
def vertex (k : ℤ) : Chain W n →ₗ[ℤ] Chain W (n+1) :=
  Finsupp.lmapDomain W ℤ (.vert k)

/-- Cross a chain with an oriented unit edge. -/
def edge (k : ℤ) : Chain W n →ₗ[ℤ] Chain W (n+1) :=
  Finsupp.lmapDomain W ℤ (.edge k)

def segment (k : ℤ) : Chain W n →ₗ[ℤ] Chain W (n+1) := pathSum edge k

private theorem segment_zero : segment 0 = (0 : Chain W n →ₗ[ℤ] Chain W (n+1)) :=
  pathSum_zero edge

private theorem segment_succ (k : ℤ) : segment (k+1) = segment k + (edge k : Chain W n →ₗ[ℤ] _) :=
  pathSum_succ edge k

private theorem vertex_single (k : ℤ) (c : Cell n) (x : W) :
    vertex k (Finsupp.single c x) = Finsupp.single (.vert k c) x :=
  Finsupp.mapDomain_single

private theorem edge_single (k : ℤ) (c : Cell n) (x : W) :
    edge k (Finsupp.single c x) = Finsupp.single (.edge k c) x :=
  Finsupp.mapDomain_single

def boundaryCell : {n : ℕ} → (c : Cell n) → W →ₗ[ℤ] Chain W n
  | _, .point => 0
  | _, .vert k c => vertex k ∘ₗ boundaryCell c
  | _, .edge k c =>
    (vertex (k+1) - vertex k) ∘ₗ Finsupp.lsingle c - edge k ∘ₗ boundaryCell c

def boundary : Chain W n →ₗ[ℤ] Chain W n := Finsupp.lsum ℤ boundaryCell

def homotopyCell : {n : ℕ} → (c : Cell n) → W →ₗ[ℤ] Chain W n
  | _, .point => 0
  | _, .vert k c => segment k ∘ₗ Finsupp.lsingle c + vertex 0 ∘ₗ homotopyCell c
  | _, .edge _ _ => 0

def homotopy : Chain W n →ₗ[ℤ] Chain W n := Finsupp.lsum ℤ homotopyCell

def augCell : {n : ℕ} → Cell n → W →ₗ[ℤ] W
  | _, .point => LinearMap.id
  | _, .vert _ c => augCell c
  | _, .edge _ _ => 0

def augmentation : Chain W n →ₗ[ℤ] W := Finsupp.lsum ℤ augCell

def includeOrigin (n : ℕ) : W →ₗ[ℤ] Chain W n := Finsupp.lsingle (origin n)

private theorem boundary_single (c : Cell n) (v : W) :
    boundary (Finsupp.single c v) = boundaryCell c v := Finsupp.lsum_single .. 

private theorem homotopy_single (c : Cell n) (v : W) :
    homotopy (Finsupp.single c v) = homotopyCell c v := Finsupp.lsum_single ..

private theorem augmentation_single (c : Cell n) (v : W) :
    augmentation (Finsupp.single c v) = augCell c v := Finsupp.lsum_single ..

theorem boundary_vertex (k : ℤ) (z : Chain W n) :
    boundary (vertex k z) = vertex k (boundary z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single c x => rw [vertex_single, boundary_single, boundary_single]; rfl

theorem boundary_edge (k : ℤ) (z : Chain W n) :
    boundary (edge k z) = vertex (k+1) z - vertex k z - edge k (boundary z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single c x => rw [edge_single, boundary_single, boundary_single]; rfl

theorem homotopy_vertex (k : ℤ) (z : Chain W n) :
    homotopy (vertex k z) = segment k z + vertex 0 (homotopy z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single c x => rw [vertex_single, homotopy_single, homotopy_single]; rfl

theorem homotopy_edge (k : ℤ) (z : Chain W n) : homotopy (edge k z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single c x => rw [edge_single, homotopy_single]; rfl

private theorem includeOrigin_succ (x : W) : includeOrigin (n+1) x = vertex 0 (includeOrigin n x) :=
  (vertex_single ..).symm

private theorem boundary_segment (k : ℤ) (z : Chain W n) :
    boundary (segment k z) = vertex k z - vertex 0 z - segment k (boundary z) := by
  induction k using Int.inductionOn' _ 0 with
  | zero => simp [segment_zero]
  | succ k _ ih => rw [segment_succ]; simp only [LinearMap.add_apply, map_add, ih, boundary_edge]; abel
  | pred k _ ih =>
    have hs : segment k = segment (k-1) + (edge (k-1) : Chain W n →ₗ[ℤ] _) := by
      simpa using segment_succ (W := W) (n := n) (k-1)
    rw [hs] at ih
    simp only [LinearMap.add_apply, map_add, boundary_edge, sub_add_cancel] at ih
    linear_combination (norm := abel) ih

theorem boundary_sq (z : Chain W n) : boundary (boundary z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single c x =>
    induction c with
    | point => rw [boundary_single]; simp [boundaryCell]
    | vert k c ih =>
      rw [← vertex_single, boundary_vertex, boundary_vertex, ih, map_zero]
    | edge k c ih =>
      rw [← edge_single, boundary_edge, map_sub, map_sub, boundary_vertex, boundary_vertex,
        boundary_edge, ih, map_zero]
      abel

theorem contraction (z : Chain W n) :
    boundary (homotopy z) + homotopy (boundary z) = z - includeOrigin n (augmentation z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add]
    linear_combination (norm := abel) hf + hg
  | single c x =>
    induction c with
    | point =>
      simp [homotopy_single, boundary_single, augmentation_single, homotopyCell,
        boundaryCell, augCell, includeOrigin, origin]
    | vert k c ih =>
      rw [augmentation_single, ← vertex_single, homotopy_vertex, map_add, boundary_segment,
        boundary_vertex, boundary_vertex, homotopy_vertex]
      rw [augmentation_single] at ih
      change _ = _ - includeOrigin _ (augCell c x)
      rw [includeOrigin_succ]
      have h := congrArg (vertex 0 (W := W)) ih
      simp only [map_add, map_sub] at h
      linear_combination (norm := abel) h
    | edge k c ih =>
      rw [augmentation_single, ← edge_single, homotopy_edge, map_zero, boundary_edge, map_sub, map_sub,
        homotopy_vertex, homotopy_vertex, homotopy_edge, segment_succ]
      change _ = _ - includeOrigin _ 0
      rw [map_zero, LinearMap.add_apply]
      abel

theorem origin_equations (n : ℕ) (v : W) : augmentation (includeOrigin n v) = v ∧
    boundary (includeOrigin n v) = 0 ∧ homotopy (includeOrigin n v) = 0 := by
  induction n with
  | zero =>
    simp [includeOrigin, homotopy_single, boundary_single, augmentation_single, augCell,
      origin, homotopyCell, boundaryCell]
  | succ n ih =>
    constructor
    · exact (augmentation_single (.vert 0 (origin n)) v).trans
        ((augmentation_single (origin n) v).symm.trans ih.1)
    · rw [includeOrigin_succ, boundary_vertex, homotopy_vertex, ih.2.1, ih.2.2, segment_zero]
      simp

/-- Filtration by the dimension of the supporting cells in the base torus. -/
def skeleton (W : Type*) [AddCommGroup W] (n : ℕ) (p : ℤ) : Submodule ℤ (Chain W n) :=
  Finsupp.supported W ℤ {c | (c.dim : ℤ) ≤ p}

private theorem single_mem_skeleton (c : Cell n) (x : W) {p : ℤ} (hp : (c.dim : ℤ) ≤ p) :
    Finsupp.single c x ∈ skeleton W n p := Finsupp.single_mem_supported ℤ x hp

private theorem map_mem_on_cells {Z : Type*} [AddCommGroup Z] (f : Chain W n →ₗ[ℤ] Z)
    {T : Submodule ℤ Z} {p : ℤ} (hcell : ∀ (c : Cell n) (x : W),
      (c.dim : ℤ) ≤ p → f (Finsupp.single c x) ∈ T) (z : Chain W n)
    (hz : z ∈ skeleton W n p) : f z ∈ T := by
  have h := (Finsupp.mem_supported ℤ z).mp hz
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  exact T.sum_mem fun i hi => hcell i (z i) (h hi)

theorem skeleton_total (z : Chain W n) : z ∈ skeleton W n n := by
  apply (Finsupp.mem_supported ℤ z).mpr
  intro c _
  change (c.dim : ℤ) ≤ n
  clear * - c
  induction c with
  | point => rfl
  | vert _ _ hc => simp [Cell.dim]; omega
  | edge _ _ hc => simp [Cell.dim]; omega

theorem skeleton_neg {p : ℤ} (hp : p < 0) {z : Chain W n} (hz : z ∈ skeleton W n p) :
    z = 0 := by
  ext c
  exact (Finsupp.mem_supported' ℤ z).mp hz c (show ¬ (c.dim : ℤ) ≤ p by omega)

private theorem origin_dim (n : ℕ) : (origin n).dim = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem origin_mem_skeleton (n : ℕ) (v : W) : includeOrigin n v ∈ skeleton W n 0 :=
  single_mem_skeleton _ _ (by simp [origin_dim])

private theorem vertex_skeleton (k : ℤ) {p : ℤ} (z : Chain W n) (hz : z ∈ skeleton W n p) :
    vertex k z ∈ skeleton W (n+1) p := by
  refine map_mem_on_cells _ (fun c x hc => ?_) z hz
  rw [vertex_single]
  exact single_mem_skeleton _ _ hc

private theorem edge_skeleton (k : ℤ) {p : ℤ} (z : Chain W n) (hz : z ∈ skeleton W n p) :
    edge k z ∈ skeleton W (n+1) (p+1) := by
  refine map_mem_on_cells _ (fun c x hc => ?_) z hz
  rw [edge_single]
  exact single_mem_skeleton _ _ (by simpa [Cell.dim] using hc)

private theorem segment_skeleton (k : ℤ) {p : ℤ} (z : Chain W n) (hz : z ∈ skeleton W n p) :
    segment k z ∈ skeleton W (n+1) (p+1) := by
  let S := skeleton W (n+1) (p+1)
  induction k using Int.inductionOn' _ 0 with
  | zero => rw [segment_zero, LinearMap.zero_apply]; exact S.zero_mem
  | succ k _ ih => rw [segment_succ]; exact S.add_mem ih (edge_skeleton k z hz)
  | pred k _ ih =>
    have he := congrArg (fun L : Chain W n →ₗ[ℤ] Chain W (n+1) => L z) (segment_succ (k-1))
    simp only [sub_add_cancel, LinearMap.add_apply] at he
    rw [eq_sub_of_add_eq he.symm]
    exact S.sub_mem ih (edge_skeleton _ z hz)

/-- The contraction raises base dimension by at most one. -/
theorem homotopy_skeleton {p : ℤ} (z : Chain W n) (hz : z ∈ skeleton W n p) :
    homotopy z ∈ skeleton W n (p+1) := by
  apply map_mem_on_cells _ _ z hz
  intro c x hc
  clear z hz
  induction c with
  | point =>
    rw [homotopy_single]
    exact (skeleton W 0 _).zero_mem
  | vert k c ih =>
    rw [← vertex_single, homotopy_vertex]
    exact (skeleton W _ _).add_mem (segment_skeleton k _ (single_mem_skeleton c x hc))
      (vertex_skeleton 0 _ (ih hc))
  | edge k c ih =>
    rw [← edge_single, homotopy_edge]
    exact (skeleton W _ _).zero_mem

variable {W : Type*} [AddCommGroup W] {n : ℕ}

/-- The leading part of the differential on the torus cover is cellular
boundary. All other matrix entries drop the base filtration by at least two. -/
def HasCellularBoundary (D : Chain W n →ₗ[ℤ] Chain W n) : Prop :=
  ∀ (p : ℤ) (z : Chain W n), z ∈ skeleton W n p → D z - boundary z ∈ skeleton W n (p-2)

theorem origin_cycle {D : Chain W n →ₗ[ℤ] Chain W n} (hD : HasCellularBoundary D) (v : W) :
    D (includeOrigin n v) = 0 := by
  have h := skeleton_neg (by decide : (0:ℤ)-2 < 0) (hD 0 _ (origin_mem_skeleton n v))
  simpa only [(origin_equations n v).2.1, sub_zero] using h

/-- Every nonzero coefficient at the origin survives in homology, for any
square-zero differential with the indicated leading boundary. If an origin
chain were a boundary, contraction would lower the base filtration of a
primitive, all the way below dimension zero. -/
theorem origin_not_boundary {D : Chain W n →ₗ[ℤ] Chain W n} (hD : HasCellularBoundary D)
    (hDD : ∀ z, D (D z) = 0) {v : W} (hv : v ≠ 0) (w : Chain W n) :
    D w ≠ includeOrigin n v := by
  let e := D - boundary
  let o := includeOrigin n v
  have reduce (z : Chain W n) (hz : D z = o) :
      D (-(e (homotopy z) + homotopy (e z))) = o := by
    have h := congrArg D (contraction z)
    rw [map_add, map_sub, origin_cycle hD, sub_zero] at h
    have hd (x : Chain W n) : boundary x = D x - e x := by
      change _ = _ - (D x - boundary x)
      abel
    rw [hd (homotopy z), map_sub, hDD, hd z, hz, map_sub, (origin_equations n v).2.2] at h
    simp only [zero_sub, map_neg] at h
    rw [map_neg, map_add]
    linear_combination (norm := abel) h
  have descend (k : ℕ) : ∀ z : Chain W n, z ∈ skeleton W n ((k:ℤ)-1) → D z ≠ o := by
    induction k with
    | zero =>
      intro z h hz
      have he := skeleton_neg (by decide : (0:ℤ)-1 < 0) h
      rw [he, map_zero] at hz
      exact hv (by rw [← (origin_equations n v).1]; change augmentation o = 0; rw [← hz, map_zero])
    | succ k ih =>
      intro z h hz
      have hk : z ∈ skeleton W n (k:ℤ) := by simpa using h
      have h₁ : e (homotopy z) ∈ skeleton W n ((k:ℤ)-1) := by
        simpa only [e, LinearMap.sub_apply, show (k:ℤ)+1-2 = k-1 by ring] using hD ((k:ℤ)+1) _ (homotopy_skeleton z hk)
      have h₂ : homotopy (e z) ∈ skeleton W n ((k:ℤ)-1) := by
        simpa only [show (k:ℤ)-2+1 = k-1 by ring] using homotopy_skeleton (e z) (hD k z hk)
      exact ih _ ((skeleton W n _).neg_mem ((skeleton W n _).add_mem h₁ h₂)) (reduce z hz)
  apply descend (n+1) w
  simpa using skeleton_total w

/-- The integer coefficient index records the projective Dirac generator
above a base cell. Neighboring indices differ in grading by two. -/
def Homogeneous {R : Type*} [AddCommGroup R] (shift d : ℤ) (z : Chain (ℤ →₀ R) n) : Prop :=
  ∀ c i, z c i ≠ 0 → d = shift + (c.dim : ℤ) + 2*i

/-- With coefficients in the regular local system of the Picard torus,
the cellular calculation gives a tower in both grading directions. -/
theorem twisted_tower {R : Type*} [Ring R] [Nontrivial R]
    (D : Chain (ℤ →₀ R) n →ₗ[ℤ] Chain (ℤ →₀ R) n)
    (hD : HasCellularBoundary D) (hDD : ∀ z, D (D z) = 0) (shift i : ℤ) :
    ∃ z : Chain (ℤ →₀ R) n, Homogeneous shift (shift+2*i) z ∧ D z = 0 ∧ ∀ w, D w ≠ z := by
  classical
  let v := Finsupp.single i (1:R)
  have hv : v ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  refine ⟨includeOrigin n v, ?_, origin_cycle hD v, origin_not_boundary hD hDD hv⟩
  intro c j h
  change (Finsupp.single (origin n) v c) j ≠ 0 at h
  obtain rfl : origin n = c := by
    by_contra h'
    simp [Finsupp.single_eq_of_ne (Ne.symm h')] at h
  have hij : i = j := by
    by_contra h'
    simp [v, Finsupp.single_eq_of_ne (Ne.symm h')] at h
  simp [origin_dim, hij]

end Submission.Lib.FloerCubicalCover
