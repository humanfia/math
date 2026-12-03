module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_polyhedral_higher_extension.KGeometry

/-!
# Homotopy extension over a finite geometric simplicial complex

A homotopy given on the faces of dimension at most `m` of a finite complex `K`, compatible with
the face maps and starting at the restriction of a map `g : K.space → Y`, extends to a homotopy
of `g` on all of `K`: dimension by dimension, using the cylinder retraction of a simplex
(`extendBoundaryHomotopy` of `LeanPool.HopfProblem`, file
`LeanPool/HopfProblem/Hurewicz/SecondHurewicz.lean`) and the gluing of face homotopies on the
boundary of a simplex (`glueFaceHomotopies`, same file).

As a consequence, a map which is constant on the faces of dimension `< j` can be deformed to a
map which is constant on the faces of dimension `≤ j`, when `π_j` vanishes.
-/

open Mathoverflow1973 SecondHurewicz.SimplyConnected
open scoped unitInterval

noncomputable section

namespace Submission.Obl.hs304_polyhedral_higher_extension

variable {N : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)}

namespace KFace

theorem face_face {k : ℕ} (f : KFace K (k + 2)) {i j : Fin (k + 2)} (hij : i ≤ j) :
    (f.face j.succ).face i = (f.face i.castSucc).face j := by
  ext1
  simp only [face_s, vtx_face]
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hij),
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hij)]
  exact Finset.erase_right_comm

end KFace

variable {Y : Type} [TopologicalSpace Y]

/-- A family of homotopies on the `k`-dimensional faces, starting at `g`, whose restrictions to
the boundaries of `(k+1)`-dimensional faces are compatible. -/
structure HLevel (g : C(K.space, Y)) (k : ℕ) where
  /-- the homotopy on each face -/
  H : KFace K k → C(I × FirstHurewicz.Simplex k, Y)
  zero : ∀ f x, H f (0, x) = g (f.σ x)
  coh : ∀ f : KFace K (k + 1), FaceCompatible (fun i => H (f.face i))

variable {g : C(K.space, Y)}

/-- Boundary compatibility follows from compatibility with a family one dimension lower. -/
theorem coh_of_face {k : ℕ} (H : KFace K (k + 1) → C(I × FirstHurewicz.Simplex (k + 1), Y))
    (H' : KFace K k → C(I × FirstHurewicz.Simplex k, Y))
    (hH : ∀ (f : KFace K (k + 1)) (i : Fin (k + 2)) (r : I) (u : FirstHurewicz.Simplex k),
      H f (r, FirstHurewicz.simplexFace k i u) = H' (f.face i) (r, u))
    (f : KFace K (k + 2)) : FaceCompatible (fun i => H (f.face i)) := by
  apply faceCompatible_of_cofaceCompatible
  intro i j hij r u
  simp only [hH, KFace.face_face f hij]

/-- The next level: extend the glued boundary homotopies over each face. -/
def HLevel.nextH {k : ℕ} (L : HLevel g k) (f : KFace K (k + 1)) :
    C(I × FirstHurewicz.Simplex (k + 1), Y) :=
  extendBoundaryHomotopy (g.comp f.σ)
    (glueFaceHomotopies (fun i => L.H (f.face i)) (L.coh f)) (by
      intro b
      rw [glueFaceHomotopies_zero _ _ (g.comp f.σ) (fun i s => by
        rw [L.zero, ContinuousMap.comp_apply, KFace.σ_face]) b])

theorem HLevel.nextH_face {k : ℕ} (L : HLevel g k) (f : KFace K (k + 1)) (i : Fin (k + 2))
    (r : I) (u : FirstHurewicz.Simplex k) :
    L.nextH f (r, FirstHurewicz.simplexFace k i u) = L.H (f.face i) (r, u) := by
  rw [HLevel.nextH, extendBoundaryHomotopy_face]
  exact glueFaceHomotopies_face _ _ i r u

/-- The next level. -/
def HLevel.next {k : ℕ} (L : HLevel g k) : HLevel g (k + 1) where
  H := L.nextH
  zero _ x := extendBoundaryHomotopy_bottom _ _ _ x
  coh f := coh_of_face L.nextH L.H L.nextH_face f

theorem HLevel.next_face {k : ℕ} (L : HLevel g k) (f : KFace K (k + 1)) (i : Fin (k + 2))
    (r : I) (u : FirstHurewicz.Simplex k) :
    L.next.H f (r, FirstHurewicz.simplexFace k i u) = L.H (f.face i) (r, u) :=
  L.nextH_face f i r u

section Tower

variable (m : ℕ) (low : ∀ k, k ≤ m → HLevel g k)

/-- Levels given up to dimension `m`, extended above. -/
def tower : ∀ k, HLevel g k
  | 0 => low 0 (Nat.zero_le m)
  | k + 1 => if hk : k + 1 ≤ m then low (k + 1) hk else (tower k).next

theorem tower_of_le : ∀ k (hk : k ≤ m), tower m low k = low k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [tower, dite_eq_left hk]

theorem tower_face
    (hlow : ∀ k (hk : k + 1 ≤ m) (f : KFace K (k + 1)) (i : Fin (k + 2)) (r : I)
      (u : FirstHurewicz.Simplex k),
      (low (k + 1) hk).H f (r, FirstHurewicz.simplexFace k i u) =
        (low k (Nat.le_of_succ_le hk)).H (f.face i) (r, u))
    (k : ℕ) (f : KFace K (k + 1)) (i : Fin (k + 2)) (r : I) (u : FirstHurewicz.Simplex k) :
    (tower m low (k + 1)).H f (r, FirstHurewicz.simplexFace k i u) =
      (tower m low k).H (f.face i) (r, u) := by
  by_cases hk : k + 1 ≤ m
  · rw [tower_of_le m low (k + 1) hk, tower_of_le m low k (Nat.le_of_succ_le hk)]
    exact hlow k hk f i r u
  · have : tower m low (k + 1) = (tower m low k).next := by
      simp only [tower, dite_eq_right hk]
    rw [this]
    exact HLevel.next_face _ f i r u

end Tower

theorem coh_low {k : ℕ} (H : ∀ k', k' ≤ k → KFace K k' → C(I × FirstHurewicz.Simplex k', Y))
    (hface : ∀ k' (hk : k' + 1 ≤ k) (f : KFace K (k' + 1)) (i : Fin (k' + 2)) (r : I)
      (u : FirstHurewicz.Simplex k'),
      H (k' + 1) hk f (r, FirstHurewicz.simplexFace k' i u) =
        H k' (Nat.le_of_succ_le hk) (f.face i) (r, u))
    (f : KFace K (k + 1)) : FaceCompatible (fun i => H k le_rfl (f.face i)) := by
  cases k with
  | zero => exact faceCompatible_zero _
  | succ k =>
    exact coh_of_face (H (k + 1) le_rfl) (H k (Nat.le_succ k))
      (fun f i r u => hface k le_rfl f i r u) f

theorem exists_σ_eq (x : K.space) : ∃ (k : ℕ) (f : KFace K k) (a : FirstHurewicz.Simplex k),
    f.σ a = x := by
  obtain ⟨⟨⟨k, f⟩, z, a⟩, h⟩ := coverMap_surjective (K := K) Unit ((), x)
  exact ⟨k, f, a, congrArg Prod.snd h⟩

/-- Homotopy extension over a finite complex from its faces of dimension at most `m`. -/
theorem hep (hK : K.faces.Finite) (g : C(K.space, Y)) (m : ℕ)
    (H : ∀ k, k ≤ m → KFace K k → C(I × FirstHurewicz.Simplex k, Y))
    (hzero : ∀ k (hk : k ≤ m) (f : KFace K k) x, H k hk f (0, x) = g (f.σ x))
    (hface : ∀ k (hk : k + 1 ≤ m) (f : KFace K (k + 1)) (i : Fin (k + 2)) (r : I)
      (u : FirstHurewicz.Simplex k),
      H (k + 1) hk f (r, FirstHurewicz.simplexFace k i u) =
        H k (Nat.le_of_succ_le hk) (f.face i) (r, u)) :
    ∃ G : C(I × K.space, Y), (∀ x, G (0, x) = g x) ∧
      ∀ k (hk : k ≤ m) (f : KFace K k) (r : I) (x : FirstHurewicz.Simplex k),
        G (r, f.σ x) = H k hk f (r, x) := by
  -- the levels up to `m`
  let low : ∀ k, k ≤ m → HLevel g k := fun k hk =>
    { H := H k hk
      zero := hzero k hk
      coh := fun f => coh_low (k := k) (fun k' hk' => H k' (hk'.trans hk))
        (fun k' hk' f i r u => hface k' (hk'.trans hk) f i r u) f }
  let F : ∀ k, KFace K k → C(I × FirstHurewicz.Simplex k, Y) := fun k => (tower m low k).H
  have hF : FaceCompat F := fun k f i r u =>
    tower_face m low (fun k hk f i r u => hface k hk f i r u) k f i r u
  refine ⟨glue hK F hF, fun x => ?_, fun k hk f r x => ?_⟩
  · obtain ⟨k, f, a, rfl⟩ := exists_σ_eq x
    rw [glue_σ]
    exact (tower m low k).zero f a
  · rw [glue_σ]
    change (tower m low k).H f (r, x) = _
    rw [tower_of_le m low k hk]

/-- The homotopy of `hep`, as a homotopy from `g` to its end. -/
def hepHomotopy (g : C(K.space, Y)) (G : C(I × K.space, Y)) (hG : ∀ x, G (0, x) = g x) :
    ContinuousMap.Homotopy g (timeSlice G 1) where
  toContinuousMap := G
  map_zero_left := hG
  map_one_left _ := rfl

/-- `g` is constant `y` on the faces of dimension at most `j`. -/
def ConstOn (g : C(K.space, Y)) (y : Y) (j : ℕ) : Prop :=
  ∀ k, k ≤ j → ∀ (f : KFace K k) (x : FirstHurewicz.Simplex k), g (f.σ x) = y

open HigherHurewicz in
/-- One stage of the skeletal deformation: if `g` is constant `y` on the faces of dimension
`< j` and `π_j(Y, y)` vanishes, `g` deforms to a map constant on the faces of dimension `≤ j`. -/
theorem stage (hK : K.faces.Finite) (g : C(K.space, Y)) (y : Y) (j : ℕ)
    [hπ : Subsingleton (HomotopyGroup.Pi j Y y)]
    (hg : ∀ k, k < j → ∀ (f : KFace K k) (x : FirstHurewicz.Simplex k), g (f.σ x) = y) :
    ∃ g' : C(K.space, Y), g.Homotopic g' ∧ ConstOn g' y j := by
  classical
  have hbased : ∀ k, k = j → ∀ (f : KFace K k) (s : FirstHurewicz.Simplex k),
      s ∈ simplexBoundary k → (g.comp f.σ) s = y := by
    intro k hk f s hs
    cases k with
    | zero =>
      exfalso
      obtain ⟨i, hi⟩ := hs
      have hsum := SimplexSet.sum_eq_one s
      rw [Fin.sum_univ_one] at hsum
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      rw [hi] at hsum
      exact zero_ne_one hsum
    | succ k =>
      obtain ⟨i, t, ht⟩ := simplexBoundary_exists_face k ⟨s, hs⟩
      have hts : FirstHurewicz.simplexFace k i t = s := congrArg Subtype.val ht
      subst hts
      change g (f.σ (FirstHurewicz.simplexFace k i t)) = y
      rw [KFace.σ_face]
      exact hg k (by omega) _ t
  let H : ∀ k, k ≤ j → KFace K k → C(I × FirstHurewicz.Simplex k, Y) := fun k hk f =>
    if hkj : k < j then ContinuousMap.const _ y else
      haveI : Subsingleton (HomotopyGroup.Pi k Y y) :=
        (le_antisymm hk (not_lt.mp hkj)) ▸ hπ
      (simplexNullHomotopy (⟨g.comp f.σ, hbased k (le_antisymm hk (not_lt.mp hkj)) f⟩ :
        BasedSimplex k y)).toContinuousMap
  have hH_lt : ∀ k (hk : k ≤ j) (hkj : k < j) (f : KFace K k), H k hk f =
      ContinuousMap.const _ y := fun k hk hkj f => by
    simp only [H, dite_eq_left hkj]
  have hH_eq : ∀ k (hk : k ≤ j) (hkj : ¬ k < j) (f : KFace K k) r x, ∃ hπk :
      Subsingleton (HomotopyGroup.Pi k Y y), H k hk f (r, x) =
      (simplexNullHomotopy (⟨g.comp f.σ, hbased k (le_antisymm hk (not_lt.mp hkj)) f⟩ :
        BasedSimplex k y)) (r, x) := fun k hk hkj f r x => by
    refine ⟨(le_antisymm hk (not_lt.mp hkj)) ▸ hπ, ?_⟩
    simp only [H, dite_eq_right hkj]
    rfl
  obtain ⟨G, hG0, hGH⟩ := hep hK g j H
    (fun k hk f x => by
      by_cases hkj : k < j
      · rw [hH_lt k hk hkj f]
        exact (hg k hkj f x).symm
      · obtain ⟨_, he⟩ := hH_eq k hk hkj f 0 x
        rw [he]
        exact ContinuousMap.HomotopyWith.apply_zero _ x)
    (fun k hk f i r u => by
      rw [hH_lt k (Nat.le_of_succ_le hk) (by omega) (f.face i)]
      by_cases hkj : k + 1 < j
      · rw [hH_lt (k + 1) hk hkj f]
        rfl
      · obtain ⟨_, he⟩ := hH_eq (k + 1) hk hkj f r (FirstHurewicz.simplexFace k i u)
        rw [he, ContinuousMap.HomotopyRel.eq_fst _ r (simplexFace_mem_boundary k i u)]
        change g (f.σ (FirstHurewicz.simplexFace k i u)) = y
        rw [KFace.σ_face]
        exact hg k (by omega) _ u)
  refine ⟨timeSlice G 1, ⟨hepHomotopy g G hG0⟩, fun k hk f x => ?_⟩
  change G (1, f.σ x) = y
  rw [hGH k hk f 1 x]
  by_cases hkj : k < j
  · rw [hH_lt k hk hkj f]
    rfl
  · obtain ⟨_, he⟩ := hH_eq k hk hkj f 1 x
    rw [he]
    exact ContinuousMap.HomotopyWith.apply_one _ x

end Submission.Obl.hs304_polyhedral_higher_extension
