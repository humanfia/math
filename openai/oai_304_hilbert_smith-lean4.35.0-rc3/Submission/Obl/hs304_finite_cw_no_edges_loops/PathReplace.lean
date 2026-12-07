import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path replacement: a two-open-set criterion for homotopy of paths

`path_replace`: let `γ` be a path whose endpoints lie in `W` and whose image lies in `U ∪ W`,
where `γ ⁻¹' U` and `γ ⁻¹' W` are open. Suppose any two points of `U ∩ W` are joined by a path
inside `U ∩ W`, and any two paths inside `U` with the same endpoints are homotopic. Then `γ` is
homotopic (rel endpoints) to a path inside `W`.

The proof subdivides `[0, 1]` (`exists_monotone_Icc_subset_open_cover_unitInterval`) and replaces
every run of subintervals mapped into `U` by a path inside `U ∩ W`.
-/

open Set unitInterval Topology

namespace Submission.Obl.hs304_finite_cw_no_edges_loops

section PathReplace

variable {X : Type*} [TopologicalSpace X]

/-- Any two paths in the unit interval with the same endpoints are homotopic. -/
theorem unitInterval_path_homotopic {r s : I} (p q : Path r s) : p.Homotopic q :=
  ⟨{ toFun := fun x => ⟨σ x.1 * p x.2 + x.1 * q x.2,
        show (σ x.1 : ℝ) • (p x.2 : ℝ) + (x.1 : ℝ) • (q x.2 : ℝ) ∈ I from
          convex_Icc _ _ (p x.2).2 (q x.2).2 (by unit_interval) (by unit_interval) (by simp)⟩
     map_zero_left := fun x => by ext; simp
     map_one_left := fun x => by ext; simp
     prop' := fun t x hx => by
       rcases hx with hx | hx
       · rw [hx]; ext; simp; ring
       · rw [Set.mem_singleton_iff] at hx; rw [hx]; ext; simp; ring
     continuous_toFun := by fun_prop }⟩

/-- The affine path from `r` to `s` in the unit interval. -/
def seg (r s : I) : Path r s where
  toFun t := ⟨σ t * r + t * s, show (σ t : ℝ) • (r : ℝ) + (t : ℝ) • (s : ℝ) ∈ I from
    convex_Icc _ _ r.2 s.2 (by unit_interval) (by unit_interval) (by simp)⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp
  target' := by ext; simp

theorem seg_mem {r s : I} (h : r ≤ s) (t : I) : seg r s t ∈ Icc r s := by
  have h' : (r : ℝ) ≤ s := h
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  constructor
  · show (r : ℝ) ≤ (σ t : ℝ) * r + t * s
    rw [coe_symm_eq]; nlinarith
  · show (σ t : ℝ) * r + t * s ≤ (s : ℝ)
    rw [coe_symm_eq]; nlinarith

/-- The restriction of `γ` to `[r, s]`, reparametrized affinely. -/
def sub {a b : X} (γ : Path a b) (r s : I) : Path (γ r) (γ s) :=
  (seg r s).map γ.continuous

theorem sub_apply {a b : X} (γ : Path a b) (r s t : I) : sub γ r s t = γ (seg r s t) := rfl

theorem range_sub {a b : X} (γ : Path a b) {r s : I} (h : r ≤ s) :
    range (sub γ r s) ⊆ γ '' Icc r s := by
  rintro _ ⟨t, rfl⟩
  exact ⟨seg r s t, seg_mem h t, rfl⟩

theorem sub_trans_homotopic {a b : X} (γ : Path a b) (r s u : I) :
    ((sub γ r s).trans (sub γ s u)).Homotopic (sub γ r u) := by
  have h := (unitInterval_path_homotopic ((seg r s).trans (seg s u)) (seg r u)).map
    ⟨γ, γ.continuous⟩
  rw [Path.map_trans] at h
  exact h

theorem sub_zero_one {a b : X} (γ : Path a b) :
    (sub γ 0 1).cast γ.source.symm γ.target.symm = γ := by
  ext t
  simp only [Path.cast_coe, sub_apply]
  congr 1
  ext
  simp [seg]

/-- `s` is reachable inside `W` along `γ`: some path inside `W` from `γ 0` to `γ s` is homotopic
to `γ` restricted to `[0, s]`. -/
def ReachIn (W : Set X) {a b : X} (γ : Path a b) (s : I) : Prop :=
  ∃ δ : Path (γ 0) (γ s), range δ ⊆ W ∧ δ.Homotopic (sub γ 0 s)

theorem reachIn_zero {W : Set X} {a b : X} (γ : Path a b) (ha : a ∈ W) : ReachIn W γ 0 := by
  refine ⟨sub γ 0 0, ?_, Path.Homotopic.refl _⟩
  refine (range_sub γ le_rfl).trans ?_
  rintro _ ⟨u, hu, rfl⟩
  have : u = 0 := le_antisymm hu.2 hu.1
  rw [this, γ.source]
  exact ha

theorem ReachIn.extend {W : Set X} {a b : X} {γ : Path a b} {r r' : I} (hr : ReachIn W γ r)
    (hrr' : r ≤ r') (hW : γ '' Icc r r' ⊆ W) : ReachIn W γ r' := by
  obtain ⟨δ, hδW, hδ⟩ := hr
  refine ⟨δ.trans (sub γ r r'), ?_, ?_⟩
  · rw [Path.trans_range]
    exact union_subset hδW ((range_sub γ hrr').trans hW)
  · exact (hδ.hcomp (Path.Homotopic.refl _)).trans (sub_trans_homotopic γ 0 r r')

theorem ReachIn.advance {U W : Set X} {a b : X} {γ : Path a b} {r r' : I} (hr : ReachIn W γ r)
    (hconn : ∀ y ∈ U ∩ W, ∀ z ∈ U ∩ W, ∃ p : Path y z, ∀ t, p t ∈ U ∩ W)
    (hsc : ∀ (y z : X) (p q : Path y z), (∀ t, p t ∈ U) → (∀ t, q t ∈ U) → p.Homotopic q)
    (hrr' : r ≤ r') (hU : γ '' Icc r r' ⊆ U) (hrW : γ r ∈ W) (hr'W : γ r' ∈ W) :
    ReachIn W γ r' := by
  obtain ⟨δ, hδW, hδ⟩ := hr
  obtain ⟨ε, hε⟩ := hconn (γ r) ⟨hU ⟨r, ⟨le_rfl, hrr'⟩, rfl⟩, hrW⟩
    (γ r') ⟨hU ⟨r', ⟨hrr', le_rfl⟩, rfl⟩, hr'W⟩
  have hεsub : ε.Homotopic (sub γ r r') :=
    hsc _ _ ε (sub γ r r') (fun t => (hε t).1)
      (fun t => hU ((range_sub γ hrr') ⟨t, rfl⟩))
  refine ⟨δ.trans ε, ?_, ?_⟩
  · rw [Path.trans_range]
    refine union_subset hδW ?_
    rintro _ ⟨t, rfl⟩
    exact (hε t).2
  · exact (hδ.hcomp hεsub).trans (sub_trans_homotopic γ 0 r r')

/-- **Path replacement.** A path with endpoints in `W` and image in `U ∪ W` is homotopic to a path
inside `W`, provided `U ∩ W` is path connected inside itself and paths inside `U` with the same
endpoints are homotopic. -/
theorem path_replace {U W : Set X} {a b : X} (γ : Path a b)
    (ha : a ∈ W) (hb : b ∈ W) (hUo : IsOpen (γ ⁻¹' U)) (hWo : IsOpen (γ ⁻¹' W))
    (hcov : ∀ t, γ t ∈ U ∪ W)
    (hconn : ∀ y ∈ U ∩ W, ∀ z ∈ U ∩ W, ∃ p : Path y z, ∀ t, p t ∈ U ∩ W)
    (hsc : ∀ (y z : X) (p q : Path y z), (∀ t, p t ∈ U) → (∀ t, q t ∈ U) → p.Homotopic q) :
    ∃ γ' : Path a b, (∀ t, γ' t ∈ W) ∧ γ'.Homotopic γ := by
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, htcov⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i : Bool => if i then γ ⁻¹' U else γ ⁻¹' W)
      (by intro i; cases i <;> simpa)
      (by
        intro x _
        rcases hcov x with h | h
        · exact mem_iUnion.2 ⟨true, by simpa using h⟩
        · exact mem_iUnion.2 ⟨false, by simpa using h⟩)
  have claim : ∀ k : ℕ, ∃ s : I, s ≤ t k ∧ γ s ∈ W ∧ ReachIn W γ s ∧
      (s = t k ∨ γ '' Icc s (t k) ⊆ U) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, by rw [ht0], by rw [γ.source]; exact ha, reachIn_zero γ ha, Or.inl ht0.symm⟩
    | succ k ih =>
      obtain ⟨s, hsk, hsW, hreach, hcase⟩ := ih
      have hkk : t k ≤ t (k + 1) := htmono (Nat.le_succ k)
      obtain ⟨i, hi⟩ := htcov k
      have hUext : Icc (t k) (t (k + 1)) ⊆ γ ⁻¹' U → γ '' Icc s (t (k + 1)) ⊆ U := by
        intro hJ
        rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
        by_cases huk : u ≤ t k
        · rcases hcase with h | h
          · have hu : u = t k := le_antisymm huk (h ▸ hu1)
            exact hJ ⟨hu ▸ le_rfl, hu ▸ hkk⟩
          · exact h ⟨u, ⟨hu1, huk⟩, rfl⟩
        · exact hJ ⟨le_of_lt (not_le.mp huk), hu2⟩
      by_cases hW1 : γ (t (k + 1)) ∈ W
      · cases i with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hi
          have hreach_k : ReachIn W γ (t k) := by
            rcases hcase with h | h
            · exact h ▸ hreach
            · exact hreach.advance hconn hsc hsk h hsW (hi ⟨le_rfl, hkk⟩)
          exact ⟨t (k + 1), le_rfl, hW1, hreach_k.extend hkk (image_subset_iff.mpr hi),
            Or.inl rfl⟩
        | true =>
          simp only [↓reduceIte] at hi
          exact ⟨t (k + 1), le_rfl, hW1,
            hreach.advance hconn hsc (hsk.trans hkk) (hUext hi) hsW hW1, Or.inl rfl⟩
      · have hJ : Icc (t k) (t (k + 1)) ⊆ γ ⁻¹' U := by
          cases i with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hi
            exact absurd (hi ⟨hkk, le_rfl⟩) hW1
          | true => simpa using hi
        exact ⟨s, hsk.trans hkk, hsW, hreach, Or.inr (hUext hJ)⟩
  obtain ⟨s, -, hsW, hreach, hcase⟩ := claim N
  have htN : t N = 1 := hN N le_rfl
  have hreach1 : ReachIn W γ 1 := by
    rcases hcase with h | h
    · rw [h, htN] at hreach
      exact hreach
    · rw [htN] at h
      exact hreach.advance hconn hsc le_one' h hsW (by rw [γ.target]; exact hb)
  obtain ⟨δ, hδW, hδ⟩ := hreach1
  refine ⟨δ.cast γ.source.symm γ.target.symm, fun u => hδW ⟨u, rfl⟩, ?_⟩
  have h := hδ.pathCast γ.source.symm γ.target.symm
  rwa [sub_zero_one] at h

end PathReplace

end Submission.Obl.hs304_finite_cw_no_edges_loops
