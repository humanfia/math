-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/SpectralWindows.lean.
import Submission.Lib.FramedMonopole

/-! # Spectral flow defined by ranks in local gap windows -/

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralWindows

open Set Filter
open scoped Topology Manifold ContDiff

/-- A finite subdivision equipped with a permitted spectral window on each interval. -/
structure Cover (a b : ℝ) (gap : ℝ → ℝ → Prop) where
  n : ℕ
  node : Fin (n+1) → ℝ
  width : Fin n → ℝ
  first : node 0 = a
  last : node (Fin.last n) = b
  mono : Monotone node
  gaps : ∀ j, ∀ t ∈ Icc (node j.castSucc) (node j.succ), gap t (width j)

/-- Integer-valued telescope including zero at both ends of every window. -/
def Cover.index {a b : ℝ} {gap : ℝ → ℝ → Prop} (P : Cover a b gap) (rank : ℝ → ℝ → ℤ) : ℤ :=
  ∑ j, (rank (P.node j.succ) (P.width j) - rank (P.node j.castSucc) (P.width j))

/-- The rank increment is independent of the positive cutoff whenever two cutoffs
both remain in the spectral gaps on an interval. -/
def Compatible (gap : ℝ → ℝ → Prop) (rank : ℝ → ℝ → ℤ) : Prop :=
  ∀ a b w v, a ≤ b → (∀ t ∈ Icc a b, gap t w ∧ gap t v) →
    rank b w - rank a w = rank b v - rank a v

theorem telescope {n : ℕ} (f : Fin (n+1) → ℤ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ f
  have h₂ := Fin.sum_univ_castSucc f
  omega

private def clamp (a b x : ℝ) : ℝ := max a (min b x)

private theorem clamp_left {a b x : ℝ} (hx : x ≤ a) : clamp a b x = a :=
  max_eq_left ((min_le_right b x).trans hx)

private theorem clamp_right {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) : clamp a b x = b := by
  simp [clamp,min_eq_left hx,max_eq_right hab]

private theorem intersect_steps {gap : ℝ → ℝ → Prop} {rank : ℝ → ℝ → ℤ}
    (h : Compatible gap rank) {a b c d w v : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hw : ∀ t ∈ Icc a b, gap t w) (hv : ∀ t ∈ Icc c d, gap t v) :
    rank (clamp a b d) w - rank (clamp a b c) w =
      rank (clamp c d b) v - rank (clamp c d a) v := by
  rcases le_or_gt b c with hbc | hcb
  · rw [clamp_right hab (hbc.trans hcd),clamp_right hab hbc,
      clamp_left hbc,clamp_left (hab.trans hbc), sub_self,sub_self]
  rcases le_or_gt d a with hda | had
  · rw [clamp_left hda,clamp_left (hcd.trans hda),clamp_right hcd (hda.trans hab),
      clamp_right hcd hda,sub_self,sub_self]
  have h₁ : a ≤ min b d := le_min hab had.le
  have h₂ : c ≤ min b d := le_min hcb.le hcd
  have he := h (max a c) (min b d) w v (max_le h₁ h₂) fun t ht =>
    ⟨hw t ⟨(le_max_left _ _).trans ht.1,ht.2.trans (min_le_left _ _)⟩,
      hv t ⟨(le_max_right _ _).trans ht.1,ht.2.trans (min_le_right _ _)⟩⟩
  simpa only [clamp,min_comm d b,max_eq_right h₁,max_eq_right h₂,min_eq_right hcb.le,
    min_eq_right had.le,max_comm c a] using he

private theorem index_subdivide {a b : ℝ} {gap : ℝ → ℝ → Prop} (P Q : Cover a b gap)
    (rank : ℝ → ℝ → ℤ) :
    P.index rank = ∑ j : Fin P.n, ∑ k : Fin Q.n,
      (rank (clamp (P.node j.castSucc) (P.node j.succ) (Q.node k.succ)) (P.width j) -
        rank (clamp (P.node j.castSucc) (P.node j.succ) (Q.node k.castSucc)) (P.width j)) := by
  apply Finset.sum_congr rfl
  intro j _
  have h₁ : a ≤ P.node j.castSucc := P.first.symm.le.trans (P.mono (Fin.zero_le _))
  have h₂ : P.node j.succ ≤ b := (P.mono (Fin.le_last _)).trans P.last.le
  have hj : P.node j.castSucc ≤ P.node j.succ := P.mono j.castSucc_le_succ
  have ht := telescope (fun i => rank (clamp (P.node j.castSucc) (P.node j.succ) (Q.node i)) (P.width j))
  simpa only [Q.first,Q.last,clamp_left h₁,clamp_right hj h₂] using ht.symm

/-- All finite gap covers compute the same index. Repeated nodes and different
numbers of intervals are allowed. -/
theorem index_unique {a b : ℝ} {gap : ℝ → ℝ → Prop} {rank : ℝ → ℝ → ℤ}
    (h : Compatible gap rank) (P Q : Cover a b gap) : P.index rank = Q.index rank := by
  rw [index_subdivide P Q rank, index_subdivide Q P rank, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  exact intersect_steps h (P.mono j.castSucc_le_succ) (Q.mono k.castSucc_le_succ) (P.gaps j) (Q.gaps k)

/-- Local spectral gaps on a compact parameter interval give a finite gap cover. -/
theorem exists_cover {a b : ℝ} (hab : a ≤ b) (gap : ℝ → ℝ → Prop)
    (hloc : ∀ t : Icc a b, ∃ w : ℝ, ∀ᶠ y : Icc a b in 𝓝 t, gap y w) : Nonempty (Cover a b gap) := by
  let U (w : ℝ) := interior {y : Icc a b | gap y w}
  have hcov : univ ⊆ ⋃ w, U w := by
    intro t _
    obtain ⟨w,hw⟩ := hloc t
    exact mem_iUnion.mpr ⟨w,mem_interior_iff_mem_nhds.mpr hw⟩
  obtain ⟨s,hs,hm,⟨N,hN⟩,hU⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab (c := U) (fun _ => isOpen_interior) hcov
  choose w hw using hU
  refine ⟨⟨N,fun i => s i.val,fun i => w i.val,hs,hN N le_rfl,
    fun i j hij => hm hij,?_⟩⟩
  intro j t ht
  let y : Icc a b := ⟨t,(s j.val).property.1.trans ht.1,ht.2.trans (s (j.val+1)).property.2⟩
  exact interior_subset (hw j.val (show y ∈ _ from ht))

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) (r : ℝ) (u : Configuration I M)

/-- Both endpoints of the symmetric window stay out of the smooth Hessian spectrum. -/
def hessianGap (t w : ℝ) : Prop := 0 < w ∧ inGap g r u t w ∧ inGap g r u t (-w)

theorem grading_iff_index (d : ℤ) : HasGrading g r u d ↔
    ∃ P : Cover 0 1 (hessianGap g r u), d = P.index (fun t w => windowRank g r u t w) := by
  constructor
  · rintro ⟨n,s,w,h₀,h₁,hm,hw,hd⟩
    exact ⟨⟨n,s,w,h₀,h₁,hm,fun j t ht => ⟨(hw j).1,(hw j).2 t ht⟩⟩,hd⟩
  · rintro ⟨P,hp⟩
    refine ⟨P.n,P.node,P.width,P.first,P.last,P.mono,?_,hp⟩
    intro j
    exact ⟨(P.gaps j _ (left_mem_Icc.mpr (P.mono j.castSucc_le_succ))).1,fun t ht => (P.gaps j t ht).2⟩

theorem grading_unique (h : Compatible (hessianGap g r u) (fun t w => windowRank g r u t w))
    {d d' : ℤ} (hd : HasGrading g r u d) (hd' : HasGrading g r u d') : d = d' := by
  obtain ⟨P,rfl⟩ := (grading_iff_index g r u d).1 hd
  obtain ⟨Q,rfl⟩ := (grading_iff_index g r u d').1 hd'
  exact index_unique h P Q

theorem grading_exists (hloc : ∀ t : Icc (0:ℝ) 1,
    ∃ w : ℝ, ∀ᶠ y : Icc (0:ℝ) 1 in 𝓝 t, hessianGap g r u y w) :
    ∃ d : ℤ, HasGrading g r u d := by
  obtain ⟨P⟩ := exists_cover zero_le_one _ hloc
  exact ⟨_,(grading_iff_index g r u _).2 ⟨P,rfl⟩⟩

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralWindows
