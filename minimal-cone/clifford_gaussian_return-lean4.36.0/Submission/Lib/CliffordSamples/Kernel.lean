import Submission.Lib.CliffordSamples.Values

/-! # Finite exclusion tests for the signed kernel

A possible nonzero variation is specified only by an array budget, a point
of the required zero set and a lower bound on the displacement there.
Each such challenge can be ruled out by finitely many scalar inequalities.
This is equivalent to qualitative nondegeneracy. -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSamples

theorem compact_constraints {T I : Type} [TopologicalSpace T] {C : Set T}
    (hc : IsCompact C) (P : I → ℝ → T → Prop)
    (hclosed : ∀ i r, 0 < r → IsClosed {x | P i r x})
    (hmono : ∀ i r s x, r ≤ s → P i r x → P i s x)
    (h : ∀ S : Finset I, ∀ r : ℝ, 0 < r → ∃ x ∈ C, ∀ i ∈ S, P i r x) :
    ∃ x ∈ C, ∀ i r, 0 < r → P i r x := by
  classical
  let U := I × {r : ℝ // 0 < r}
  let F (t : U) := {x | P t.1 t.2.1 x}
  have hf (t : U) : IsClosed (F t) := hclosed _ _ t.2.2
  have hm (S : Finset U) : ∃ r : ℝ, 0 < r ∧ ∀ t ∈ S, r ≤ t.2.1 := by
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨1,zero_lt_one,by simp⟩
    obtain ⟨t,_,ht⟩ := S.exists_min_image (fun t => t.2.1) hs
    exact ⟨_,t.2.2,ht⟩
  have hfin (S : Finset U) : (C ∩ ⋂ t ∈ S, F t).Nonempty := by
    obtain ⟨r,hr,hle⟩ := hm S
    obtain ⟨x,hx,he⟩ := h (S.image Prod.fst) r hr
    refine ⟨x,hx,mem_iInter₂.mpr fun t ht => ?_⟩
    exact hmono _ _ _ _ (hle t ht) (he t.1 (Finset.mem_image_of_mem _ ht))
  obtain ⟨x,hx,he⟩ := hc.inter_iInter_nonempty F hf hfin
  exact ⟨x,hx,fun i r hr => mem_iInter.mp he (i,⟨r,hr⟩)⟩

theorem finite_gap {T I : Type} [TopologicalSpace T] {C : Set T}
    (hc : IsCompact C) (f : I → T → ℝ) (hf : ∀ i, Continuous (f i))
    (h : ∀ x ∈ C, ∃ i, 0 < f i x) :
    ∃ S : Finset I, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ C, ∃ i ∈ S, r ≤ f i x := by
  by_contra! hn
  obtain ⟨x,hx,hl⟩ := compact_constraints hc (fun i r x => f i x ≤ r)
    (fun i _ _ => isClosed_le (hf i) continuous_const)
    (fun _ _ _ _ he hl => hl.trans he) (fun S r hr => by
      obtain ⟨x,hx,hg⟩ := hn S r hr
      exact ⟨x,hx,fun i hi => (hg i hi).le⟩)
  obtain ⟨i,hi⟩ := h x hx
  exact (half_lt_self hi).not_ge (hl i (f i x / 2) (half_pos hi))

structure Challenge where
  bounds : Budget
  point : Region
  size : ℝ
  pos : 0 < size

def candidates (d : Challenge) : Set Data :=
  box d.bounds ∩ {Y | d.size ≤ |Y d.point.1 []|}

theorem compact_candidates (d : Challenge) : IsCompact (candidates d) :=
  (compact_box _).inter_right (isClosed_le continuous_const (entry _ _).abs)

/-- Either the variation fails a signed Taylor test, or its predicted
displacement violates the moving zero equation. -/
def discrepancy (B : Budget) (A Y : Data) : Test → ℝ
  | .inl i => error B Y i
  | .inr q => |jacobi (A q.1) (Y q.1)| - (B q.1 [] : ℝ) * |A q.1 []|

def score (d : Challenge) (A Y : Data) (i : Test) :=
  max |A d.point.1 []| (discrepancy d.bounds A Y i)

theorem score_cont_left (d : Challenge) (Y : Data) (i : Test) :
    Continuous (fun A => score d A Y i) := by
  apply (entry _ _).abs.max
  cases i with
  | inl i => exact continuous_const
  | inr q =>
    exact (continuous_jacobi (a := fun A : Data => A q.1) (b := fun _ => Y q.1)
      (continuous_apply q.1) continuous_const).abs.sub
      (continuous_const.mul (entry _ _).abs)

theorem score_cont_right (d : Challenge) (A : Data) (i : Test) :
    Continuous (fun Y => score d A Y i) := by
  apply continuous_const.max
  cases i with
  | inl i => exact error_cont _ i
  | inr q =>
    exact (continuous_jacobi (a := fun _ : Data => A q.1) (b := fun Y => Y q.1)
      continuous_const (continuous_apply q.1)).abs.sub
      continuous_const

structure Window where
  tests : Finset Test
  gap : ℝ
  pos : 0 < gap

def excludes (d : Challenge) (W : Window) (A : Data) : Prop :=
  ∀ Y ∈ candidates d, ∃ i ∈ W.tests, W.gap ≤ score d A Y i

theorem closed_excludes (d : Challenge) (W : Window) : IsClosed {A | excludes d W A} := by
  have he : {A | excludes d W A} =
      ⋂ Y ∈ candidates d, ⋃ i ∈ W.tests, {A | W.gap ≤ score d A Y i} := by
    ext
    simp only [mem_iInter₂, mem_iUnion₂, mem_ofPred_eq, excludes, exists_prop]
  rw [he]
  exact isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_biUnion_finset
    fun i _ => isClosed_le continuous_const (score_cont_left d Y i)

variable {H : Profile} {A : Data} {B : Budget}

theorem window_exists (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (hn : Nondegenerate H)
    (d : Challenge) : ∃ W, excludes d W (record H) := by
  have hpos (Y : Data) (hy : Y ∈ candidates d) : ∃ i, 0 < score d (record H) Y i := by
    by_contra! h
    have ht (i : Sample) : error d.bounds Y i ≤ 0 := (max_le_iff.mp (h (.inl i))).2
    have hv := signed_of_tests ht
    have hz : H d.point.1 = 0 :=
      abs_nonpos_iff.mp (max_le_iff.mp (h (.inr d.point))).1
    have hj (q : Point) (hs : 0 ≤ q.2) (hq : q ≠ 0) (hzq : H q = 0) :
        jacobi (record H q) (record (read Y []) q) = 0 := by
      have hd := (max_le_iff.mp (h (.inr ⟨q,hs,hq⟩))).2
      change |jacobi (record H q) (Y q)| - (d.bounds q [] : ℝ) * |H q| ≤ 0 at hd
      rw [hzq, abs_zero, mul_zero, sub_zero] at hd
      rw [record_of_tests ht hq]
      exact abs_nonpos_iff.mp hd
    have he : Y d.point.1 [] = 0 := hn _ hv
      (fun q hs hq hzq => (record_jacobi hh hv hq).mp (hj q hs hq hzq))
      _ d.point.2.1 d.point.2.2 hz
    have hh' := hy.2
    change d.size ≤ |Y d.point.1 []| at hh'
    rw [he,abs_zero] at hh'
    exact d.pos.not_ge hh'
  obtain ⟨S,r,hr,he⟩ := finite_gap (compact_candidates d)
    (fun i Y => score d (record H) Y i) (score_cont_right d _) hpos
  exact ⟨⟨S,r,hr⟩,he⟩

/-- All exact signed kernel fields are detected by the finite tests.
The budget of a field may majorize the ratio of its Jacobi expression
to the value of the defining function away from the zero set. -/
theorem kernel_of_windows (h : ∀ i, error B A i ≤ 0)
    (hw : ∀ d, ∃ W, excludes d W A) : Nondegenerate (read A []) := by
  intro V hv hj p hs hp hz
  by_contra hne
  let L (q : Point) := |jacobi (A q) (record V q)| / |A q []|
  obtain ⟨K,hb,ht,hL⟩ := budget_exists hv L
  let d : Challenge := ⟨K,⟨p,hs,hp⟩,|V p|,abs_pos.mpr hne⟩
  obtain ⟨W,hw'⟩ := hw d
  have hc : record V ∈ candidates d := ⟨hb,show |V p| ≤ |V p| from le_rfl⟩
  obtain ⟨i,_,hg⟩ := hw' _ hc
  have hpos := W.pos.trans_le hg
  have hz' : A d.point.1 [] = 0 := hz
  rw [score,hz',abs_zero,lt_max_iff,or_iff_right (lt_irrefl _)] at hpos
  cases i with
  | inl i => exact (ht i).not_gt hpos
  | inr q =>
    apply not_le_of_gt hpos
    rw [discrepancy,sub_nonpos]
    by_cases hqz : A q.1 [] = 0
    · have hh := (signed_of_tests h).1
      have he := (record_jacobi hh hv q.2.2).mpr (hj _ q.2.1 q.2.2 hqz)
      rw [record_of_tests h q.2.2] at he
      rw [he,hqz,abs_zero,mul_zero]
    · exact (div_le_iff₀ (abs_pos.mpr hqz)).mp (hL q.1)

/-- An exact finite-test characterization of smooth signed nondegeneracy. -/
theorem nondegenerate_iff (hh : Variation H) :
    Nondegenerate H ↔ ∀ d, ∃ W, excludes d W (record H) := by
  refine ⟨window_exists hh.1, fun hw => ?_⟩
  obtain ⟨_,_,htests,_⟩ := budget_exists hh (fun _ => 0)
  exact kernel_of_windows htests hw

end Submission.Lib.CliffordSamples
