import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Strips

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open Set

noncomputable section

/-- Oriented pieces of a single row. A backward row has a rectangular return
between the far page R and the near page L. -/
inductive Rail where
  | direct | leave | rise | across | fall | enter
  deriving DecidableEq

def railList : Bool → List Rail
  | false => [.direct]
  | true => [.leave, .rise, .across, .fall, .enter]

/-- Height and depth along a row, including its return when it crosses the cut. -/
def railSample (L R a b : ℝ) : Rail → ℝ → ℝ × ℝ
  | .direct, u => (0, blend a b u)
  | .leave, u => (0, blend a R u)
  | .rise, u => (blend 0 100 u, R)
  | .across, u => (100, blend R L u)
  | .fall, u => (blend 100 0 u, L)
  | .enter, u => (0, blend L b u)

private def whichRail (L R a : ℝ) (p : ℝ × ℝ) : Rail :=
  if p.1 = 100 ∧ L < p.2 then .across
  else if p.2 = R then .rise
  else if p.2 = L ∧ 0 < p.1 then .fall
  else if a ≤ p.2 then .leave else .enter

private theorem blend_down {a b u : ℝ} (h : b < a) (hu : u ∈ Ico (0:ℝ) 1) :
    blend a b u ∈ Ioc b a :=
  ⟨by simpa using blend_lt h (le_refl b) hu,
   by simpa using blend_mono (le_refl a) h.le ⟨hu.1,hu.2.le⟩⟩

private theorem whichRail_sample {L R a b u : ℝ}
    (hl : L < b) (hm : b < a) (hr : a < R) (hu : u ∈ Ico (0:ℝ) 1)
    {k : Rail} (hk : k ∈ railList true) :
    whichRail L R a (railSample L R a b k u) = k := by
  have hLR := hl.trans (hm.trans hr)
  have hleft := blend_mem hl hu
  have hright := blend_mem hr hu
  have htop := blend_down hLR hu
  have hfall := blend_down (by norm_num : (0:ℝ) < 100) hu
  have hrise := blend_mem (by norm_num : (0:ℝ) < 100) hu
  cases k <;> simp only [railList, List.mem_cons, reduceCtorEq,
    false_or] at hk <;> try contradiction
  · simp [whichRail, railSample, hright.2.ne, hright.1]
  · simp [whichRail, railSample, hrise.2.ne]
  · simp [whichRail, railSample, htop.1]
  · simp [whichRail, railSample, hLR.ne, hfall.1]
  · simp [whichRail, railSample, (hleft.2.trans (hm.trans hr)).ne, (hleft.2.trans hm).not_ge]

/-- Half-open parametrizations of the row pieces are mutually disjoint and injective. -/
theorem railSample_injective {L R a b u v : ℝ} (back : Bool)
    (hl : L < b) (hr : a < R) (hm : if back then b < a else a < b)
    {k l : Rail} (hk : k ∈ railList back) (hl' : l ∈ railList back)
    (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
    (he : railSample L R a b k u = railSample L R a b l v) : k = l ∧ u = v := by
  cases back with
  | false =>
    simp only [railList, List.mem_singleton] at hk hl'
    subst k; subst l
    exact ⟨rfl, blend_inj (show a < b from hm).ne (congrArg Prod.snd he)⟩
  | true =>
    change b < a at hm
    have h := congrArg (whichRail L R a) he
    rw [whichRail_sample hl hm hr hu hk, whichRail_sample hl hm hr hv hl'] at h
    subst l
    refine ⟨rfl, ?_⟩
    cases k
    · exact blend_inj hm.ne' (congrArg Prod.snd he)
    · exact blend_inj hr.ne (congrArg Prod.snd he)
    · exact blend_inj (by norm_num : (0:ℝ) ≠ 100) (congrArg Prod.fst he)
    · exact blend_inj (hl.trans (hm.trans hr)).ne' (congrArg Prod.snd he)
    · exact blend_inj (by norm_num : (100:ℝ) ≠ 0) (congrArg Prod.fst he)
    · exact blend_inj hl.ne (congrArg Prod.snd he)

theorem rail_height_nonneg (L R a b : ℝ) (k : Rail) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    0 ≤ (railSample L R a b k u).1 := by
  cases k <;> simp [railSample, blend] <;> linarith [hu.1, hu.2]

theorem rail_ne_terminal {L R a b u : ℝ} (back : Bool)
    (hl : L < b) (hr : a < R) (hm : if back then b < a else a < b)
    {k : Rail} (hk : k ∈ railList back) (hu : u ∈ Ico (0:ℝ) 1) :
    railSample L R a b k u ≠ (0,b) := by
  intro he
  have hd := congrArg Prod.snd he
  have hy := congrArg Prod.fst he
  cases back with
  | false =>
    simp only [railList, List.mem_singleton] at hk
    subst k
    exact (blend_mem (show a < b from hm) hu).2.ne hd
  | true =>
    change b < a at hm
    cases k
    · simp [railList] at hk
    · exact (hm.trans_le (blend_mem hr hu).1).ne' hd
    · exact (hm.trans hr).ne' hd
    · norm_num [railSample] at hy
    · exact hl.ne hd
    · exact (blend_mem hl hu).2.ne hd

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
