import Submission.Obl.Piccirillo__collarTriangulatedRegion.Patches

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set LeanEval.KnotTheory
noncomputable section

/-- Two affine slopes straighten a varying positive roof while fixing height zero. -/
private theorem level_roof {E : Set R3} {h : R3 → ℝ}
    (hc : Continuous h) (hf : Formulas h) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlo : ∀ x ∈ frontier E, m ≤ h x) (hhi : ∀ x ∈ frontier E, h x ≤ M) :
    ∃ e : R3 × ℝ ≃ₜ R3 × ℝ, AffineCharts e ∧ e '' raised E h = raised E (fun _ => 1) ∧
      ∀ x ∈ frontier E, e (x,h x) = (x,1) := by
  let b (x : R3) := max (h x) m
  let f (x : R3) (t : ℝ) := max (t/M) ((t-b x)/m + 1)
  let g (x : R3) (s : ℝ) := min (s*M) ((s-1)*m + b x)
  have adj (x t s) : f x t ≤ s ↔ t ≤ g x s := by
    simp only [f, g, max_le_iff, le_min_iff, div_le_iff₀ hM, ← le_sub_iff_add_le,
      div_le_iff₀ hm, sub_le_iff_le_add]
  have adj' (x t s) : f x t < s ↔ t < g x s := by
    simp only [f, g, max_lt_iff, lt_min_iff, div_lt_iff₀ hM, ← lt_sub_iff_add_lt,
      div_lt_iff₀ hm, sub_lt_iff_lt_add]
  have eqv (x t s) : f x t = s ↔ t = g x s := by
    constructor
    · intro he
      exact ((adj ..).mp he.le).antisymm (le_of_not_gt fun hlt => ((adj' ..).mpr hlt).ne he)
    · intro he
      exact ((adj ..).mpr he.le).antisymm (le_of_not_gt fun hlt => ((adj' ..).mp hlt).ne he)
  let e : R3 × ℝ ≃ₜ R3 × ℝ := {
    toFun := fun p => (p.1, f p.1 p.2)
    invFun := fun p => (p.1, g p.1 p.2)
    left_inv := fun p => Prod.ext rfl ((eqv ..).mp rfl).symm
    right_inv := fun p => Prod.ext rfl ((eqv ..).mpr rfl)
    continuous_toFun := by dsimp [f,b]; fun_prop
    continuous_invFun := by dsimp [g,b]; fun_prop }
  have hez (x) : f x 0 = 0 := by
    have hbm : m ≤ b x := le_max_right ..
    apply max_eq_left_iff.mpr ?_ |>.trans (zero_div _)
    rw [zero_div, ← le_sub_iff_add_le, div_le_iff₀ hm]
    linarith
  have heo (x) (hx : x ∈ frontier E) : f x (h x) = 1 := by
    have hbx : b x = h x := max_eq_left (hlo x hx)
    simp [f, hbx, max_eq_right ((div_le_one hM).mpr (hhi x hx))]
  have hs (x) : StrictMono (f x) := fun a c hac =>
    max_lt_max (div_lt_div_of_pos_right hac hM)
      (add_lt_add_left (div_lt_div_of_pos_right (sub_lt_sub_right hac _) hm) _)
  have v := @Formulas.id (R3 × ℝ) _ _
  have vb := (hf.comp v.fst).max (Formulas.const m)
  have hscale {a : R3 × ℝ → ℝ} (ha : Formulas a) (c : ℝ) :
      Formulas (fun p => a p * c) := by simpa only [smul_eq_mul, mul_comm c] using ha.smul c
  refine ⟨e, ⟨?_, ?_⟩, ?_, fun x hx => Prod.ext rfl (heo x hx)⟩
  · change Formulas (fun p : R3 × ℝ => (p.1, max (p.2 / M) ((p.2 - b p.1) / m + 1)))
    simp only [div_eq_mul_inv]
    exact v.fst.pair ((hscale v.snd _).max ((hscale (v.snd.sub vb) _).add (Formulas.const 1)))
  · exact v.fst.pair ((hscale v.snd M).min ((hscale (v.snd.sub (Formulas.const 1)) m).add vb))
  · ext p
    obtain ⟨⟨x,t⟩,rfl⟩ := e.surjective p
    rw [e.injective.mem_set_image]
    change (x ∈ E ∧ t = 0 ∨ x ∈ frontier E ∧ 0 ≤ t ∧ t ≤ h x) ↔
      (x ∈ E ∧ f x t = 0 ∨ x ∈ frontier E ∧ 0 ≤ f x t ∧ f x t ≤ 1)
    have hz : f x t = 0 ↔ t = 0 := by
      simpa only [hez x] using ((hs x).injective.eq_iff : f x t = f x 0 ↔ t = 0)
    have hge : 0 ≤ f x t ↔ 0 ≤ t := by
      simpa only [hez x] using ((hs x).le_iff_le : f x 0 ≤ f x t ↔ 0 ≤ t)
    rw [hz, hge]
    by_cases hx : x ∈ frontier E
    · rw [← heo x hx, (hs x).le_iff_le]
    · simp [hx]

theorem unfolding_of_patches {E : Set R3} (hc : IsCompact E)
    (hp : ∀ x ∈ frontier E, ∃ P : Patch E, 0 < P.height x) : Nonempty (Unfolding E) := by
  obtain ⟨h,hc',hf,hpos,⟨P⟩⟩ := positive_collar hc hp
  have hF := hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset
  rcases (frontier E).eq_empty_or_nonempty with he | hn
  · exact ⟨⟨P.chart, P.formulas, P.image_base.trans (by simp [raised, he]), by simp [he]⟩⟩
  obtain ⟨lo,hlo,hl⟩ := hF.exists_isMinOn hn hc'.continuousOn
  obtain ⟨hi,hhi,hu⟩ := hF.exists_isMaxOn hn hc'.continuousOn
  obtain ⟨e,ef,eimg,etop⟩ := level_roof hc' hf (hpos lo hlo) (hpos hi hhi)
    (fun x hx => hl hx) (fun x hx => hu hx)
  refine ⟨⟨P.chart.trans e, P.formulas.trans ef, ?_, fun x hx => ?_⟩⟩
  · change (e ∘ P.chart) '' _ = _
    rw [image_comp, P.image_base, eimg]
  · exact (congrArg e (P.top_edge x hx)).trans (etop x hx)

end
end Submission.Obl.Piccirillo__collarTriangulatedRegion
