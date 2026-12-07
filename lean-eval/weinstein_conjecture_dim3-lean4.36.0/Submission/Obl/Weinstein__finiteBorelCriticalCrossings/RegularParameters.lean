import Mathlib

/-! Extend the selectors from the full-measure regular parameters, including
across singular fibers where the reference need not have Morse critical points. -/

noncomputable section

namespace Submission.Obl.Weinstein__finiteBorelCriticalCrossings.RegularParameters

open Set MeasureTheory

def times (G : Set unitInterval) : Set ℝ := Subtype.val '' G

theorem between {G : Set unitInterval}
    (hG : ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, (⟨t,ht⟩ : unitInterval) ∈ G)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ t ∈ times G, t ∈ Ioo a b := by
  obtain ⟨t,ht,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := volume) (s := Ioo a b) (isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr hab))
    (ae_mono Measure.restrict_le_self hG)
  have hi : t ∈ Icc (0:ℝ) 1 := ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
  exact ⟨t,⟨⟨t,hi⟩,h hi,rfl⟩,ht⟩

theorem times_subset (G : Set unitInterval) : times G ⊆ Icc (0:ℝ) 1 :=
  fun _ ⟨t,_,ht⟩ => ht ▸ t.property

/-- Compare any two good parameters by short, downward steps with good ends. -/
theorem monotone_of_local {G : Set ℝ} (hI : G ⊆ Icc (0:ℝ) 1)
    (dense : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b → ∃ t ∈ G, t ∈ Ioo a b)
    (f : G → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (local_le : ∀ a b : G, a ≤ b → (b:ℝ)-a < κ → f a ≤ f b) : Monotone f := by
  have chain (n : ℕ) : ∀ a b : G, a ≤ b → (b:ℝ)-a ≤ n*(κ/2) → f a ≤ f b := by
    induction n with
    | zero =>
      intro a b hab h
      exact local_le a b hab (by simpa using (h.trans_lt (by simpa using hκ)))
    | succ n ih =>
      intro a b hab h
      by_cases short : (b:ℝ)-a < κ
      · exact local_le a b hab short
      · have ha := (hI a.property).1
        have hb := (hI b.property).2
        obtain ⟨s,hs,hlo,hhi⟩ := dense (b-3*κ/4) (b-κ/2) (by linarith) (by linarith) (by linarith)
        let c : G := ⟨s,hs⟩
        have h₁ : a ≤ c := show (a:ℝ) ≤ s by linarith
        have h₂ : c ≤ b := show s ≤ (b:ℝ) by linarith
        have hsize : (c:ℝ)-a ≤ n*(κ/2) := by
          push_cast at h
          change s-(a:ℝ) ≤ _
          nlinarith
        exact (ih a c h₁ hsize).trans (local_le c b h₂ (show (b:ℝ)-s < κ by linarith))
  intro a b hab
  obtain ⟨n,hn⟩ := exists_nat_ge (((b:ℝ)-a)/(κ/2))
  exact chain n a b hab ((div_le_iff₀ (half_pos hκ)).mp hn)

variable {G : Set ℝ}

/-- The lower bound supplies a value even to the left of the first regular
parameter. All regular values are preserved by this extension. -/
def extend (lo : ℝ) (f : G → ℝ) (t : ℝ) :=
  sSup (insert lo (f '' {s | (s:ℝ) ≤ t}))

private theorem bounded {lo hi : ℝ} {f : G → ℝ} (hlh : lo ≤ hi) (hf : ∀ s, f s ≤ hi)
    (t : ℝ) : hi ∈ upperBounds (insert lo (f '' {s | (s:ℝ) ≤ t})) := by
  rintro _ (rfl | ⟨s,_,rfl⟩)
  · exact hlh
  · exact hf s

theorem extend_mono {lo hi : ℝ} {f : G → ℝ} (hlh : lo ≤ hi) (hf : ∀ s, f s ≤ hi) :
    Monotone (extend lo f) := by
  intro a b hab
  apply csSup_le_csSup ⟨hi,bounded hlh hf b⟩ (insert_nonempty ..)
  exact insert_subset_insert (image_mono fun _ (hs : _ ≤ a) => hs.trans hab)

theorem extend_bounds {lo hi : ℝ} {f : G → ℝ} (hlh : lo ≤ hi) (hf : ∀ s, f s ≤ hi) (t : ℝ) :
    lo ≤ extend lo f t ∧ extend lo f t ≤ hi :=
  ⟨le_csSup ⟨hi,bounded hlh hf t⟩ (mem_insert ..),
    csSup_le (insert_nonempty ..) (bounded hlh hf t)⟩

theorem extend_eq {lo hi : ℝ} {f : G → ℝ} (hl : ∀ s, lo ≤ f s) (hu : ∀ s, f s ≤ hi)
    (hm : Monotone f) (s : G) : extend lo f s = f s := by
  apply le_antisymm (csSup_le (insert_nonempty ..) ?_)
  · exact le_csSup ⟨hi,bounded ((hl s).trans (hu s)) hu _⟩
      (mem_insert_of_mem _ ⟨s,show (s:ℝ) ≤ (s:ℝ) from le_rfl,rfl⟩)
  · rintro _ (rfl | ⟨t,ht,rfl⟩)
    · exact hl s
    · exact hm ht

theorem extend_order {lo hi : ℝ} {f g : G → ℝ} (hlh : lo ≤ hi) (hg : ∀ s, g s ≤ hi)
    (h : ∀ s, f s ≤ g s) (t : ℝ) : extend lo f t ≤ extend lo g t := by
  apply csSup_le (insert_nonempty ..)
  rintro _ (rfl | ⟨s,hs,rfl⟩)
  · exact (extend_bounds hlh hg t).1
  · exact (h s).trans (le_csSup ⟨hi,bounded hlh hg t⟩ (mem_insert_of_mem _ ⟨s,hs,rfl⟩))

end Submission.Obl.Weinstein__finiteBorelCriticalCrossings.RegularParameters
