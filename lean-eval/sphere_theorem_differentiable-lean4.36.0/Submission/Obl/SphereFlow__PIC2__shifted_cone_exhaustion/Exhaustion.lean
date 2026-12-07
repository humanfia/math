import Mathlib

namespace Submission.Obl.SphereFlow__PIC2__shifted_cone_exhaustion

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Minimal invariant hulls exhaust any family admitting uniform shifted steps. -/
theorem exhaustion
    {G : Type*} (action : G → E → E) (orthogonal : G → Prop)
    (round : E) (scal : E → ℝ) (inv : Set E → Prop)
    (hinv : ∀ S : Set (Set E), (∀ F ∈ S, inv F) → inv (⋂₀ S))
    (hact : ∀ A, orthogonal A → ∀ (R : E) (h : ℝ),
      action A (R + h • round) = action A R + h • round)
    (C : ℝ → Set E)
    (hgeom : ∀ s, 0 < s → IsClosed (C s) ∧ Convex ℝ (C s) ∧
      (∀ A, orthogonal A → ∀ R ∈ C s, action A R ∈ C s) ∧
      (∀ h : ℝ, 0 ≤ h → ∀ R ∈ C s, R + h • round ∈ C s))
    (hbase : ∀ s, 0 < s → inv (C s))
    (hstep : ∀ α β : ℝ, 0 < α → α ≤ β → ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ s ∈ Icc α β, ∀ h : ℝ, 0 < h → ∀ F0 : Set E,
        IsClosed F0 → inv F0 → (∀ R ∈ F0, R + h • round ∈ C s) →
        inv (F0 ∩ {R | R + (2 * h) • round ∈ C (s + η)}) ∧
        (∀ R ∈ F0, scal R ≤ h → R + (2 * h) • round ∈ C (s + η)))
    (K : Set E) (b : ℝ) (hb : ∀ R ∈ K, scal R ≤ b)
    (s0 : ℝ) (hs0 : 0 < s0) (hK : K ⊆ C s0) :
    ∃ F : Set E, K ⊆ F ∧ IsClosed F ∧ Convex ℝ F ∧
      (∀ A, orthogonal A → ∀ R ∈ F, action A R ∈ F) ∧ inv F ∧ F ⊆ C s0 ∧
      (∀ B : ℝ, ∃ s h : ℝ, B ≤ s ∧ 0 < s ∧ 0 < h ∧
        ∀ R ∈ F, R + h • round ∈ C s) := by
  classical
  let good : Set E → Prop := fun F => K ⊆ F ∧ IsClosed F ∧ Convex ℝ F ∧
    (∀ A, orthogonal A → ∀ R ∈ F, action A R ∈ F) ∧ inv F
  let F : Set E := ⋂₀ {F | good F}
  have hminimal : ∀ F' : Set E, good F' → F ⊆ F' := by
    intro F' hF' R hR
    exact mem_sInter.mp hR F' hF'
  have hKF : K ⊆ F := by
    intro R hR
    exact mem_sInter.mpr fun F' hF' => hF'.1 hR
  have hclosed : IsClosed F := isClosed_sInter fun F' hF' => hF'.2.1
  have hconvex : Convex ℝ F := convex_sInter fun F' hF' => hF'.2.2.1
  have horth : ∀ A, orthogonal A → ∀ R ∈ F, action A R ∈ F := by
    intro A hA R hR
    exact mem_sInter.mpr fun F' hF' => hF'.2.2.2.1 A hA R (hminimal F' hF' hR)
  have hFInv : inv F := hinv _ fun F' hF' => hF'.2.2.2.2
  have hFC : F ⊆ C s0 := hminimal _
    ⟨hK, (hgeom s0 hs0).1, (hgeom s0 hs0).2.1, (hgeom s0 hs0).2.2.1, hbase s0 hs0⟩
  refine ⟨F, hKF, hclosed, hconvex, horth, hFInv, hFC, ?_⟩
  let reachable : Set ℝ := {s | s0 ≤ s ∧ ∃ h : ℝ, 0 < h ∧
    ∀ R ∈ F, R + h • round ∈ C s}
  have hstart : s0 ∈ reachable := by
    refine ⟨le_rfl, 1, zero_lt_one, ?_⟩
    exact fun R hR => (hgeom s0 hs0).2.2.2 1 zero_le_one R (hFC hR)
  have hne : reachable.Nonempty := ⟨s0, hstart⟩
  have hunbounded : ¬ BddAbove reachable := by
    intro hbounded
    have hsup : s0 ≤ sSup reachable := le_csSup hbounded hstart
    obtain ⟨η, hη, hη1, hηstep⟩ := hstep s0 (sSup reachable) hs0 hsup
    obtain ⟨s, hs, hnear⟩ := exists_lt_of_lt_csSup hne
      (show sSup reachable - η < sSup reachable by linarith)
    have hssup := le_csSup hbounded hs
    obtain ⟨h, hh, hshift⟩ := hs.2
    let h' : ℝ := max h b
    have hh' : 0 < h' := lt_of_lt_of_le hh (le_max_left _ _)
    have hshift' : ∀ R ∈ F, R + h' • round ∈ C s := by
      intro R hR
      have h := (hgeom s (lt_of_lt_of_le hs0 hs.1)).2.2.2 (h' - h)
        (sub_nonneg.mpr (le_max_left _ _)) _ (hshift R hR)
      simpa only [add_assoc, ← add_smul, ← add_sub_assoc, add_sub_cancel_left] using h
    obtain ⟨hnextInv, hkeep⟩ := hηstep s ⟨hs.1, hssup⟩ h' hh' F hclosed hFInv hshift'
    have hnextpos : 0 < s + η := by linarith [hs.1]
    have hnextgeom := hgeom (s + η) hnextpos
    have hnextgood : good (F ∩ {R | R + (2 * h') • round ∈ C (s + η)}) := by
      refine ⟨?_, ?_, ?_, ?_, hnextInv⟩
      · intro R hRK
        exact ⟨hKF hRK, hkeep R (hKF hRK) ((hb R hRK).trans (le_max_right _ _))⟩
      · exact hclosed.inter (hnextgeom.1.preimage (continuous_id.add continuous_const))
      · exact hconvex.inter (hnextgeom.2.1.translate_preimage_left _)
      · intro A hA R hR
        refine ⟨horth A hA R hR.1, ?_⟩
        have hc := hnextgeom.2.2.1 A hA _ hR.2
        simpa only [hact A hA, mem_ofPred_eq] using hc
    have hnew : s + η ∈ reachable := by
      refine ⟨by linarith [hs.1], 2 * h', by positivity, ?_⟩
      exact fun R hR => (hminimal _ hnextgood hR).2
    have := le_csSup hbounded hnew
    linarith
  intro B
  have hex : ∃ s ∈ reachable, B < s := by
    by_contra h
    apply hunbounded
    refine ⟨B, ?_⟩
    intro s hs
    exact le_of_not_gt fun hBs => h ⟨s, hs, hBs⟩
  obtain ⟨s, hs, hBs⟩ := hex
  obtain ⟨h, hh, hshift⟩ := hs.2
  exact ⟨s, h, hBs.le, lt_of_lt_of_le hs0 hs.1, hh, hshift⟩

end Submission.Obl.SphereFlow__PIC2__shifted_cone_exhaustion
