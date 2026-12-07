import Submission.Obl.Piccirillo__traceOfKirbyReductions.Clocks
import Submission.Obl.Piccirillo__traceOfKirbyReductions.CurveExtension

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Filter Function Metric LeanEval.KnotTheory
open Submission.Lib.ProjectedCurveSmoothing
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval ContDiff

noncomputable section

/-- An unoriented simultaneous identification of smooth component images. -/
def CarriesIn {ι : Type*} (O : Set R3) (S T : ι → Set R3) : Prop :=
  ∃ (e : R3 ≃ₜ R3) (K : Set R3), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
    IsCompact K ∧ K ⊆ O ∧ EqOn e id Kᶜ ∧ ∀ i, e '' S i = T i

theorem CarriesIn.of_compact_move {ι : Type*} {O : Set R3} {f g : ι → ℝ → R3}
    (h : CompactLinkMove O f g) : CarriesIn O (range ∘ f) (range ∘ g) := by
  obtain ⟨e,K,se,si,hK,KO,fix,action⟩ := h
  refine ⟨e,K,se,si,hK,KO,fix,?_⟩
  intro i
  change e '' range (f i) = range (g i)
  rw [← range_comp, show e ∘ f i = g i from funext (action i)]

private theorem rounds_inside {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {q : A → ℝ → R3} (hc : Continuous (uncurry q)) (hp : ∀ t, Periodic (q t) period)
    {O : Set R3} (ho : IsOpen O) (inside : ∀ t, range (q t) ⊆ O) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r → ∀ t, range (mollify φ (q t)) ⊆ O := by
  let K := uncurry q '' (univ ×ˢ periodInterval)
  have ck : IsCompact K := (isCompact_univ.prod isCompact_Icc).image hc
  obtain ⟨δ,hδ,sub⟩ := ck.exists_cthickening_subset_open ho (by
    rintro _ ⟨⟨t,s⟩,_,rfl⟩; exact inside t (mem_range_self s))
  obtain ⟨r,hr,bd⟩ := mollifier_closeness_radius hc hδ
  refine ⟨r,hr,?_⟩
  rintro φ hφ t _ ⟨s,rfl⟩
  obtain ⟨w,hw,eq⟩ := (mollify_periodic φ (hp t)).exists_mem_Ico₀ (mul_pos two_pos Real.pi_pos) s
  rw [eq]
  apply sub
  apply mem_cthickening_of_dist_le _ (q t w) _ _ _ (bd φ hφ t w (Ico_subset_Icc_self hw))
  exact mem_image_of_mem (uncurry q) (show (t,w) ∈ univ ×ˢ periodInterval from ⟨mem_univ _,Ico_subset_Icc_self hw⟩)

/-- Smoothing a compact projected link motion yields a smooth ambient endpoint
for every small common mollifier. Supports can avoid any fixed closed obstacle. -/
theorem move_mollified {A : Type*} [TopologicalSpace A] [CompactSpace A] [PreconnectedSpace A]
    {n : ℕ} (q : A → Fin n → ℝ → R3)
    (hc : ∀ i, Continuous (fun z : A × ℝ => q z.1 i z.2))
    (hp : ∀ t i, Periodic (q t i) period) (hi : ∀ t i, InjOn (q t i) (Ico 0 period))
    (hl : ∀ i, LocallyProjected (fun t => q t i))
    (hd : ∀ t, Pairwise fun i j => Disjoint (range (q t i)) (range (q t j)))
    {O : Set R3} (ho : IsOpen O) (inside : ∀ t i, range (q t i) ⊆ O) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r → ∀ t s,
      CompactLinkMove O (fun i => mollify φ (q t i)) (fun i => mollify φ (q s i)) := by
  obtain ⟨r,hr,knots⟩ := smooth_link_roundings_of_projected q hc hp hi hl
    (fun t _ _ e => hd t e)
  choose μ hμ room using fun i => rounds_inside (hc i) (fun t => hp t i) ho (fun t => inside t i)
  obtain ⟨b,hb,smaller⟩ := common_positive_radius μ hμ
  refine ⟨min r b,lt_min hr hb,?_⟩
  intro φ small t s
  obtain ⟨J,values,c,d,clear⟩ := knots φ (small.trans (min_le_left ..))
  have f := compact_link_move_of_family J ho (fun a i => by
    rw [values]; exact room i φ ((small.trans (min_le_right ..)).trans (smaller i)) a)
    (fun a _ _ e => clear a _ _ e) c d t s
  simpa only [values] using f

/-- Compare any two regular parametrizations of a labelled link by their small
roundings. Reversals and changes of speed are allowed independently on each component. -/
theorem retime_link {n : ℕ} (f g : Fin n → ℝ → R3)
    (hf : ∀ i, RegularParameter (f i)) (hg : ∀ i, RegularParameter (g i))
    (im : ∀ i, range (f i) = range (g i))
    (apart : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    {O : Set R3} (ho : IsOpen O) (inside : ∀ i, range (f i) ⊆ O) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r →
      CarriesIn O (fun i => range (mollify φ (f i))) (fun i => range (mollify φ (g i))) := by
  choose H hc hl first last sections using fun i => retime_regular (hf i) (hg i) (im i)
  obtain ⟨r,hr,act⟩ := move_mollified (fun t i => H i t) hc (fun t i => (sections i t).1)
    (fun t i => (sections i t).2.1) hl (fun t i j e => by
      simpa only [(sections _ _).2.2] using apart e)
    ho (fun t i => (sections i t).2.2 ▸ inside i)
  refine ⟨r,hr,?_⟩
  intro φ hφ
  have h := CarriesIn.of_compact_move (act φ hφ 0 1)
  have end_eq (i) : range (mollify φ (H i 1)) = range (mollify φ (g i)) := by
    rcases last i with eq | eq
    · rw [eq]
    rw [eq]
    simp_rw [funext (mollify_reverse φ (g i))]
    exact neg_surjective.range_comp _
  simpa only [comp_def,first,end_eq] using h

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
