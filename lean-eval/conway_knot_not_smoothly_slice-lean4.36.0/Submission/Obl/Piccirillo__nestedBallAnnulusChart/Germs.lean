import Mathlib

open Set Filter Topology Function

namespace Submission.Obl.Piccirillo__nestedBallAnnulusChart

abbrev E := Fin 3 → ℝ
abbrev Q := ℝ × E

/-- A pair of total maps with designated mutually inverse germs along time zero.
Away from a neighborhood of that slice the representatives are unrestricted. -/
structure Family where
  f : Q → Q
  g : Q → Q
  time_f : ∀ p, (f p).1 = p.1
  time_g : ∀ p, (g p).1 = p.1
  chart : ∀ x : E, ∃ e : Q ≃ₜ Q, f =ᶠ[𝓝 (0, x)] ⇑e ∧ g =ᶠ[𝓝 (f (0, x))] ⇑e.symm
  invChart : ∀ x : E, ∃ e : Q ≃ₜ Q, g =ᶠ[𝓝 (0, x)] ⇑e ∧ f =ᶠ[𝓝 (g (0, x))] ⇑e.symm

namespace Family

def symm (a : Family) : Family where
  f := a.g
  g := a.f
  time_f := a.time_g
  time_g := a.time_f
  chart := a.invChart
  invChart := a.chart

def ofHomeo (e : Q ≃ₜ Q) (h : ∀ p, (e p).1 = p.1) : Family where
  f := e
  g := e.symm
  time_f := h
  time_g := fun p => by simpa using (h (e.symm p)).symm
  chart := fun _ => ⟨e, .rfl, .rfl⟩
  invChart := fun _ => ⟨e.symm, .rfl, .rfl⟩

theorem chartAt (a : Family) {p : Q} (hp : p.1 = 0) :
    ∃ e : Q ≃ₜ Q, a.f =ᶠ[𝓝 p] ⇑e ∧ a.g =ᶠ[𝓝 (a.f p)] ⇑e.symm := by
  simpa only [← hp] using a.chart p.2

theorem continuousAt_f (a : Family) {p : Q} (hp : p.1 = 0) : ContinuousAt a.f p := by
  obtain ⟨e,h,_⟩ := a.chartAt hp
  exact e.continuous.continuousAt.congr h.symm

theorem comp_chart (a b : Family) {p : Q} (hp : p.1 = 0) :
    ∃ e : Q ≃ₜ Q, b.f ∘ a.f =ᶠ[𝓝 p] ⇑e ∧ a.g ∘ b.g =ᶠ[𝓝 (b.f (a.f p))] ⇑e.symm := by
  obtain ⟨e, ef, eg⟩ := a.chartAt hp
  obtain ⟨d, df, dg⟩ := b.chartAt ((a.time_f _).trans hp)
  have hc := a.continuousAt_f hp
  have hd : Tendsto b.g (𝓝 (b.f (a.f p))) (𝓝 (a.f p)) := by
    have hn : d.symm (b.f (a.f p)) = a.f p := by rw [df.eq_of_nhds, d.symm_apply_apply]
    have ht := (d.symm.continuous.continuousAt (x := b.f (a.f p))).tendsto
    rw [hn] at ht
    exact ht.congr' dg.symm
  exact ⟨e.trans d, (df.comp_tendsto hc).trans (ef.fun_comp d),
    (eg.comp_tendsto hd).trans (dg.fun_comp e.symm)⟩

def trans (a b : Family) : Family where
  f := b.f ∘ a.f
  g := a.g ∘ b.g
  time_f := fun p => (b.time_f _).trans (a.time_f p)
  time_g := fun p => (a.time_g _).trans (b.time_g p)
  chart := fun _ => comp_chart a b rfl
  invChart := fun _ => comp_chart b.symm a.symm rfl

def Based (a : Family) : Prop := ∀ x : E, a.f (0,x) = (0,x)

theorem g_zero (a : Family) (ha : a.Based) (x : E) : a.g (0,x) = (0,x) := by
  obtain ⟨e,h,j⟩ := a.chart x
  have he : e (0,x) = (0,x) := h.eq_of_nhds.symm.trans (ha x)
  rw [ha x] at j
  exact j.eq_of_nhds.trans (e.symm_apply_eq.mpr he.symm)

theorem inv_eventually (a : Family) {p : Q} (hp : p.1 = 0) :
    ∀ᶠ q in 𝓝 p, a.g (a.f q) = q := by
  obtain ⟨e,h,j⟩ := a.chartAt hp
  filter_upwards [h, (a.continuousAt_f hp).tendsto j] with q hf hg
  rw [hg, hf, e.symm_apply_apply]

theorem inverse_germ_eq {a b : Family} {p : Q} (hp : p.1 = 0)
    (h : a.f =ᶠ[𝓝 p] b.f) : a.g =ᶠ[𝓝 (a.f p)] b.g := by
  obtain ⟨e,ef,eg⟩ := a.chartAt hp
  obtain ⟨d,df,dg⟩ := b.chartAt hp
  rw [← h.eq_of_nhds] at dg
  have he : Tendsto e.symm (𝓝 (a.f p)) (𝓝 p) := by
    rw [ef.eq_of_nhds]
    simpa using (e.symm.continuous.continuousAt (x := e p)).tendsto
  filter_upwards [eg, dg, he (ef.symm.trans (h.trans df))] with y hy hy' hy''
  dsimp at hy''
  rw [hy, hy', ← d.injective.eq_iff, ← hy'', e.apply_symm_apply, d.apply_symm_apply]

theorem eventually_continuousAt (a : Family) {p : Q} (hp : p.1 = 0) :
    ∀ᶠ q in 𝓝 p, ContinuousAt a.f q := by
  obtain ⟨e,h,_⟩ := a.chartAt hp
  filter_upwards [eventually_eventually_nhds.mpr h] with q hq
  change a.f =ᶠ[𝓝 q] ⇑e at hq
  exact e.continuous.continuousAt.congr hq.symm

end Family

end Submission.Obl.Piccirillo__nestedBallAnnulusChart
