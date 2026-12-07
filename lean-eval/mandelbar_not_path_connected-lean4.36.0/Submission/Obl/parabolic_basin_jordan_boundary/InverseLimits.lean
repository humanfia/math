import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.Unbranched

open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

/-- An orbit cannot return below an upper bound that exceeds the escape radius. -/
lemma norm_le_of_iterate_norm_le {c : ℂ} {B : ℝ} (hB : ‖c‖ + 2 ≤ B)
    (n : ℕ) (w : ℂ) (hw : ‖(Tantibar c)^[n] w‖ ≤ B) : ‖w‖ ≤ B := by
  induction n generalizing w with
  | zero => exact hw
  | succ n ih =>
      rw [Function.iterate_succ_apply] at hw
      have hnext := ih (Tantibar c w) hw
      by_contra hn
      have hlarge : ‖c‖ + 2 ≤ ‖w‖ := hB.trans (lt_of_not_ge hn).le
      have hg := parabolic_characteristic_component_properties.escape_step hlarge
      linarith

/-- A limit of inverse images at times tending to infinity has a bounded orbit. -/
lemma limit_inverse_iterates_mem_filledJulia {c w v : ℂ} {a : ℕ → ℂ} {ν : ℕ → ℕ} {l : Filter ℕ} [l.NeBot]
    (hν : Tendsto ν l atTop)
    (hinv : ∀ n : ℕ, (Tantibar c)^[2 * ν n] (a n) = w)
    (ha : Tendsto a l (𝓝 v)) : v ∈ filledJulia c := by
  refine ⟨max (‖c‖ + 2) ‖w‖, fun k => ?_⟩
  have ht := ((((continuous_tantibar c).iterate k).tendsto v).comp ha).norm
  apply le_of_tendsto ht
  filter_upwards [hν.eventually (eventually_ge_atTop k)] with n hn
  have hk : k ≤ 2 * ν n := by omega
  apply norm_le_of_iterate_norm_le (le_max_left _ _) (2 * ν n - k)
  rw [Function.comp_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hk, hinv n]
  exact le_max_right _ _

lemma limit_inverse_iterates_not_mem_interior {c w v : ℂ} {a : ℕ → ℂ} {ν : ℕ → ℕ} {l : Filter ℕ} [l.NeBot]
    (hw : w ∉ filledJulia c)
    (hinv : ∀ n : ℕ, (Tantibar c)^[2 * ν n] (a n) = w)
    (ha : Tendsto a l (𝓝 v)) : v ∉ interior (filledJulia c) := by
  have hclosed : IsClosed (interior (filledJulia c))ᶜ := isOpen_interior.isClosed_compl
  apply hclosed.mem_of_tendsto ha
  apply Eventually.of_forall
  intro n hn
  have hK := iterate_mem_filledJulia (interior_subset hn) (2 * ν n)
  rw [hinv n] at hK
  exact hw hK

/-- The limit of holomorphic inverse iterates on a connected domain meeting the
escaping set is constant. This is the analytic shrinking argument away from
postcritical obstructions to continuing inverse branches. -/
lemma inverse_iterates_limit_constant {c : ℂ} {D : Set ℂ} {g : ℕ → ℂ → ℂ}
    {G : ℂ → ℂ} {ν : ℕ → ℕ} {l : Filter ℕ} [l.NeBot] (hD : IsOpen D) (hDc : IsPreconnected D)
    (houtside : (D ∩ (filledJulia c)ᶜ).Nonempty)
    (hν : Tendsto ν l atTop)
    (hg : ∀ n : ℕ, DifferentiableOn ℂ (g n) D)
    (hinv : ∀ n : ℕ, ∀ w ∈ D, (Tantibar c)^[2 * ν n] (g n w) = w)
    (hlim : TendstoLocallyUniformlyOn g G l D) :
    ∃ b : ℂ, EqOn G (fun _ => b) D := by
  have hGA : AnalyticOnNhd ℂ G D :=
    (hlim.differentiableOn (Eventually.of_forall hg) hD).analyticOnNhd hD
  rcases hGA.is_constant_or_isOpen hDc with hconst | hopen
  · exact hconst
  · exfalso
    let E := D ∩ (filledJulia c)ᶜ
    have hEo : IsOpen E := hD.inter (isClosed_filledJulia c).isOpen_compl
    have hGE : IsOpen (G '' E) := hopen E inter_subset_left hEo
    have hGK : G '' E ⊆ filledJulia c := by
      rintro _ ⟨w, hw, rfl⟩
      exact limit_inverse_iterates_mem_filledJulia hν (fun n => hinv n w hw.1)
        (hlim.tendsto_at hw.1)
    have hGi : G '' E ⊆ interior (filledJulia c) := interior_maximal hGK hGE
    obtain ⟨w, hw⟩ := houtside
    exact limit_inverse_iterates_not_mem_interior hw.2 (fun n => hinv n w hw.1)
      (hlim.tendsto_at hw.1) (hGi (mem_image_of_mem G hw))

lemma inverse_iterates_deriv_tendsto_zero {c : ℂ} {D : Set ℂ} {g : ℕ → ℂ → ℂ}
    {G : ℂ → ℂ} {ν : ℕ → ℕ} {l : Filter ℕ} [l.NeBot] (hD : IsOpen D) (hDc : IsPreconnected D)
    (houtside : (D ∩ (filledJulia c)ᶜ).Nonempty)
    (hν : Tendsto ν l atTop)
    (hg : ∀ n : ℕ, DifferentiableOn ℂ (g n) D)
    (hinv : ∀ n : ℕ, ∀ w ∈ D, (Tantibar c)^[2 * ν n] (g n w) = w)
    (hlim : TendstoLocallyUniformlyOn g G l D) {w : ℂ} (hw : w ∈ D) :
    Tendsto (fun n : ℕ => deriv (g n) w) l (𝓝 0) := by
  obtain ⟨b, hb⟩ := inverse_iterates_limit_constant hD hDc houtside hν hg hinv hlim
  have hder := (hlim.deriv (Eventually.of_forall hg) hD).tendsto_at hw
  have hloc : G =ᶠ[𝓝 w] (fun _ => b) := (hD.eventually_mem hw).mono fun x hx => hb hx
  simpa only [Function.comp_apply, hloc.deriv_eq, deriv_const] using hder

/-- Holomorphic inverse iterates on a bounded connected domain meeting the escaping
set shrink locally uniformly after subtracting the image of a base point. -/
lemma inverse_iterates_shrink {c : ℂ} {D : Set ℂ} {g : ℕ → ℂ → ℂ} {ν : ℕ → ℕ}
    (hD : IsOpen D) (hDc : IsPreconnected D) (hDb : Bornology.IsBounded D)
    (houtside : (D ∩ (filledJulia c)ᶜ).Nonempty)
    (hν : Tendsto ν atTop atTop)
    (hg : ∀ n : ℕ, DifferentiableOn ℂ (g n) D)
    (hinv : ∀ n : ℕ, ∀ w ∈ D, (Tantibar c)^[2 * ν n] (g n w) = w)
    {w₀ : ℂ} (hw₀ : w₀ ∈ D) :
    TendstoLocallyUniformlyOn (fun n w => g n w - g n w₀) (fun _ => 0) atTop D := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hDb
  let R := max (‖c‖ + 2) M
  have hbound : ∀ n : ℕ, ∀ w ∈ D, ‖g n w‖ ≤ R := by
    intro n w hw
    apply norm_le_of_iterate_norm_le (le_max_left _ _) (2 * ν n)
    rw [hinv n w hw]
    exact (hM w hw).trans (le_max_right _ _)
  let H : ℕ → 𝓒 D := fun n =>
    UniformOnFun.ofFun (compacts D) (fun w => g n w - g n w₀)
  let O : 𝓒 D := UniformOnFun.ofFun (compacts D) (fun _ => (0 : ℂ))
  apply (tendsto_𝓒_iff hD (F := H) (f := O)).mp
  apply (Filter.tendsto_iff_ultrafilter H atTop (𝓝 O)).mpr
  intro L hL
  let F : ℕ → 𝓒 D := g
  have hFn : ∀ n : ℕ, F n ∈ 𝓑 D (fun _ => Metric.closedBall (0 : ℂ) R) := by
    intro n
    rw [𝓑_const]
    refine ⟨hg n, fun w hw => ?_⟩
    simpa using hbound n w hw
  have hcompact : IsCompact (𝓑 D (fun _ => Metric.closedBall (0 : ℂ) R)) :=
    isCompact_𝓑 hD (fun _ _ => isCompact_closedBall _ _)
  obtain ⟨G, hG, hLG⟩ := hcompact.ultrafilter_le_nhds (Ultrafilter.map F L)
    (by
      apply le_principal_iff.mpr
      change ∀ᶠ n in (L : Filter ℕ), F n ∈ 𝓑 D (fun _ => Metric.closedBall (0 : ℂ) R)
      exact Eventually.of_forall hFn)
  have hFt : Tendsto F (L : Filter ℕ) (𝓝 G) := hLG
  have hconv := (tendsto_𝓒_iff hD).mp hFt
  obtain ⟨b, hb⟩ := inverse_iterates_limit_constant hD hDc houtside
    (hν.mono_left hL) hg hinv hconv
  have hbase := (hconv.tendsto_at hw₀).tendstoUniformlyOn_const (s := D)
  have hdiff := hconv.sub hbase.tendstoLocallyUniformlyOn
  apply (tendsto_𝓒_iff hD (F := H) (f := O)).mpr
  apply hdiff.congr_right
  intro w hw
  change G w - G w₀ = 0
  rw [hb hw, hb hw₀, sub_self]

end Submission.Obl.parabolic_basin_jordan_boundary
