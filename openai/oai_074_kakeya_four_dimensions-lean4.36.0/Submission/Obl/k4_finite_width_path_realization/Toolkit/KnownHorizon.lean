/- Adapted from same-tree o119, session x0401, commit 19d6f4b3eda81f6d7228948a9996d889733ab672,
   Submission/Obl/k4_finite_width_critical_contradiction/KnownHorizon.lean (namespace renamed; any
   earlier provenance is kept below). -/
import Submission.Obl.k4_finite_width_path_realization.Toolkit.SplitStatements
import Submission.Obl.k4_finite_width_path_realization.Toolkit.CriticalNumerics

/-! Horizon consequences of the proposed exact known-atlas composition cut.
SplitStatements is same-obligation code from x0442, commit a55a703. -/

namespace Submission.Obl.k4_finite_width_path_realization

open MeasureTheory Filter

/-- All chart tests and original terminal observation lists, with no current
floor imposed on a merely known atlas. -/
def Atlas.KnownAt {p : Data} {k : ℕ} (a : Atlas p k) (M D : ℕ) (r : ℝ)
    (lst : Fin (p.W k) → Observation → Finset (Fin a.C)) : Prop :=
  (a.C : ℝ) ≤ p.N k ^ M ∧ a.Separated ∧
  (∀ γ o, ((lst γ o).card : ℝ) ≤ a.κ) ∧
  (∀ b, Chart (p.N k) M D a.κ a.T (a.j b : ℝ) r (p.B k (a.γ b)) (p.E k (a.γ b))
    (a.c b) (a.u b) (a.Q b) (a.R b) (a.A b) (a.F b)
    (∀ z ∈ a.F b, b ∈ lst (a.γ b) (obs (p.B k (a.γ b)) (δ (p.N k) p.L) z))) ∧
  ENNReal.ofReal a.κ⁻¹ ≤ a.mass

def KnownAtlasAt (p : Data) (M D : ℕ) (r h w ε : ℝ) (k : ℕ) : Prop :=
  ∃ a : Atlas p k, 1 ≤ a.κ ∧ a.κ ≤ p.N k ^ ε ∧
    (2 : ℝ) ^ a.T ≤ p.N k ^ (h + ε) ∧
    (∀ b, |Matrix.det (a.Q b)| * (4 : ℝ) ^ a.T ≤ p.N k ^ (-w + ε)) ∧
    ∃ lst, a.KnownAt M D r lst

def KnownAtlas (p : Data) (r h w : ℝ) : Prop :=
  ∃ M D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, KnownAtlasAt p M D r h w ε k

/-- The concrete composition cut supplies one whole valid remainder, and
all terminal and narrow-terminal systems in that remainder can be lifted. -/
theorem exists_remainder_of_known (comp : KnownCompositionExpanded)
    {p : Data} (hp : p.Valid) {r h w : ℝ} (hr : 0 ≤ r) (hrL : r < p.L)
    (hk : KnownAtlas p r h w) :
    ∃ q : Data, q.Valid ∧ q.L = p.L - r ∧ q.d = p.d ∧ q.S = p.S ∧ q.η = p.η ∧
      (∀ h' e : ℝ, 0 < e → Terminal q h' → Terminal p (h + h' + e)) ∧
      (∀ h' w' : ℝ, NarrowTerminal q h' w' → NarrowTerminal p (h + h') (w + w')) := by
  have hexpanded := comp p.N p.K p.L p.d p.S p.η p.W p.ω p.ν p.E p.P p.B
    p.f p.g p.G hp r h w hr hrL
  obtain ⟨N', K', W', ω', ν', E', P', B', f', g', G', hq, hterm, hnt⟩ :=
      hexpanded (by
        obtain ⟨M, D, hs⟩ := hk
        refine ⟨M, D, fun ε hε => (hs ε hε).mono fun k ha => ?_⟩
        obtain ⟨a, hκ, hκN, hT, hwidth, lst, hC, hdis, hlists, hcharts, hmass⟩ := ha
        exact ⟨a.κ, hκ, hκN, a.T, a.C, a.γ, a.j, a.c, a.u, a.Q, a.R,
          a.A, a.F, lst, hT, hwidth, hC, hdis, hlists, hcharts, hmass⟩)
  let q : Data := ⟨N', K', p.L - r, p.d, p.S, p.η, W', ω', ν', E', P', B', f', g', G'⟩
  refine ⟨q, hq, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro h' e he ht
    exact (expandedTerminal_iff p _).mp
      (hterm h' e he ((expandedTerminal_iff q h').mpr ht))
  · intro h' w' ht
    exact (expandedNarrowTerminal_iff p _ _).mp
      (hnt h' w' ((expandedNarrowTerminal_iff q h' w').mpr ht))

/-- Arbitrary positive margins in terminal lifting suffice for the exact
horizon infimum inequality. No optimizer is assumed to attain its infimum. -/
theorem horizon_le_known_plus_remainder (hi : InitialHorizon)
    {p q : Data} (hp : p.Valid) (hq : q.Valid) {h : ℝ}
    (hlift : ∀ h' e : ℝ, 0 < e → Terminal q h' → Terminal p (h + h' + e)) :
    horizon p ≤ h + horizon q := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  let ε := (b - h - horizon q) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hterm : Terminal q (horizon q + ε) :=
    terminal_of_horizon_lt hi hq (by linarith)
  have hbound := horizon_le hp (hlift _ ε hε hterm)
  dsimp [ε] at hbound
  linarith

/-- The setup's global upper rate bounds the completion of any known atlas.
Its dimension tolerance is chosen before the exact original problem. -/
theorem ExtremalSetup.known_horizon_bound {ds rate S η τ : ℝ}
    (es : ExtremalSetup ds rate S η) (comp : KnownCompositionExpanded)
    (hi : InitialHorizon) (hτ : 0 < τ) :
    ∃ a : ℝ, 0 < a ∧ ∀ p : ExactProblem, p.1.S = S → p.1.η = η →
      p.1.d < ds + a → ∀ r h w : ℝ, 0 ≤ r → r < p.1.L →
        KnownAtlas p.1 r h w → horizon p.1 ≤ h + (rate + τ) * (p.1.L - r) := by
  obtain ⟨a, ha, hupper⟩ := es.upper τ hτ
  refine ⟨a, ha, fun p hS hη hd r h w hr hrL hk => ?_⟩
  obtain ⟨q, hq, hqL, hqd, hqS, hqη, hlift, _⟩ := exists_remainder_of_known comp p.2 hr hrL hk
  have hH := horizon_le_known_plus_remainder hi p.2 hq hlift
  have hqbound := hupper ⟨q, hq⟩ (hqS.trans hS) (hqη.trans hη) (by simpa only [hqd] using hd)
  rw [hqL] at hqbound
  linarith

/-- Uniform exclusion of a fixed-depth gain beyond any rounded critical
node, including the depth-zero origin. The tolerances precede the problem. -/
theorem ExtremalSetup.no_known_depth_gain {ds rate S η Δ e₀ : ℝ}
    (es : ExtremalSetup ds rate S η) (comp : KnownCompositionExpanded)
    (hi : InitialHorizon) (hΔ : 0 < Δ) (he₀ : 0 < e₀) :
    ∃ e t : ℝ, 0 < e ∧ e ≤ e₀ ∧ 0 < t ∧
      ∀ p : ExactProblem, NearMaximizer ds rate S η t p →
        ∀ r₀ s r h₀ h w : ℝ, 0 ≤ r₀ → |r₀ - s| ≤ e →
          r₀ + Δ ≤ r → r < 1 → h₀ ≤ rate * s + e →
          h ≤ h₀ + rate * Δ / 2 → ¬ KnownAtlas p.1 r h w := by
  let q := rate * Δ / 32
  have hq : 0 < q := by dsimp [q]; positivity [es.rate_pos]
  obtain ⟨a, ha, hbound⟩ := es.known_horizon_bound comp hi hq
  let e := min e₀ (rate * Δ / (64 * (rate + 2)))
  have he : 0 < e := lt_min he₀ (by positivity [es.rate_pos])
  have hecap : e ≤ e₀ := min_le_left _ _
  have herate : (rate + 2) * e ≤ rate * Δ / 64 := by
    have hpos : 0 < rate + 2 := by linarith [es.rate_pos]
    have hsmall := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hpos)).mp
      (min_le_right e₀ (rate * Δ / (64 * (rate + 2))))
    dsimp [e]
    nlinarith
  let t := min a q
  have ht : 0 < t := lt_min ha hq
  refine ⟨e, t, he, hecap, ht, fun p hp r₀ s r h₀ h w hr₀ hround hdepth hr1 hnode houtput hk => ?_⟩
  obtain ⟨hL, hS, hη, hd, hH⟩ := hp
  have hd' : p.1.d < ds + a := lt_of_lt_of_le hd (by
    have := min_le_left a q
    dsimp [t] at *
    linarith)
  have hr : 0 ≤ r := by linarith
  have hrL : r < p.1.L := by simpa only [hL] using hr1
  have hcompose := hbound p hS hη hd' r h w hr hrL hk
  rw [hL] at hcompose
  apply depth_gain_from_approximate_node es.rate_pos.le hq.le hr hdepth hround
    hnode houtput (show horizon p.1 ≤ h + (rate + q) * (1 - r) + e by linarith) hH
  have htq : t ≤ q := min_le_right _ _
  dsimp [q] at *
  nlinarith [mul_pos es.rate_pos hΔ]

end Submission.Obl.k4_finite_width_path_realization
