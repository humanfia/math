-- Adapted from this LOT tree, o265 (k4_staged_weak_breadth_discovery), branch x1031,
-- commit 2bb8b824, file Submission/Obl/k4_staged_weak_breadth_discovery/Broad/BroadRestoration.lean;
-- namespace renamed to this obligation. Attributions in the file are kept.
import Submission.Obl.k4_physical_parent_potential_candidates.Broad.GroupSampledExit
import Submission.Obl.k4_physical_parent_potential_candidates.Broad.FrameFacts
import Submission.Obl.k4_physical_parent_potential_candidates.Broad.Restoration.DiscriminantFromGroup

/-!
# The broad completion through degree restoration

The broad engine's (c)+(d) back end in its final form. From the old packet's chart, a potential
with whole-block own-intercept fits on retained lines, a counted measure without light
observation cells, a broad core group with MK3 data, and two source facts on the source set
`Hs` (a per-bin base density cap and per-observation-cell strip breadth of velocities), it
produces the frozen `cd` through the sampled exit (`cd_of_physical_group`).

Inside:
* one sign class of group cells carries half of the MK3 group mass (`exists_sign_group_cells`);
* the group events `Gev = Hs ∩ cellIdx⁻¹(signCells σ)` are physical group points along their
  trajectories near each event (`physicalGroupPoint_near_event`, `groupCell_event`);
* the diagonal frame places them in `[0, 1/2]³` with speed at most `1/h`;
* their normalized base density, grid strip breadth, and the discriminant coefficient bound
  (`discriminant_coeff_bound_of_group`) are derived;
* the purely numerical conditions of the exit are passed through as hypotheses.

No unisolvence of the velocities is assumed: the restoration inside the exit (o144) also covers
velocities on a conic.
-/

namespace Submission.Obl.k4_physical_parent_potential_candidates.Broad

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ContinuousKakeya Submission.Lib.K4ChartLifting
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic
open scoped NNReal ENNReal

noncomputable section

/-- A planar vector with coordinates at most `K` has norm at most `2K`. -/
lemma norm_toLp_two_le {x y K : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) :
    ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 * K := by
  have hK : 0 ≤ K := le_trans (abs_nonneg _) hx
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]

/-- The normalized hidden curvature bound. -/
lemma abs_inv_sq_mul_le {Bv κ δi At X : ℝ} (hBv : 0 < Bv) (hδ : 0 < δi)
    (hX : |X| ≤ κ * Bv ^ 2 / δi) (hκAt : κ ≤ At) : |Bv⁻¹ ^ 2 * X| ≤ At / δi := by
  rw [abs_mul, abs_pow, abs_inv, abs_of_pos hBv]
  calc (Bv⁻¹) ^ 2 * |X| ≤ (Bv⁻¹) ^ 2 * (κ * Bv ^ 2 / δi) := by gcongr
    _ = κ / δi := by field_simp
    _ ≤ At / δi := by gcongr

/-- **The broad completion through degree restoration.** -/
theorem cd_of_broad_group (d : ℕ) (hd : 2 ≤ d) :
    ∃ Mexp q : ℕ, 1 ≤ Mexp ∧ 1 ≤ q ∧ ∃ K C Cx Cd : ℝ, 0 < K ∧ 1 ≤ C ∧ 1 ≤ Cx ∧ 0 < Cd ∧
    ∀ (Cloc J : ℕ), DenseJetBound (864 * (2 * (d + 1)) + 2) J →
    ∀ {Nk L : ℝ} {W : ℕ} {ν : Fin W → Measure Ln} {B : Fin W → ℝ} {Mp Dp Mc : ℕ}
      {d₁ ρ gain ε κ : ℝ} {r : ℕ → ℝ} {T : ℕ → ℕ} {Cn : ℕ} {lev : Fin Cn → ℕ}
      {γ : Fin Cn → Fin W} {j : Fin Cn → ℕ} {A : Fin Cn → Set Ln} {H : Fin W → Set Ev}
      (b : Fin Cn) {Evs : Set Ev} {c u : P2} {Qf : Matrix (Fin 2) (Fin 2) ℝ} {Rb : Po}
      {Fb : Set Ev} {ex : Prop},
    ch Nk Mp Dp κ (T (lev b)) (j b : ℝ) (r (lev b)) (B (γ b)) Evs c u Qf Rb (A b) Fb ex →
    j b < 2 ^ T (lev b) → 1 ≤ Nk → 0 < B (γ b) → 1 ≤ κ → IsFiniteMeasure (ν (γ b)) →
    ∀ (ag : ℝ), gain ≤ ag → ag ≤ 1 / 8 → r (lev b) + 2 * ag * L ≤ L → 0 ≤ ag * L →
    -- the potential and its own-intercept fits on retained lines
    ∀ (P : MvPolynomial (Fin 3) ℝ) (cpt : Ln → ℝ) (εfit : ℝ) (Aret : Set Ln),
      P.totalDegree ≤ d → 0 ≤ εfit → Aret ⊆ A b →
      (∀ l ∈ Aret, ∀ t ∈ Icc ((j b : ℝ) / (2:ℝ) ^ T (lev b))
          (((j b : ℝ) + 1) / (2:ℝ) ^ T (lev b)),
        |MvPolynomial.eval (xp l t) Rb - MvPolynomial.eval (fun i => xp l t i.castSucc) P -
          cpt l| ≤ εfit) →
    -- the source set and the pruned counted measure
    ∀ (Hs : Set Ev), MeasurableSet Hs → (∀ q ∈ Hs, q ∈ H (γ b) ∧ q ∈ Fb ∧ q.1 ∈ Aret) →
    ∀ (inc : Measure Ev) [IsFiniteMeasure inc], inc ≤ ((ν (γ b)).prod volume).restrict Hs →
    ∀ (p a mc : ℝ), 0 < p → 0 < a → 0 < mc →
      (∀ k, inc (cellIdx p (B (γ b)) a ⁻¹' {k}) = 0 ∨
        ENNReal.ofReal mc ≤ inc (cellIdx p (B (γ b)) a ⁻¹' {k})) →
    -- the core group
    ∀ (Λ : Set Ln) (c₀ ω₀ ω : ℝ), MeasurableSet Λ → 0 ≤ ω₀ →
      (∀ l ∈ Λ, l ∈ Aret ∧ |cpt l - c₀| ≤ ω₀) →
    ∀ (Ck ρb cb K' w : ℝ), 0 ≤ Ck → FiniteMK 3 Ck → 0 < ρb → 0 ≤ cb → 1 ≤ K' → 0 < w →
      (∀ n : Fin 3 → ℤ, ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
        Module.finrank ℝ V < 3 →
        cb * inc.real {ω | ω.1 ∈ Λ ∧ cubeIdx p ω = n} ≤
          (inc.restrict {ω | ω.1 ∈ Λ ∧ cubeIdx p ω = n}).real
            {ω | ρb ≤ Metric.infDist (baseDir ω.1) (V : Set _)}) →
    ∀ (Mg : ℝ), 0 < Mg → Mg ≤ inc.real {ω | ω.1 ∈ Λ} → (ν (γ b)).real Λ ≤ K' * Mg / w →
    -- the window of the enlarged group and the sign gap across a cell
      ω₀ + 2 * εfit + lipBox (Rb - liftBase P) (2 * Nk ^ Mp) * (3 * p) +
        (κ * B (γ b) + lipBox (pderiv 3 Rb) (2 * Nk ^ Mp) * (3 * p)) * (a / B (γ b)) ≤ ω →
      lipBox (pderiv 3 Rb) (2 * Nk ^ Mp) * (3 * p) + κ * B (γ b) * a / δ Nk (r (lev b)) ≤
        B (γ b) / κ →
    -- the diagonal frame
    ∀ (D Kv ℓ : ℝ) (y₀ : Fin 2 → ℝ) (g : Fin 3 → ℕ) (wi : Fin 3 → ℤ), 0 < D → 0 ≤ Kv →
      4 * ((2:ℝ) ^ T (lev b))⁻¹ * Kv ≤ D → 0 < ℓ →
      (∀ l ∈ A b, |l.2 3| ≤ Kv ∧ |l.2 4| ≤ Kv) →
      (∀ q ∈ Hs, ∀ e : Fin 2, y₀ e ≤ basePoint q e.succ ∧ basePoint q e.succ ≤ y₀ e + D / 2) →
      (∀ i, 0 < g i) →
      (∀ i, frameScale ((2:ℝ) ^ T (lev b))⁻¹ D i * ℓ = p * g i) →
      (∀ i, frameCorner ((j b : ℝ) / (2:ℝ) ^ T (lev b)) y₀ i = p * wi i) →
    -- the source facts: per-bin base density cap, per-cell strip breadth of velocities
    ∀ (cap δv : ℝ) (κs : ℝ≥0∞), 0 < cap → 0 < δv →
      (∀ U : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet U → ∀ n : ℤ,
        ((ν (γ b)).prod volume) (Hs ∩ {q | basePoint q ∈ U ∧ binIdx (B (γ b)) a q = n}) ≤
          ENNReal.ofReal cap * volume U) →
      (∀ (k : (Fin 3 → ℤ) × ℤ) (m : EuclideanSpace ℝ (Fin 2)) (c₀' : ℝ), ‖m‖ = 1 →
        ((ν (γ b)).prod volume) (Hs ∩ cellIdx p (B (γ b)) a ⁻¹' {k} ∩
          {q | |inner ℝ m (WithLp.toLp 2 ![q.1.2 3, q.1.2 4] : EuclideanSpace ℝ (Fin 2)) - c₀'|
            ≤ δv}) ≤
        κs * ((ν (γ b)).prod volume) (Hs ∩ cellIdx p (B (γ b)) a ⁻¹' {k})) →
      686 * κs < 1 →
    -- derived quantities
    ∀ (εf Vc τw Wmax β mG Mtot : ℝ) (Kb : ℕ),
      εf = Cx * εfit + ω → Vc = Cx * (κ * δ Nk (r (lev b))) →
      τw = ((2:ℝ) ^ T (lev b))⁻¹ / (4 * κ ^ 2) → Wmax = B (γ b) * (2 * Nk ^ Mp) →
      Kb = ⌈4 * κ * (2 * (εfit + ω₀) + lipBox (Rb - liftBase P) (2 * Nk ^ Mp) * (3 * p)) / a
        + 2⌉₊ →
      β = cap * Kb * (2 * ((2:ℝ) ^ T (lev b))⁻¹ * D ^ 2) →
      mG = (((ρb / 2) ^ 3 / 2 * cb ^ 3) * (w / p) ^ 3 / ((8 * Ck * 2 ^ 3) ^ 2 * K' ^ 9)) *
        mc / 2 →
      Mtot = (ν (γ b) (A b)).toReal * ((2:ℝ) ^ T (lev b))⁻¹ →
    -- free parameters of the exit and its numerical conditions
    ∀ (A_R : ℝ) (Mz MH : ℕ) (A0 Z At θ hx Vr η Av τs HR w' : ℝ),
      2 ≤ A_R → 2 * (2 * κ) ^ 2 ≤ A_R ^ 2 →
      4 * (κ / (2 * δ Nk (r (lev b)))) * εf ≤ (2 * (2 * κ) ^ 2)⁻¹ →
      Cd * (32 * (((2 * d : ℕ) : ℝ) + 1) / (mG / β)) ^ (3 * (2 * d)) * ((2 * κ) ^ 2 + 1) ≤
        A_R →
      0 < mG → mG ≤ β → κ ^ 2 ≤ At * (A_R ^ q) ^ Mexp → 0 < w' →
      1 + 2 * (1 + w') ^ 2 ≤ At ^ 2 → Real.sqrt 3 * ((A_R ^ q) ^ Mexp * ℓ) ≤ hx → w' ≤ hx →
      A0⁻¹ ≤ ((2 * ((2:ℝ) ^ T (lev b))⁻¹ / D) * δv) ^ 2 - 4 * w' * (2 * 1 + w' / 2) →
      Real.sqrt 3 * ((A_R ^ q) ^ Mexp * (((A_R ^ q) ^ (Mexp + 1))⁻¹ + ℓ)) ≤ 1 →
      2 * ENNReal.ofReal (2 * (2 * ((A_R ^ q) ^ (Mexp + 1))⁻¹ / ℓ + 2) ^ 3 /
          (mG / (A_R ^ q) ^ (3 * (1 + (Mexp + 1)) + 14))) ^ 7 *
        (ENNReal.ofReal (β / ((A_R ^ q) ^ Mexp) ^ 3) * ENNReal.ofReal A0⁻¹) *
          ENNReal.ofReal Mtot ^ 6 ≤ 1 - (686 * κs + 7 * 0) →
      2 * κ ≤ At → At ≤ A0 → 0 < εf → δ Nk (r (lev b)) ≤ 1 → 0 < θ → θ ≤ 1 → 0 ≤ hx →
      0 ≤ Vr → Vr ≤ A0 → 0 ≤ τs → τs ≤ τw →
      (A_R ^ q) ^ Mexp * (2:ℝ) ^ T (lev b) * τs ≤ 1 / 2 →
      εf * (2 * κ) ^ 19 ≤ At * δ Nk (r (lev b) + ag * L) →
      1 ≤ HR → (∀ i, |frameCorner ((j b : ℝ) / (2:ℝ) ^ T (lev b)) y₀ i| ≤ HR) →
      2 * ((2:ℝ) ^ T (lev b))⁻¹ ≤ HR → D ≤ HR → (B (γ b))⁻¹ ≤ HR →
      1296 * Nk ^ Mp * (4 * HR) ^ 2 ≤ Z → A0 ^ (J + 1) ≤ Z →
      (δ Nk (r (lev b) + ag * L))⁻¹ ≤ Z →
      2 ≤ Av → Av ^ J * (Wmax + At * δ Nk (r (lev b) + ag * L)) ≤ Z →
      K * θ ^ (-C) * At ^ 28 ≤ A0 / 2 →
      At ^ (J + 9) * hx * ((A0 ^ (J + 1)) ^ Cloc * δ Nk (r (lev b))) ≤
        A0 * δ Nk (r (lev b) + ag * L) →
      A0 ^ J * Vr * At ^ 9 * hx ≤ A0 / 2 * (δ Nk (r (lev b) + ag * L) / δ Nk (r (lev b))) →
      Av⁻¹ ≤ (mG / (A_R ^ q) ^ (3 * (1 + (Mexp + 1)) + 14)) / (β / ((A_R ^ q) ^ Mexp) ^ 3) →
      Av ^ J * (Vc / δ Nk (r (lev b)) +
        At ^ 4 * δ Nk (r (lev b) + ag * L) / δ Nk (r (lev b))) ≤ Vr →
      Mz * Cloc + 2 * MH + 11 ≤ Mc → Z ≤ Nk ^ Mz →
      (∀ i, (A_R ^ q) ^ Mexp * (|frameShift ((2:ℝ) ^ T (lev b))⁻¹ D
          (frameCorner ((j b : ℝ) / (2:ℝ) ^ T (lev b)) y₀) i| + 1) ≤ Nk ^ MH) →
      (∀ i k, (A_R ^ q) ^ Mexp * |frameMat ((2:ℝ) ^ T (lev b))⁻¹ D i k| ≤ Nk ^ MH) →
      |B (γ b)| ≤ Nk ^ MH →
      0 < η → η ≤ min ((2 : ℝ) ^ T (lev b) * τs) (1 / 2) →
      restorationRemezFactor η * (A0 ^ (J + 1)) ^ Cloc ≤ Nk ^ (ρ * gain * L + ε) →
      ENNReal.ofReal (Nk ^ (-((d₁ * ag + ρ * gain) * L) - ε) / (2 : ℝ) ^ T (lev b)) *
          ν (γ b) (A b) ≤
        ENNReal.ofReal (mG / (A_R ^ q) ^ (3 * (1 + (Mexp + 1)) + 14)) →
    cd Cloc J (864 * (2 * (d + 1)) + 2) Nk L W ν B Mc d₁ ρ gain ε r T Cn lev γ j A H := by
  obtain ⟨Mexp, q, hMexp, hq, K, C, hK, hC, hexit⟩ := cd_of_physical_group d hd
  obtain ⟨Cx, hCx, hgp⟩ := physicalGroupPoint_near_event d
  obtain ⟨Cd, hCd, hdisc⟩ := discriminant_coeff_bound_of_group.{0} d
  refine ⟨Mexp, q, hMexp, hq, K, C, Cx, Cd, hK, hC, hCx, hCd, ?_⟩
  intro Cloc J hjet Nk L W ν B Mp Dp Mc d₁ ρ gain ε κ r T Cn lev γ j A H b Evs c u Qf Rb Fb ex
    hch hjb hN hB hκ1 hνfin ag hag hag8 hroom hagL P cpt εfit Aret hPdeg hε hAret hfit
    Hs hHsm hHs inc hincfin hincHs p a mc hp ha hmc hlight Λ c₀ ω₀ ω hΛm hω₀ hΛ
    Ck ρb cb K' w hCk hMK hρb hcb hK' hw hbroad Mg hMg hcover hprior hω hsignC
    D Kv ℓ y₀ g wi hD hKv hDK hℓ hvel hplace hg hgL hwi cap δv κs hcap0 hδv hcap hbreadth hκs
    εf Vc τw Wmax β mG Mtot Kb hεf hVc hτw hWmax hKb hβ hmG hMtot
    A_R Mz MH A0 Z At θ hx Vr η Av τs HR w' hAR hAR2 hεsmall hdiscA hmG0 hmGβ hdirN hw'
    hRN hchN hwhN hdetN hballN hvolN hAt hAtA0 hεf0 ha01 hθ hθ1 hhx hVr hVrA hτs hτsw hspeed
    hband hHR hz₀HR h2hHR hDHR hBHR hZR hAZ hbZ hAv hfZ hconst hsmall2 hsmall3 hvolμ hVcr
    hformat hZN hcN hMN hBN hη hηmin hbudget hfloor
  classical
  -- basic quantities
  set Bv := B (γ b) with hBv
  set h : ℝ := ((2:ℝ) ^ T (lev b))⁻¹ with hh
  have hh0 : 0 < h := by positivity
  set t₀ : ℝ := (j b : ℝ) / (2:ℝ) ^ T (lev b) with ht₀
  have hblock : ((j b : ℝ) + 1) / (2:ℝ) ^ T (lev b) = t₀ + h := by rw [ht₀, hh]; ring
  set blk := Icc t₀ (((j b : ℝ) + 1) / (2:ℝ) ^ T (lev b)) with hblk
  set z₀ := frameCorner t₀ y₀ with hz₀
  set c₁ := frameShift h D z₀ with hc₁
  set M₁ := frameMat h D with hM₁
  set M₁' := frameMatInv h D with hM₁'
  set B' := Bv⁻¹ with hB'
  set δi := δ Nk (r (lev b)) with hδi
  set b0 := δ Nk (r (lev b) + ag * L) with hb0
  set lam := (A_R ^ q) ^ Mexp with hlam
  have hδi0 : 0 < δi := δ_pos _ _
  have hb00 : 0 < b0 := δ_pos _ _
  have hNM : 1 ≤ Nk ^ Mp := one_le_pow₀ hN
  have hκ0 : 0 < κ := by linarith
  have hB'B : B' * Bv = 1 := inv_mul_cancel₀ hB.ne'
  set μ0 : Measure Ev := (ν (γ b)).prod volume with hμ0
  -- chart facts
  have hch' := hch
  obtain ⟨_, _, _, _, hRdeg, hRcoeff, _, hFbm, _, hAch, hFch, _⟩ := hch'
  have hHsF : ∀ q ∈ Hs, q.1 ∈ A b ∧ q.2 ∈ blk := fun q hq =>
    ⟨(hFch q (hHs q hq).2.1).2.1, (hFch q (hHs q hq).2.1).2.2.1⟩
  -- the counted measure, seen on the packet and on retained lines
  have hinc : inc ≤ (μ0.restrict {p | p ∈ H (γ b) ∧ p ∈ Fb}) :=
    hincHs.trans (Measure.restrict_mono (show Hs ⊆ {p | p ∈ H (γ b) ∧ p ∈ Fb} from
      fun q hq => ⟨(hHs q hq).1, (hHs q hq).2.1⟩) le_rfl)
  have hincA : inc {q | q.1 ∉ Aret} = 0 := by
    refine le_antisymm ?_ zero_le
    calc inc {q | q.1 ∉ Aret} ≤ (μ0.restrict Hs) {q | q.1 ∉ Aret} := hincHs _
      _ = μ0 ({q | q.1 ∉ Aret} ∩ Hs) := Measure.restrict_apply' hHsm
      _ = 0 := by
          rw [show {q : Ev | q.1 ∉ Aret} ∩ Hs = ∅ by
            ext q; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro hqA hq; exact hqA (hHs q hq).2.2]
          exact measure_empty
  -- one sign class carries half of the MK3 group mass
  obtain ⟨σ, hσ, hmassσ⟩ := exists_sign_group_cells b hch hN hκ1 hB Aret hAret inc hinc hincA
    p a hp (ENNReal.ofReal mc) hlight Λ hΛm (fun l hl => (hΛ l hl).1) Ck ρb cb K' w hCk hMK
    hρb hcb hK' hw hbroad Mg hMg hcover hprior
  set S := signCells p Bv a Λ Aret blk Fb Rb σ with hS
  set Gev := Hs ∩ cellIdx p Bv a ⁻¹' S with hGevdef
  have hGm : MeasurableSet Gev :=
    hHsm.inter (measurable_cellIdx p Bv a (Set.to_countable S).measurableSet)
  have hσ0 : σ ≠ 0 := by
    intro h0; rw [h0] at hσ; norm_num at hσ
  -- the mass of the group events
  have hmass : ENNReal.ofReal mG ≤ μ0 Gev := by
    have h1 : inc (cellIdx p Bv a ⁻¹' S) ≤ μ0 Gev := by
      calc inc (cellIdx p Bv a ⁻¹' S) ≤ (μ0.restrict Hs) (cellIdx p Bv a ⁻¹' S) := hincHs _
        _ = μ0 (cellIdx p Bv a ⁻¹' S ∩ Hs) := Measure.restrict_apply' hHsm
        _ = μ0 Gev := by rw [hGevdef, Set.inter_comm]
    set βMK := ((ρb / 2) ^ 3 / 2 * cb ^ 3) * (w / p) ^ 3 / ((8 * Ck * 2 ^ 3) ^ 2 * K' ^ 9)
      with hβMK
    have hβMK0 : 0 ≤ βMK := by positivity
    have h2 : ENNReal.ofReal mG * 2 = ENNReal.ofReal βMK * ENNReal.ofReal mc := by
      rw [hmG, ← ENNReal.ofReal_mul hβMK0, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have h3 : ENNReal.ofReal mG * 2 ≤ 2 * μ0 Gev := by
      rw [h2]; exact hmassσ.trans (by gcongr)
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    rw [mul_comm 2 (μ0 Gev)] at h3
    exact (ENNReal.mul_le_mul_iff_left h2ne h2top).mp h3
  have hGne : Gev.Nonempty := by
    apply nonempty_of_measure_ne_zero (μ := μ0)
    intro h0
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hmass
    linarith
  obtain ⟨q0, hq0⟩ := hGne
  have hq0F := hHsF q0 hq0.1
  -- the hidden curvature of the old test is bounded everywhere
  have hdeg0 : (pderiv 3 (pderiv 3 Rb)).totalDegree = 0 := by
    have h1 := Submission.Lib.K4HiddenQuadratic.totalDegree_pderiv_le_pred (pderiv 3 Rb) 3
    have h2 := Submission.Lib.K4HiddenQuadratic.totalDegree_pderiv_le_pred Rb 3
    omega
  have hcurvR : ∀ x : Fin 4 → ℝ, |MvPolynomial.eval x (pderiv 3 (pderiv 3 Rb))| ≤
      κ * Bv ^ 2 / δi := by
    intro x
    rw [eval_eq_of_totalDegree_eq_zero hdeg0 x (xp q0.1 q0.2), xp_eq_x]
    exact ((hAch q0.1 hq0F.1).2.2 q0.2 hq0F.2).2.2.2
  -- degrees
  have hR0deg : (Rb - MvPolynomial.C c₀).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le hRdeg (by simp))
  have hRPdeg : (Rb - liftBase P).totalDegree ≤ d :=
    (totalDegree_sub _ _).trans (max_le (hRdeg.trans hd)
      ((totalDegree_rename_le _ _).trans hPdeg))
  -- the small-fit condition of the native equation
  have hsmallA : 4 * |nativeA (transportPolynomial z₀ M₁' B' (Rb - MvPolynomial.C c₀))| * εf ≤
      (2 * (2 * κ) ^ 2)⁻¹ := by
    have hpd : pderiv 3 (pderiv 3 (Rb - MvPolynomial.C c₀)) = pderiv 3 (pderiv 3 Rb) := by simp
    have hA := abs_nativeA_transport_le hR0deg z₀ M₁' hB hB'B hδi0 (xp q0.1 q0.2)
      (by rw [hpd]; exact hcurvR _)
    refine le_trans ?_ hεsmall
    gcongr
  -- the normalized base point in the diagonal frame
  have hnb : ∀ q : Ev, normalizedBase c₁ M₁ Bv (graphPoint q.1 q.2) =
      (WithLp.toLp 2 (fun i => (basePoint q i - z₀ i) / frameScale h D i) :
        EuclideanSpace ℝ (Fin 3)) := by
    intro q
    ext i
    rw [normalizedBase_frame_coord]
  -- every group event: retained line in the block, window, sign, placement
  have hevent : ∀ q ∈ Gev, q.1 ∈ Aret ∧ q.2 ∈ blk ∧ q ∈ Fb ∧ |cpt q.1 - c₀| ≤ ω ∧
      Bv / κ ≤ σ * MvPolynomial.eval (xp q.1 q.2) (pderiv 3 Rb) := by
    intro q hq
    obtain ⟨hqHs, hqS⟩ := hq
    obtain ⟨-, hqF, hqA⟩ := hHs q hqHs
    have hqt := (hHsF q hqHs).2
    obtain ⟨hw1, hw2⟩ := groupCell_event hch hjb hN hκ1 hB P cpt εfit c₀ ω₀ ω Aret hAret hfit Λ
      (fun l hl => (hΛ l hl).2) hp ha hσ hω hsignC hqS hqA hqt hqF
    exact ⟨hqA, hqt, hqF, hw1, hw2⟩
  -- physical group points along the trajectories
  have hGev : ∀ p' ∈ Gev, p' ∈ H (γ b) ∧ p'.1 ∈ A b ∧
      p'.2 ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b)) (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)) ∧
      normalizedBase c₁ M₁ Bv (graphPoint p'.1 p'.2) ∈ Metric.closedBall (0 : Base) 1 ∧
      |Bv * graphPoint p'.1 p'.2 3| ≤ Wmax ∧
      ∀ t, |t - p'.2| ≤ τw →
        PhysicalGroupPoint B' (Rb - MvPolynomial.C c₀) Rb P εf (2 * κ) σ Vc
            (graphPoint p'.1 t) ∧
          ‖normalizedBase c₁ M₁ Bv (graphPoint p'.1 t) -
            normalizedBase c₁ M₁ Bv (graphPoint p'.1 p'.2)‖ ≤ h⁻¹ * |t - p'.2| := by
    intro p' hp'
    obtain ⟨hpA, hpt, hpF, hpw, hps⟩ := hevent p' hp'
    have hpHs := hp'.1
    have hpAb := hAret hpA
    refine ⟨(hHs p' hpHs).1, hpAb, hpt, ?_, ?_, ?_⟩
    · have hpt' : p'.2 ∈ Icc t₀ (t₀ + h) := by rw [← hblock]; exact hpt
      exact (normalizedBase_frame_mem hh0 hD y₀ Bv hpt' (hplace p' hpHs)).2
    · rw [hWmax]
      have hj1 : ((j b : ℝ) + 1) ≤ (2:ℝ) ^ T (lev b) := by exact_mod_cast hjb
      have h2T : (0:ℝ) < (2:ℝ) ^ T (lev b) := by positivity
      have hunit : p'.2 ∈ Icc (0:ℝ) 1 := by
        refine ⟨le_trans (by positivity) hpt.1, hpt.2.trans ?_⟩
        rw [div_le_one h2T]; exact hj1
      have hx3 : |graphPoint p'.1 p'.2 3| ≤ 2 * Nk ^ Mp := by
        rw [graphPoint_eq_trajPoint]
        exact abs_x_le hNM (hAch p'.1 hpAb).2.1 hunit 3
      rw [abs_mul, abs_of_pos hB]
      exact mul_le_mul_of_nonneg_left hx3 hB.le
    · intro t ht
      refine ⟨?_, ?_⟩
      · have := hgp hch hκ1 hB P hRPdeg p'.1 (cpt p'.1) c₀ εfit ω σ p'.2 hpAb hε
          (le_trans (abs_nonneg _) hpw) (hfit p'.1 hpA) hpw hσ hpt hps t (by rw [← hτw]; exact ht)
        rw [hεf, hVc]
        exact this
      · exact normalizedBase_frame_speed hh0 hD hKv hDK z₀ Bv (hvel p'.1 hpAb).1
          (hvel p'.1 hpAb).2 t p'.2
  -- frame relations
  have hM : M₁' * M₁ = 1 := frameMatInv_mul hh0 hD
  have hc : ∀ k, z₀ k = -∑ i : Fin 3, M₁' k i * c₁ i := frameShift_inv hh0 hD z₀
  -- base density of the group events in the frame
  have hsmall' : lipBox (pderiv 3 Rb) (2 * Nk ^ Mp) * (3 * p) ≤ Bv / κ := by
    have : 0 ≤ κ * Bv * a / δi := by positivity
    linarith
  have hbins : ∀ cube : Fin 3 → ℤ, ∃ Fc : Finset ℤ, Fc.card ≤ Kb ∧ ∀ k, (cube, k) ∈ S → k ∈ Fc := by
    intro cube
    obtain ⟨Fc, hFc, hFcS⟩ := signCells_bins hch hjb hN hκ1 hB P cpt εfit c₀ ω₀ hε hω₀ Aret hAret
      hfit Λ (fun l hl => (hΛ l hl).2) (σ := σ) hp ha hsmall' cube
    refine ⟨Fc, ?_, hFcS⟩
    rw [hKb]
    exact Nat.cast_le.mp (hFc.trans (Nat.le_ceil _))
  have hdom : ∀ U : Set Base, MeasurableSet U →
      μ0 (Gev ∩ (fun p : Event => normalizedBase c₁ M₁ Bv (graphPoint p.1 p.2)) ⁻¹' U) ≤
        ENNReal.ofReal β * volume U := by
    intro U hU
    set V : Set (EuclideanSpace ℝ (Fin 3)) := {z | (WithLp.toLp 2
      (fun i => (z i - z₀ i) / frameScale h D i) : EuclideanSpace ℝ (Fin 3)) ∈ U} with hV
    have hVm : MeasurableSet V := by
      refine (Measurable.comp (PiLp.continuous_toLp 2 _).measurable ?_) hU
      refine measurable_pi_iff.mpr fun i => ?_
      exact ((measurable_pi_apply i).comp (PiLp.volume_preserving_ofLp (Fin 3)).measurable).sub_const _
        |>.div_const _
    have hset : Gev ∩ (fun p : Event => normalizedBase c₁ M₁ Bv (graphPoint p.1 p.2)) ⁻¹' U =
        cellIdx p Bv a ⁻¹' S ∩ Hs ∩ {q | basePoint q ∈ V} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hGevdef, hV, hnb q]
      tauto
    rw [hset]
    refine (measure_cells_base_le μ0 Hs S Kb hbins hcap V hVm).trans ?_
    rw [volume_frame_preimage hh0 hD z₀ U hU, hβ]
    have hcap0' : 0 ≤ cap := hcap0.le
    apply le_of_eq
    rw [ENNReal.ofReal_mul (show 0 ≤ cap * (Kb : ℝ) by positivity), ENNReal.ofReal_mul hcap0',
      ENNReal.ofReal_natCast]
    ring
  -- total mass
  have htot : μ0 Gev ≤ ENNReal.ofReal Mtot := by
    have hfin : ν (γ b) (A b) ≠ ⊤ := measure_ne_top _ _
    have h1 := prod_le_prior_mul_block (ν := ν (γ b)) (A := A b) (F := Gev) (T := T (lev b))
      (j := (j b : ℝ)) (fun q hq => (hHsF q hq.1))
    refine h1.trans (le_of_eq ?_)
    rw [hMtot, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  -- the direction of trajectories in the frame
  have hlam0 : 0 < lam := by
    have : (2:ℝ) ≤ A_R ^ q := hAR.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ A_R) hq)
    rw [hlam]; positivity
  have hAt0 : 0 < At := by linarith
  have hdir : ∀ p' ∈ Gev, 0 < lineDir M₁ p'.1 0 ∧
      (8 * At * (lam * lineDir M₁ p'.1 0))⁻¹ ≤ τw := by
    intro p' _
    rw [hM₁, lineDir_frame_zero, hτw]
    refine ⟨by positivity, ?_⟩
    have hX : 8 * At * (lam * (2 * h)⁻¹) = 4 * (At * lam) / h := by ring
    rw [hX, inv_div]
    exact div_le_div_of_nonneg_left hh0.le (by positivity)
      (mul_le_mul_of_nonneg_left hdirN (by norm_num : (0:ℝ) ≤ 4))
  -- grid strip breadth of the group events
  set δn : ℝ := (2 * h / D) * δv with hδn
  have hδn0 : 0 < δn := by positivity
  have hstrip : ∀ (m : EuclideanSpace ℝ (Fin 2)) (c₀' : ℝ),
      (fun p : Event => lineVelocity M₁ p.1) ⁻¹' {x | |inner ℝ m x - c₀'| ≤ δn} =
        {q : Ev | |inner ℝ m (WithLp.toLp 2 ![q.1.2 3, q.1.2 4] : EuclideanSpace ℝ (Fin 2)) -
          c₀' * (D / (2 * h))| ≤ δv} := by
    intro m c₀'
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hM₁, lineVelocity_frame hh0, inner_smul_right]
    set xv := inner ℝ m (WithLp.toLp 2 ![q.1.2 3, q.1.2 4] : EuclideanSpace ℝ (Fin 2))
    have hs : 0 < 2 * h / D := by positivity
    have heq : 2 * h / D * xv - c₀' = (2 * h / D) * (xv - c₀' * (D / (2 * h))) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hs, hδn]
    constructor
    · intro hle; exact le_of_mul_le_mul_left hle hs
    · intro hle; exact mul_le_mul_of_nonneg_left hle hs.le
  have hgridset : ∀ k : Fin 3 → ℤ,
      Gev ∩ (fun p : Event => normalizedBase c₁ M₁ Bv (graphPoint p.1 p.2)) ⁻¹' gridCell ℓ k =
        Hs ∩ cellIdx p Bv a ⁻¹' (S ∩ {cc | ∀ i, (cc.1 i - wi i) / (g i : ℤ) = k i}) := by
    intro k
    ext q
    have hgi : ∀ i, ⌊normalizedBase c₁ M₁ Bv (graphPoint q.1 q.2) i / ℓ⌋ =
        (cubeIdx p q i - wi i) / (g i : ℤ) := fun i => gridIdx_frame_eq hp g hg hgL z₀ wi hwi Bv q i
    simp only [Set.mem_inter_iff, Set.mem_preimage, hGevdef, gridCell, Set.mem_ofPred_eq, hgi]
    constructor
    · rintro ⟨⟨hH, hS'⟩, hk⟩; exact ⟨hH, hS', hk⟩
    · rintro ⟨hH, hS', hk⟩; exact ⟨⟨hH, hS'⟩, hk⟩
  have hb : ∀ (k : Fin 3 → ℤ) (m : EuclideanSpace ℝ (Fin 2)) (c₀' : ℝ), ‖m‖ = 1 →
      μ0 (Gev ∩ (fun p : Event => normalizedBase c₁ M₁ Bv (graphPoint p.1 p.2)) ⁻¹' gridCell ℓ k ∩
        (fun p : Event => lineVelocity M₁ p.1) ⁻¹' {x | |inner ℝ m x - c₀'| ≤ δn}) ≤
      κs * μ0 (Gev ∩ (fun p : Event => normalizedBase c₁ M₁ Bv (graphPoint p.1 p.2)) ⁻¹'
        gridCell ℓ k) := by
    intro k m c₀' hm
    rw [hgridset k, hstrip m c₀']
    have hZm : MeasurableSet {q : Ev | |inner ℝ m (WithLp.toLp 2 ![q.1.2 3, q.1.2 4] :
        EuclideanSpace ℝ (Fin 2)) - c₀' * (D / (2 * h))| ≤ δv} := by
      refine measurableSet_le ?_ measurable_const
      fun_prop
    exact measure_cells_inter_le μ0 Hs hHsm _ hZm κs (fun k' => hbreadth k' m _ hm) _
  -- no normalized velocity exceeds one
  have htail : ∀ k : Fin 3 → ℤ,
      μ0 (Gev ∩ (fun p : Event => normalizedBase c₁ M₁ Bv (graphPoint p.1 p.2)) ⁻¹' gridCell ℓ k ∩
        (fun p : Event => lineVelocity M₁ p.1) ⁻¹' {v | 1 < ‖v‖}) ≤
      0 * μ0 (Gev ∩ (fun p : Event => normalizedBase c₁ M₁ Bv (graphPoint p.1 p.2)) ⁻¹'
        gridCell ℓ k) := by
    intro k
    rw [zero_mul, nonpos_iff_eq_zero]
    refine measure_mono_null (fun q hq => ?_) measure_empty
    obtain ⟨⟨hqG, -⟩, hqv⟩ := hq
    exfalso
    have hqA := hAret (hevent q hqG).1
    obtain ⟨hv3, hv4⟩ := hvel q.1 hqA
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hqv
    rw [hM₁, lineVelocity_frame hh0, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ) < 2 * h / D)] at hqv
    have hn2 := norm_toLp_two_le hv3 hv4
    have : 2 * h / D * ‖(WithLp.toLp 2 ![q.1.2 3, q.1.2 4] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
      calc 2 * h / D * ‖(WithLp.toLp 2 ![q.1.2 3, q.1.2 4] : EuclideanSpace ℝ (Fin 2))‖
          ≤ 2 * h / D * (2 * Kv) := by gcongr
        _ = 4 * h * Kv / D := by ring
        _ ≤ 1 := by rw [div_le_one hD]; exact hDK
    exact absurd hqv (not_lt.mpr this)
  -- the discriminant coefficient bound
  set S0 := transportPolynomial z₀ M₁' B' (Rb - MvPolynomial.C c₀) with hS0
  set P0 := basePullback z₀ M₁' P with hP0
  have hS0deg : S0.totalDegree ≤ 2 := (totalDegree_transportPolynomial_le _ _ _ _).trans hR0deg
  have hA₁2 : (2:ℝ) ≤ 2 * κ := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le hmG0 hmGβ
  have hτw0 : 0 ≤ τw := by rw [hτw]; positivity
  have hcoeff : ∀ e, |(nativeBaseDiscriminant (nativeA S0) (nativeB S0)
      (nativeC S0 P0)).coeff e| ≤ A_R := by
    intro e
    set Zf : Event → Fin 3 → ℝ :=
      fun p' => WithLp.ofLp (normalizedBase c₁ M₁ Bv (graphPoint p'.1 p'.2)) with hZf
    have hZfm : Measurable Zf :=
      (PiLp.volume_preserving_ofLp (Fin 3)).measurable.comp (measurable_eventBase c₁ M₁ Bv)
    have hdomR : ∀ U : Set (Fin 3 → ℝ), MeasurableSet U →
        (μ0.restrict Gev) (Zf ⁻¹' U) ≤ ENNReal.ofReal β * volume U := by
      intro U hU
      have hU' : MeasurableSet ((WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹' U) :=
        (PiLp.volume_preserving_ofLp (Fin 3)).measurable hU
      rw [Measure.restrict_apply (hZfm hU)]
      have hset : Zf ⁻¹' U ∩ Gev = Gev ∩
          (fun p' : Event => normalizedBase c₁ M₁ Bv (graphPoint p'.1 p'.2)) ⁻¹'
            ((WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹' U) := by
        rw [Set.inter_comm]; rfl
      rw [hset]
      refine (hdom _ hU').trans ?_
      rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hU.nullMeasurableSet]
    have htrace : ∀ᵐ ω' ∂(μ0.restrict Gev), Zf ω' ∈ Icc (0 : Fin 3 → ℝ) 1 ∧ ∃ w₁ : ℝ,
        |nativeA S0 * w₁ ^ 2 + MvPolynomial.eval (Zf ω') (nativeB S0) * w₁ +
          MvPolynomial.eval (Zf ω') (nativeC S0 P0)| ≤ εf ∧
        (2 * κ)⁻¹ ≤ |2 * nativeA S0 * w₁ + MvPolynomial.eval (Zf ω') (nativeB S0)| ∧
        |2 * nativeA S0 * w₁ + MvPolynomial.eval (Zf ω') (nativeB S0)| ≤ 2 * κ := by
      refine ae_restrict_of_forall_mem hGm (fun ω' hω' => ?_)
      obtain ⟨-, -, hω't, hball, -, hline⟩ := hGev ω' hω'
      have hpgp := (hline ω'.2 (by rw [sub_self, abs_zero]; exact hτw0)).1
      have hplace' := normalizedBase_frame_mem hh0 hD y₀ Bv
        (by rw [← hblock]; exact hω't) (hplace ω' hω'.1)
      have hball4 : (pointOfCoordinates (coordinateMap c₁ M₁ Bv (graphPoint ω'.1 ω'.2))).1 ∈
          Metric.ball (0 : Base) 4 := by
        have := hball
        rw [Metric.mem_closedBall, dist_zero_right] at this
        rw [Metric.mem_ball, dist_zero_right]
        show ‖normalizedBase c₁ M₁ Bv (graphPoint ω'.1 ω'.2)‖ < 4
        linarith
      have hcert := certifiedGroupPoint_of_physical hM hc hB'B hpgp hball4
      obtain ⟨⟨-, hfitN, -, hloN, hhiN⟩, -, -, -⟩ := hcert
      set z := (pointOfCoordinates (coordinateMap c₁ M₁ Bv (graphPoint ω'.1 ω'.2))).1 with hz
      set w₁ := (pointOfCoordinates (coordinateMap c₁ M₁ Bv (graphPoint ω'.1 ω'.2))).2 with hw₁
      have hzZ : Zf ω' = fun i => z i := rfl
      refine ⟨?_, w₁, ?_, ?_, ?_⟩
      · constructor
        · intro i; exact (hplace'.1 i).1
        · intro i; exact (hplace'.1 i).2.trans (by norm_num)
      · rw [hzZ, ← native_equation S0 hS0deg P0 z w₁]; exact hfitN
      · rw [hzZ, ← native_derivative S0 hS0deg z w₁]; exact hloN
      · rw [hzZ, ← native_derivative S0 hS0deg z w₁]; exact hhiN
    have hmassR : ENNReal.ofReal mG ≤ (μ0.restrict Gev) Set.univ := by
      rw [Measure.restrict_apply_univ]; exact hmass
    exact (hdisc Event (μ0.restrict Gev) Zf (nativeA S0) (nativeB S0) (nativeC S0 P0)
      ((totalDegree_nativeB S0 hS0deg).trans (by omega))
      (totalDegree_nativeC S0 P0 hS0deg hd ((totalDegree_basePullback _ _ _).trans hPdeg))
      mG β εf (2 * κ) hmG0 hβ0 hmGβ hA₁2 hsmallA hmassR hdomR htrace e).trans hdiscA
  -- remaining facts for the exit
  have hWmax0 : 0 ≤ Wmax := by rw [hWmax]; positivity
  have hVc0 : 0 ≤ Vc := by
    rw [hVc]; have : (0:ℝ) ≤ Cx := le_trans zero_le_one hCx
    positivity
  have hb0a0 : b0 ≤ δi := δ_antitone hN (le_add_of_nonneg_right hagL)
  have hcurvN : ∀ x : Fin 4 → ℝ, |B' ^ 2 * MvPolynomial.eval x (pderiv 3 (pderiv 3 Rb))| ≤
      At / δi := by
    intro x
    exact abs_inv_sq_mul_le hB hδi0 (hcurvR x)
      (le_trans (le_mul_of_one_le_left hκ0.le (by norm_num : (1:ℝ) ≤ 2)) hAt)
  have hM'H : ∀ i k, |M₁' i k| ≤ HR := by
    intro i k
    rw [hM₁', frameMatInv, Matrix.diagonal_apply]
    split_ifs with hik
    · subst hik
      have hpos := frameScale_pos hh0 hD i
      rw [abs_of_pos hpos]
      fin_cases i
      · simpa [frameScale] using h2hHR
      · simpa [frameScale] using hDHR
      · simpa [frameScale] using hDHR
    · rw [abs_zero]; exact le_trans zero_le_one hHR
  have hB'H : |B'| ≤ HR := by rw [hB', abs_inv, abs_of_pos hB]; exact hBHR
  have hspeed' : lam * h⁻¹ * τs ≤ 1 / 2 := by rw [hh, inv_inv]; exact hspeed
  have hgood : 686 * κs + 7 * 0 < 1 := by simpa using hκs
  exact hexit Cloc J hjet A_R hAR b ag hag hag8 hroom hB hνfin c₁ z₀ M₁ M₁' B' hM hc hB'B
    (Rb - MvPolynomial.C c₀) Rb P hR0deg hRdeg hPdeg σ εf (2 * κ) Vc hσ0 hA₁2 hAR2 hsmallA
    hcoeff Gev Wmax β mG τw h⁻¹ hGm hmG0 hGev hdom hmass Mz MH A0 Z δi b0 At θ hx Vr η Av τs
    (Nk ^ Mp) HR Mtot ℓ δn 1 w' κs 0 htot hdir hℓ hδn0 hw' hb htail hgood hRN hchN hwhN hdetN
    hballN hvolN hAt hAtA0 hεf0 hb00 hb0a0 ha01 hθ hθ1 hhx hVr hVrA hWmax0 hVc0 hβ0
    (by positivity) hτs hτsw hspeed' hband hcurvN hHR hz₀HR hM'H hB'H (fun e => hRcoeff e)
    (by positivity) hZR hAZ hbZ hAv hfZ hconst hsmall2 hsmall3 hvolμ hVcr hformat hZN hcN hMN hBN
    rfl hη hηmin hbudget hfloor

end

end Submission.Obl.k4_physical_parent_potential_candidates.Broad
