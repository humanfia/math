import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Lib.FloerChainAlgebra
import Submission.Lib.FramedRampEstimate
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__rationalFloerSpectralLevels.CriticalSpectrum
import Submission.Obl.Weinstein__rationalFloerSpectralLevels.RationalLimit
import Submission.Obl.Weinstein__rationalFloerSpectralLevels.ReducibleMargin

set_option linter.unusedVariables false

/-! The rational limit from finite-sample continuation. Adapted from the o028
split by x0061/x0106, commit e62667c. -/

open Submission.Lib.FloerMinmax Submission.Lib.FramedFloerTransport
open Filter Set
open scoped Topology

namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

/-- A bound for the ramp gains bounds the increase of the largest action on a support. -/
theorem continuesTo_of_ramp_gains {P Q : FilteredClass ℝ} {gains : Set ℝ} {δ τ : ℝ}
    (hδ : 0 < δ) (hτ : τ ≤ δ / 2) (hbound : ∀ v ∈ gains, v ≤ δ / 2)
    (hmap : ∀ z : P.supports, ∃ w : Q.supports, ∀ y ∈ w.val, ∃ x ∈ z.val,
      ∃ v ∈ insert 0 gains, Q.action y ≤ P.action x + v + τ) :
    P.ContinuesTo Q δ := by
  intro z
  obtain ⟨w, hw⟩ := hmap z
  refine ⟨w, Finset.sup'_le _ _ ?_⟩
  intro y hy
  obtain ⟨x, hx, v, hv, hgain⟩ := hw y hy
  have hle : v ≤ δ / 2 := hv.elim (fun h => h ▸ (half_pos hδ).le) (hbound v)
  have hsource : P.action x ≤ P.level z := Finset.le_sup' P.action hx
  linarith


open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FloerChainAlgebra
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Continuation of the occupied degrees of one reference complex on each
finite sample of regular rational parameters, with arbitrary positive tolerance. -/
def HasFiniteTransport : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ h : OneForm I (M := M), g.frame.Small h ε →
  ∀ e : ℤ, (e = 1 ∨ e = -1) →
    (∀ A : ℤ, ∃ R : ℝ, 1 ≤ R ∧ ∀ r > R, ReducibleMargin g h r e A) →
    ∃ (b : ℕ) (cupForm : ⋀[ℚ]^3 (Fin b → ℚ)) (shift ceiling : ℤ),
      ∀ k : ℤ, k < ceiling →
        (∃ z : (i : ℕ) → ⋀[ℚ]^i (Fin b → ℚ), CupComplex.Homogeneous k z ∧
          CupComplex.differential (CupComplex.tripleCup cupForm) z = 0 ∧
          ∀ w, CupComplex.differential (CupComplex.tripleCup cupForm) w ≠ z) →
        ∃ B : ℕ, ∀ F : Finset ℚ, (∀ q ∈ F, 1 < (q : ℝ) ∧
          ReducibleMargin g h q e (e * (shift - e * k) + B) ∧
          IsCompact (criticalValues g h q (shift - e * k)) ∧
          ∀ w, Solves g h q w → w.spinor ≠ 0 → inGap g q w 1 0) →
          ∀ τ : ℝ, 0 < τ → ∃ C : ℚ → FilteredClass ℝ,
            (∀ q ∈ F, ∀ z : (C q).supports, ∀ x ∈ z.val, (C q).action x ∈
              Metric.thickening τ (criticalValues g h q (shift - e * k))) ∧
            ∀ p ∈ F, ∀ q ∈ F, ∀ z : (C p).supports, ∃ w : (C q).supports,
              ∀ y ∈ w.val, ∃ x ∈ z.val, ∃ v ∈ insert (0 : ℝ) (rampGains g h p q),
                (C q).action y ≤ (C p).action x + v + τ

theorem rational_levels_from_transport (transport : HasFiniteTransport g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : OneForm I (M := M), g.frame.Small h ε →
      (∀ (q : ℚ) w, 1 < (q : ℝ) → Solves g h q w → w.spinor ≠ 0 → inGap g q w 1 0) →
      ∀ N : ℕ, ∃ (d : ℤ) (T : ℝ) (m : ℚ → ℝ), (N : ℤ) < |d| ∧
        (∀ q : ℚ, T < (q : ℝ) → ∃ w, Solves g h q w ∧ w.spinor ≠ 0 ∧
          (∀ j, HasGrading g q w j → j = d) ∧ m q = (charge g h w - q * energy g 0 w) / 2) ∧
        ∀ r > T, ∀ η : ℝ, 0 < η → ∃ U ∈ 𝓝 r, ∀ p q : ℚ, (p : ℝ) ∈ U → (q : ℝ) ∈ U →
          |m p - m q| < η := by
  classical
  let : MeasureTheory.IsFiniteMeasure g.vol :=
    Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  obtain ⟨ε, hε, tower⟩ := transport
  refine ⟨ε, hε, ?_⟩
  intro h hsmall hregular N
  obtain ⟨e, he, escape⟩ := exists_reducible_margin g h
  obtain ⟨b, cupForm, shift, ceiling, transfer⟩ := tower h hsmall e he escape
  obtain ⟨k, hk, hclass⟩ := Submission.Lib.FloerChainAlgebra.CupComplex.tripleCup_unbounded_below
    cupForm 0 (min ceiling (-(N : ℤ) - |shift|))
  rw [add_zero] at hk
  obtain ⟨B, finiteTransport⟩ := transfer k (hk.trans_le (min_le_left ..)) hclass
  let d := shift - e * k
  have hfar := hk.trans_le (min_le_right ..)
  have hd : (N : ℤ) < |d| := by
    rcases he with hsign | hsign
    · apply lt_of_lt_of_le ?_ (le_abs_self d)
      dsimp only [d]
      rw [hsign, one_mul]
      linarith [neg_abs_le shift]
    · apply lt_of_lt_of_le ?_ (neg_le_abs d)
      dsimp only [d]
      rw [hsign, neg_one_mul]
      linarith [le_abs_self shift]
  obtain ⟨R, hR, margin⟩ := escape (e * d + B)
  obtain ⟨S, hcompactTail⟩ := compact_spectrum_on_tail g h d
  let T := max R S
  have hT : 1 ≤ T := hR.trans (le_max_left _ _)
  have hmargin (r : ℝ) (hr : T < r) := margin r ((le_max_left R S).trans_lt hr)
  have hcompactAt (q : ℚ) (hq : T < (q : ℝ)) : IsCompact (criticalValues g h (q : ℝ) d) :=
    hcompactTail q ((le_max_right R S).trans_lt hq) (fun u => hregular q u (hT.trans_lt hq))

  let sample (F : Finset ℚ) : Finset ℚ := F.filter fun q : ℚ => T < (q : ℝ)
  let L := (atTop : Filter (Finset ℚ)) ×ˢ (atBot : Filter (Ioi (0 : ℝ)))
  have hdata (i : Finset ℚ × Ioi (0 : ℝ)) := finiteTransport (sample i.1) (by
    intro q hq
    have htail := (Finset.mem_filter.mp hq).2
    exact ⟨hT.trans_lt htail, hmargin q htail, hcompactAt q htail,
      fun u => hregular q u (hT.trans_lt htail)⟩) i.2.val i.2.property
  choose C hspec hmap using hdata
  have hmember (q : RatTail T) : ∀ᶠ F : Finset ℚ in atTop, q.val ∈ sample F := by
    filter_upwards [eventually_ge_atTop ({q.val} : Finset ℚ)] with F hF
    exact Finset.mem_filter.mpr ⟨hF (Finset.mem_singleton_self _), q.property⟩
  have hmem (q : RatTail T) : ∀ᶠ i in L, q.val ∈ sample i.1 := (hmember q).prod_inl _
  have htol (s : ℝ) (hs : 0 < s) : ∀ᶠ i in L, i.2.val ≤ s :=
    (eventually_le_atBot (⟨s,hs⟩ : Ioi (0 : ℝ))).prod_inr _

  let K (q : RatTail T) := criticalValues g h (q.val : ℝ) d
  have hcompact (q : RatTail T) : IsCompact (K q) := hcompactAt q.val q.property
  have hcrit (q : RatTail T) : K q ⊆ CriticalValues g h d q.val := by
    rintro _ ⟨u, hu, hj, rfl⟩
    exact ⟨u, hu.1, hu.2, hj, rfl⟩
  obtain ⟨m, hm, hosc⟩ := rational_levels_of_approximation L
    g h d (fun i (q : RatTail T) => C i q.val) K hcompact hcrit (by
      intro q U hU
      obtain ⟨s, hs, hsub⟩ := (Metric.hasBasis_nhdsSet_thickening (hcompact q)).mem_iff.mp hU
      filter_upwards [hmem q, htol s hs] with i hq hi
      exact fun z x hx => hsub (Metric.thickening_mono hi (K q) (hspec i q.val hq z x hx))) (by
      intro r hr δ hδ
      obtain ⟨rad, hrad, hgain⟩ :=
        Submission.Lib.FramedRampEstimate.ramp_gains_near g h r (δ / 2) (half_pos hδ)
      refine ⟨Metric.ball r rad, Metric.ball_mem_nhds r hrad, ?_⟩
      intro p q hp hq
      have hp' : |(p.val : ℝ) - r| < rad := by simpa only [Metric.mem_ball, Real.dist_eq] using hp
      have hq' : |(q.val : ℝ) - r| < rad := by simpa only [Metric.mem_ball, Real.dist_eq] using hq
      filter_upwards [hmem p, hmem q, htol (δ / 2) (half_pos hδ)] with i hpF hqF hi
      exact continuesTo_of_ramp_gains hδ hi (fun v hv => (hgain p.val q.val hp' hq' v hv).le)
        (hmap i p.val hpF q.val hqF))
  exact ⟨d, T, m, hd, hm, hosc⟩

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
