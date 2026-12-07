import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedEnergy

/-! # Independence of the grading from its spectral-window certificate -/

namespace Submission.Obl.Weinstein__genericGradedActionBranches

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__framedPrimitivePairing
open Set
open scoped ContDiff Manifold

private theorem sum_steps {n : ℕ} (f : Fin (n+1) → ℤ) :
    ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  omega

/-- On the overlap of two subintervals, the rank increment is the same for either cut.
Projecting each pair of endpoints onto the other interval also handles disjoint intervals. -/
private theorem restricted_steps {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f g : ℝ → ℤ)
    (h : ∀ u v, u ≤ v → u ∈ Icc a b → v ∈ Icc a b → u ∈ Icc c d → v ∈ Icc c d →
      f v - f u = g v - g u) :
    f (max a (min b d)) - f (max a (min b c)) =
      g (max c (min d b)) - g (max c (min d a)) := by
  by_cases hbc : b < c
  · simp [min_eq_left (hbc.le.trans hcd), min_eq_left hbc.le, min_eq_right (hab.trans_lt hbc |>.le.trans hcd),
      max_eq_left (hab.trans hbc.le), min_eq_right (hbc.le.trans hcd), max_eq_left hbc.le]
  by_cases hda : d < a
  · simp [min_eq_right (hda.le.trans hab), min_eq_right (hcd.trans <| hda.le.trans hab),
      max_eq_left hda.le, max_eq_left (hcd.trans hda.le),
      min_eq_left (hda.le.trans hab), min_eq_left hda.le]
  have hbc' : c ≤ b := le_of_not_gt hbc
  have hda' : a ≤ d := le_of_not_gt hda
  have hu : max a c ≤ min b d := le_min (max_le hab hbc') (max_le hda' hcd)
  have he := h (max a c) (min b d) hu ⟨le_max_left .., hu.trans (min_le_left ..)⟩
    ⟨(le_max_left ..).trans hu, min_le_left ..⟩ ⟨le_max_right .., hu.trans (min_le_right ..)⟩
    ⟨(le_max_right ..).trans hu, min_le_right ..⟩
  simpa only [min_eq_right hbc', min_eq_right hda', max_eq_right (le_min hab hda'),
    max_eq_right (le_min hcd hbc'), max_eq_right (le_min hbc' hcd), max_comm c a, min_comm d b] using he

private theorem refined_step_sum {N K : ℕ}
    (s : Fin (N+1) → ℝ) (t : Fin (K+1) → ℝ)
    (hs : Monotone s) (ht : Monotone t) (h0 : s 0 = t 0)
    (h1 : s (Fin.last N) = t (Fin.last K)) (R : Fin N → ℝ → ℤ) (Q : Fin K → ℝ → ℤ)
    (hc : ∀ i j u v, u ≤ v →
      u ∈ Icc (s i.castSucc) (s i.succ) → v ∈ Icc (s i.castSucc) (s i.succ) →
      u ∈ Icc (t j.castSucc) (t j.succ) → v ∈ Icc (t j.castSucc) (t j.succ) →
      R i v - R i u = Q j v - Q j u) :
    ∑ i, (R i (s i.succ) - R i (s i.castSucc)) = ∑ j, (Q j (t j.succ) - Q j (t j.castSucc)) := by
  let cut {n k : ℕ} (a : Fin (n+1) → ℝ) (b : Fin (k+1) → ℝ) (i : Fin n) (j : Fin (k+1)) :=
    max (a i.castSucc) (min (a i.succ) (b j))
  have split {n k : ℕ} (a : Fin (n+1) → ℝ) (b : Fin (k+1) → ℝ)
      (ha : Monotone a) (hz : a 0 = b 0) (hl : a (Fin.last n) = b (Fin.last k))
      (i : Fin n) (f : ℝ → ℤ) :
      ∑ j : Fin k, (f (cut a b i j.succ) - f (cut a b i j.castSucc)) =
        f (a i.succ) - f (a i.castSucc) := by
    rw [sum_steps (fun j => f (cut a b i j))]
    simp only [cut, ← hz, ← hl, min_eq_right (ha (Fin.zero_le _)),
      min_eq_left (ha (Fin.le_last _)), max_eq_left (ha (Fin.zero_le _)),
      max_eq_right (ha (Fin.castSucc_le_succ i))]
  calc
    _ = ∑ i, ∑ j, (R i (cut s t i j.succ) - R i (cut s t i j.castSucc)) :=
      Finset.sum_congr rfl fun i _ => (split s t hs h0 h1 i _).symm
    _ = ∑ i, ∑ j, (Q j (cut t s j i.succ) - Q j (cut t s j i.castSucc)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        restricted_steps (hs (Fin.castSucc_le_succ _)) (ht (Fin.castSucc_le_succ _))
          (R i) (Q j) (hc i j)
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => split t s ht h0.symm h1.symm j _

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Every smooth configuration has at most one certified straight-path grading. -/
theorem grading_unique {r : ℝ} {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    {d e : ℤ} (hd : HasGrading g r u d) (he : HasGrading g r u e) : d = e := by
  obtain ⟨n, s, w, hs0, hs1, hs, hw, rfl⟩ := hd
  obtain ⟨k, t, z, ht0, ht1, ht, hz, rfl⟩ := he
  have hc : Continuous (fun p : (ℝ × ℝ) × M => g.frame.components u.potential p.2) :=
    (continuous_pi fun j => continuous_frame_component g u.potential j).comp continuous_snd
  have hh := (Submission.Weinstein.hessianSpectralWindows E H I M a c g r
    (fun _ => u) Prod.fst (fun _ => hu) hc (hu.continuous.comp continuous_snd) continuous_fst).2
  apply refined_step_sum s t hs ht (hs0.trans ht0.symm) (hs1.trans ht1.symm)
    (fun i x => (windowRank g r u x (w i) : ℤ)) (fun j x => (windowRank g r u x (z j) : ℤ))
  intro i j x y hxy hx hy hx' hy'
  have h := hh (fun s => (s, 0)) x y (w i) (z j) (continuous_id.prodMk continuous_const)
    hxy (hw i).1 (hz j).1 (fun b hb =>
      ⟨((hw i).2 b ⟨hx.1.trans hb.1, hb.2.trans hy.2⟩).1,
       ((hz j).2 b ⟨hx'.1.trans hb.1, hb.2.trans hy'.2⟩).1⟩)
  dsimp only at h
  omega

end Submission.Obl.Weinstein__genericGradedActionBranches
