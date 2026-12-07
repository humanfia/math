import Submission.Obl.SphereFlow__Ricci__glue_classical_restart.Coordinates

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Ricci__glue_classical_restart

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LocAlg

section Algebra
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {N : ℕ} {U : Set X} {G : Fin N → Fin N → X → ℝ}

lemma D_PLoc (hU : UniqueDiffOn ℝ U) (v : X)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) U)
    (hdet : ∀ p ∈ U, (Matrix.of fun i j => G i j p).det ≠ 0) (i j : Fin N) :
    D hU v (PLoc hG hdet i j) =
      -∑ k, ∑ l, PLoc hG hdet i k * D hU v (gLoc hG k l) * PLoc hG hdet l j := by
  apply derivation_inverse (D hU v) (gLoc hG) (PLoc hG hdet)
  · funext i j
    exact gLoc_mul_PLoc hG hdet i j
  · funext i j
    exact PLoc_mul_gLoc hG hdet i j

end Algebra

section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- A metric family formed by joining two closed slabs. -/
noncomputable def joinMetric (t : ℝ)
    (g h : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) :=
  fun s => if s ≤ t then g s else h s

lemma joined_coeff_smooth {a t z : ℝ} (hat : a < t) (htz : t < z)
    (g h : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Smooth g (Icc a t)) (hh : Smooth h (Icc t z))
    (heg : Evolves g (Ioo a t)) (heh : Evolves h (Ioo t z)) (heq : g t = h t)
    {N : ℕ} (b : Module.Basis (Fin N) ℝ E) (x : M) (i j : Fin N) :
    ContDiffOn ℝ ∞ (gco b (joinMetric t g h) x i j)
      (Icc a z ×ˢ (extChartAt I x).target) := by
  let V := (extChartAt I x).target
  have hV : IsOpen V := isOpen_target x
  have hGL : ∀ i j, ContDiffOn ℝ ∞ (gco b g x i j) (Icc a t ×ˢ V) :=
    fun i j => coordMetric_contDiffOn g _ hg x (b i) (b j)
  have hGR : ∀ i j, ContDiffOn ℝ ∞ (gco b h x i j) (Icc t z ×ˢ V) :=
    fun i j => coordMetric_contDiffOn h _ hh x (b i) (b j)
  have hdetL : ∀ p ∈ Icc a t ×ˢ V, (Matrix.of fun i j => gco b g x i j p).det ≠ 0 :=
    fun p hp => det_ne_zero_of_mem b g x hp.2
  have hdetR : ∀ p ∈ Icc t z ×ˢ V, (Matrix.of fun i j => gco b h x i j p).det ≠ 0 :=
    fun p hp => det_ne_zero_of_mem b h x hp.2
  let hL := (uniqueDiffOn_Icc hat).prod hV.uniqueDiffOn
  let hR := (uniqueDiffOn_Icc htz).prod hV.uniqueDiffOn
  let δL := D hL ((1 : ℝ), (0 : E))
  let δR := D hR ((1 : ℝ), (0 : E))
  let εL := evalSlice (V := V) (right_mem_Icc.mpr hat.le)
  let εR := evalSlice (V := V) (left_mem_Icc.mpr htz.le)
  have h0 : ∀ i j y, gco b g x i j (t, y) = gco b h x i j (t, y) := by
    intro i j y
    simp only [gco, coordMetric, heq]
  have hg0 : ∀ i j, εL (gLoc hGL i j) = εR (gLoc hGR i j) := by
    intro i j
    funext y
    exact h0 i j y
  have hp0 : ∀ i j, εL (PLoc hGL hdetL i j) = εR (PLoc hGR hdetR i j) := by
    intro i j
    funext y
    change (Matrix.of fun i j => gco b g x i j (t, y))⁻¹ i j =
      (Matrix.of fun i j => gco b h x i j (t, y))⁻¹ i j
    simp_rw [h0]
  have hD : ∀ n k f q, Jets δL δR εL εR n f q →
      Jets δL δR εL εR n (D hL (0, b k) f) (D hR (0, b k) q) := by
    intro n k f q hj
    exact Jets.space (D hL (0, b k)) (D hR (0, b k)) (dU V (b k))
      (fun f => D_comm hL (slab_regular hat hV) _ _ f)
      (fun q => D_comm hR (slab_regular htz hV) _ _ q)
      (evalSlice_space (uniqueDiffOn_Icc hat) hV _ (b k))
      (evalSlice_space (uniqueDiffOn_Icc htz) hV _ (b k)) hj
  have hj := ricci_all_jets hD hg0 hp0
    (coeff_evolution b g hat hg heg x hGL hdetL)
    (coeff_evolution b h htz hh heh x hGR hdetR)
    (D_PLoc hL (1, 0) hGL hdetL) (D_PLoc hR (1, 0) hGR hdetR)
  have hs := contDiffOn_paste_of_time_jets hat htz hV (gLoc hGL i j) (gLoc hGR i j)
    (fun n => (hj n).1 i j)
  apply hs.congr
  intro p hp
  by_cases hpt : p.1 ≤ t
  · have hpL : p ∈ Icc a t ×ˢ V := ⟨⟨hp.1.1, hpt⟩, hp.2⟩
    simp [gco, coordMetric, joinMetric, paste, hpt, extU, hpL, gLoc, resU_apply]
  · have hpR : p ∈ Icc t z ×ˢ V := ⟨⟨le_of_not_ge hpt, hp.1.2⟩, hp.2⟩
    simp [gco, coordMetric, joinMetric, paste, hpt, extU, hpR, gLoc, resU_apply]

/-- Classical interior evolution forces the matching jets needed to paste the metrics. -/
lemma smooth_joinMetric {a t z : ℝ} (hat : a < t) (htz : t < z)
    (g h : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Smooth g (Icc a t)) (hh : Smooth h (Icc t z))
    (heg : Evolves g (Ioo a t)) (heh : Evolves h (Ioo t z)) (heq : g t = h t) :
    Smooth (joinMetric t g h) (Icc a z) := by
  apply smooth_of_coeff (Module.finBasis ℝ E)
  exact fun x i j => joined_coeff_smooth hat htz g h hg hh heg heh heq _ x i j

end Metric
end Submission.Obl.SphereFlow__Ricci__glue_classical_restart
