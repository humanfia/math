import Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants.Convolution
import Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants.Cover

namespace Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants

open Function Set Metric Filter
open LeanEval.KnotTheory Submission.Lib.KirbyPants Submission.Lib.PantsSmoothing
open scoped Topology ContDiff NNReal unitInterval

noncomputable section

/-- Straight interpolation of two parametrizations. -/
def straightSheet (f g : RealPlane → R3) (t : unitInterval) (x : RealPlane) : R3 :=
  f x + (t : ℝ) • (g x - f x)

private theorem far_chords {F : RealPlane → R3} (hF : Continuous F) {K : Set RealPlane}
    (hK : IsCompact K) (hi : InjOn F K) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ y ∈ K, r ≤ dist x y → c ≤ dist (F x) (F y) := by
  let J := (K ×ˢ K) ∩ {p : RealPlane × RealPlane | r ≤ dist p.1 p.2}
  have cj : IsCompact J := (hK.prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  by_cases hn : J.Nonempty
  · let v (p : RealPlane × RealPlane) := dist (F p.1) (F p.2)
    obtain ⟨p,hp,hm⟩ := cj.exists_isMinOn hn
      (show Continuous v from (hF.comp continuous_fst).dist (hF.comp continuous_snd)).continuousOn
    refine ⟨v p,dist_pos.mpr (fun h => ?_),fun x hx y hy hr' => hm (a := (x,y)) ⟨⟨hx,hy⟩,hr'⟩⟩
    have e := hi hp.1.1 hp.1.2 h
    have hrr := hp.2
    change r ≤ dist p.1 p.2 at hrr
    rw [e,dist_self] at hrr
    exact hr.not_ge hrr
  · exact ⟨1,zero_lt_one,fun x hx y hy hxy => (hn ⟨(x,y),⟨hx,hy⟩,hxy⟩).elim⟩

/-- A single smooth sheet and its straight interpolation have a uniform lower
chord bound and a positive separation from the obstacle. -/
theorem approximate_sheet {K : Set RealPlane} {D : Set R3} {f : RealPlane → R3}
    (hK : IsCompact K) (hKne : K.Nonempty) (hD : IsClosed D)
    (hi : InjOn f K) (hdis : Disjoint (f '' K) D) (hreg : ∀ p ∈ K, RegularSecantsAt f p) :
    ∃ (g : RealPlane → R3) (l : ℝ≥0) (B m gap : ℝ), ContDiff ℝ ∞ g ∧
      (∀ p ∈ K, Injective (fderiv ℝ g p)) ∧ LipschitzOnWith l (g-f) K ∧
      (∀ x ∈ K, ‖g x - f x‖ ≤ B) ∧ 0 < m ∧ 0 < gap ∧
      ∀ t : unitInterval,
        (∀ x ∈ K, ∀ y ∈ K, m * dist x y ≤ dist (straightSheet f g t x) (straightSheet f g t y)) ∧
        ∀ x ∈ K, ∀ z ∈ D, gap ≤ dist (straightSheet f g t x) z := by
  obtain ⟨F,k,r,m,hF,he,hr,hm,hs⟩ := compact_secants hK hKne hreg
  have hiF : InjOn F K := fun x hx y hy h => hi hx hy ((he hx).symm.trans (h.trans (he hy)))
  obtain ⟨c,hc,hfar⟩ := far_chords hF.continuous hK hiF (show 0 < r/2 by positivity)
  have clear : Disjoint (F '' K) D := he.image_eq ▸ hdis
  obtain ⟨gap,hgap,hgap'⟩ := exists_pos_forall_lt_edist (hK.image hF.continuous) hD clear
  have sep {x z} (hx : x ∈ K) (hz : z ∈ D) : (gap : ℝ) ≤ dist (F x) z := by
    have h := hgap' _ (mem_image_of_mem _ hx) _ hz
    rw [edist_nndist] at h
    exact_mod_cast h.le
  let ε := min (c/4) ((gap:ℝ)/2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let δ := min (r/4) (ε/((k:ℝ)+1))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
  let b : ContDiffBump (0 : RealPlane) :=
    { rIn := δ/2, rOut := δ, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let g := smoothSheet F b
  have hg : ContDiff ℝ ∞ g := smoothSheet_smooth hF.continuous b
  have close (x : RealPlane) : dist (g x) (F x) ≤ ε := by
    have h : (k:ℝ)*δ ≤ ((k:ℝ)+1)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    exact (smoothSheet_close hF b x).trans (h.trans (by
      rw [mul_comm,← le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)]
      exact min_le_right ..))
  have move (t : unitInterval) (x : RealPlane) : dist (straightSheet F g t x) (F x) ≤ ε := by
    simpa only [straightSheet,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg t.2.1] using (show (t:ℝ)*‖g x-F x‖ ≤ ε from
      (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (by simpa [dist_eq_norm] using close x))
  have near (p) (hp : p ∈ K) (y) (hy : y ∈ ball p (r/2)) (t : unitInterval) :
      m * ‖y-p‖ ≤ ‖straightSheet F g t y - straightSheet F g t p‖ := by
    obtain ⟨A,B,hbound,hch⟩ := hs p hp
    apply hbound
    have hfch := hch p (mem_ball_self hr) y (ball_subset_ball (by linarith) hy)
    have hgch : g y-g p ∈ segment ℝ (A (y-p)) (B (y-p)) := by
      apply smoothSheet_secant hF.continuous
      intro z hz
      have hz' : ‖z‖ < r/4 := (by simpa only [mem_ball,dist_zero_right] using hz : ‖z‖ < δ).trans_le (min_le_left ..)
      have d (x : RealPlane) : dist (x-z) x = ‖z‖ := by rw [dist_eq_norm]; simp
      have hpz : p-z ∈ ball p r := by rw [mem_ball,d]; linarith
      have hyz : y-z ∈ ball p r := by
        apply lt_of_le_of_lt (dist_triangle (y-z) y p)
        rw [d]
        linarith [mem_ball.mp hy]
      simpa only [sub_sub_sub_cancel_right] using hch _ hpz _ hyz
    have eq : straightSheet F g t y - straightSheet F g t p =
        (1-(t:ℝ)) • (F y-F p) + (t:ℝ) • (g y-g p) := by unfold straightSheet; module
    rw [eq]
    exact (convex_segment ..) hfch hgch (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel ..)
  have reg (p) (hp : p ∈ K) : Injective (fderiv ℝ g p) := by
    apply injective_derivative_of_chords (hg.differentiable (by simp) p) hm
    filter_upwards [ball_mem_nhds p (half_pos hr)] with y hy
    simpa [straightSheet] using near p hp y hy 1
  obtain ⟨N,hN⟩ := hK.isBounded.exists_norm_le
  have hN₀ : 0 ≤ N := hKne.elim fun x hx => (norm_nonneg x).trans (hN x hx)
  let a := c/(2*(2*N+1))
  have ha : 0 < a := div_pos hc (by positivity)
  have diam (x) (hx : x ∈ K) (y) (hy : y ∈ K) : dist x y ≤ 2*N+1 := by
    rw [dist_eq_norm]
    linarith [norm_sub_le x y,hN x hx,hN y hy]
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by decide)
  obtain ⟨L,hL⟩ := (hg₁.locallyLipschitz.locallyLipschitzOn
    (s := K)).exists_lipschitzOnWith_of_compact hK
  have lip : LipschitzOnWith (L+k) (g-f) K := by
    intro x hx y hy
    simpa only [Pi.sub_apply, he hx, he hy] using (hL.sub hF.lipschitzOnWith) hx hy
  refine ⟨g,L+k,ε,min m a,(gap:ℝ)/2,hg,reg,lip,fun x hx => ?_,lt_min hm ha,by positivity,?_⟩
  · simpa only [dist_eq_norm,he hx] using close x
  intro t
  have H {x} (hx : x ∈ K) : straightSheet f g t x = straightSheet F g t x := by
    simp only [straightSheet,he hx]
  constructor
  · intro x hx y hy
    rw [H hx,H hy]
    by_cases hxy : dist x y < r/2
    · apply (mul_le_mul_of_nonneg_right (min_le_left m a) dist_nonneg).trans
      simpa only [dist_eq_norm] using near y hy x (mem_ball.mpr hxy) t
    · apply (mul_le_mul_of_nonneg_right (min_le_right m a) dist_nonneg).trans
      have hlow := hfar x hx y hy (le_of_not_gt hxy)
      have hdist := dist_triangle4 (F x) (straightSheet F g t x) (straightSheet F g t y) (F y)
      rw [dist_comm (F x) (straightSheet F g t x)] at hdist
      have bound : a*(2*N+1) = c/2 := by dsimp [a]; field_simp
      have eq := (mul_le_mul_of_nonneg_left (diam x hx y hy) ha.le).trans_eq bound
      have ec : ε ≤ c/4 := min_le_left ..
      linarith only [eq,hlow,hdist,move t x,move t y,ec]
  · intro x hx z hz
    rw [H hx]
    have h := dist_triangle (F x) (straightSheet F g t x) z
    rw [dist_comm (F x) (straightSheet F g t x)] at h
    have ec : ε ≤ (gap:ℝ)/2 := min_le_right ..
    linarith only [h,sep hx hz,move t x,ec]

end
end Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants
