import Submission.Obl.Clifford__gaussianProfile.Bend

/-! # From bounded slopes and residual to curvature estimates -/
open Filter Set Metric CliffordGaussianReturn
open scoped Topology ContDiff
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordJets
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity

open Curvature

structure Control (i : X) (R B C N : ℝ) (u : Field X) : Prop where
  first : ∀ p ∈ box X R, ‖fderiv ℝ u p‖ ≤ B
  slope : ∀ p ∈ box X R, power (graph i u p) p.1 ≤ C-1
  error : ∀ p ∈ box X R, |minimal (graph i u p) p.1| ≤ N

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {q : Model X T} {t : T} {u : Field X} {i : X}
    {R B C N M a L ε : ℝ} {o : Point}

theorem into (ho : o ∈ box X R) (ha : 0 < a) (hl : a ≤ 1)
    (hs : a ≤ R-‖o‖) : MapsTo (shrink o a) (box X 1) (box X R) := by
  intro p hp
  refine mem_box.mpr ⟨add_nonneg (mem_box.mp ho).1 (mul_nonneg (sq_nonneg _) hp.2.1),?_⟩
  linarith [norm_le_norm_sub_add (shrink o a p) o,shrink_small ha hl o hp]

theorem error_zoom (hc : Control i R B C N u) (hu : ContDiff ℝ ∞ u) (ha : 0 < a)
    (hh : MapsTo (shrink o a) (box X 1) (box X R))
    (hε : 0 < ε) (hN : N ≤ L * ε) (hl : L * a ≤ 1) (y : X) (hy : y ∈ closedBall 0 1) :
    |minimal (graph i (zoom o a u) 0) y| ≤ ε := by
  change |minimal (graph i (zoom o a u) (y,0)) (y,(0:ℝ)).1| ≤ ε
  rw [zoom_minimal hu ha,abs_mul,abs_of_pos ha]
  refine (mul_le_mul_of_nonneg_left ((hc.error _ (hh
    (show (y,(0:ℝ)) ∈ box X 1 from ⟨hy,le_rfl,zero_le_one⟩))).trans hN) ha.le).trans ?_
  rw [← mul_assoc,mul_comm a]
  exact mul_le_of_le_one_left hε.le hl

theorem zoom_upper (hu : ContDiff ℝ ∞ u) (ha : 0 < a)
    (hh : Controls i C R M u)
    (hC : ∀ p ∈ box X R, power (graph i u p) p.1 ≤ C-1)
    (p : Point) (hp : shrink o a p ∈ box X R)
    (hpos : 0 < R - ‖shrink o a p‖) (he' : M * a ≤ L * (R - ‖shrink o a p‖)) (w : X) :
    bend i (zoom o a u) p w ≤ L * weightDir i C (zoom o a u) p w := by
  rw [zoom_bend hu ha,zoom_weight hu ha]
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = ((R - ‖shrink o a p‖) * bend i u (shrink o a p) w) * a := by ring
    _ ≤ M * weightDir i C u (shrink o a p) w * a :=
      mul_le_mul_of_nonneg_right (hh _ hp w) ha.le
    _ = M * a * weightDir i C u (shrink o a p) w := by ring
    _ ≤ _ := by
      rw [mul_right_comm L]
      exact mul_le_mul_of_nonneg_right he' (w_nonneg (hC _ hp) w)

theorem compare (q : Model X T) (hB : 0 ≤ B) (i : X) (C N : ℝ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ R, R ≤ 1 → ∀ t u, Solves q R t u → Control i R B C N u →
      ∀ M : ℝ, 1 ≤ M → Controls i C R M u → ∀ p ∈ box X R, score R u p ≤ A*M := by
  obtain ⟨ε,hε,h⟩ := obstruction (q.scaled B) i C 2 (Or.inl rfl)
  let A := max 2 (max 2 N / ε)
  have hA : 2 ≤ A := le_max_left ..
  have he : max 2 N ≤ A * ε := (div_le_iff₀ hε).mp (le_max_right ..)
  refine ⟨A,hA,fun R hR t u hs hc M hM hm p hp => ?_⟩
  have hAM := le_mul_of_one_le_right (show 0 ≤ A by linarith) hM
  by_contra! hl
  obtain ⟨o,a,hp'⟩ := select_peak (hA.trans hAM) (by linarith) hs.sm hp hl
  have ha := hp'.pos
  have had : A * M * a < R-‖o‖ := hp'.small
  have hma : A * a ≤ 1 :=
    (mul_le_mul_of_nonneg_right hAM ha.le).trans (by linarith [norm_nonneg o])
  have hx := hs.zoomed ha hp'.le hc.first hB hp'.inside hp'.maps
  refine h _ _ hx hp'.upper
    (error_zoom hc hs.sm ha hp'.maps hε ((le_max_right ..).trans he) hma) ?_
    (fun _ => hp'.norm) (by norm_num)
  intro y hy w
  rw [zero_add]
  let z : Point := (y,0)
  have hz : z ∈ box X 1 := ⟨hy,le_rfl,zero_le_one⟩
  have hd : 0 < R - ‖shrink o a z‖ ∧ M*a ≤ ε*(R - ‖shrink o a z‖) := by
    have h₂ : A * M * a ≤ 2*(R - ‖shrink o a z‖) := by
      have h₃ := mul_le_mul_of_nonneg_right (hA.trans hAM) ha.le
      linarith [norm_le_norm_sub_add (shrink o a z) o, shrink_small ha hp'.le o hz]
    have hp : 0 < M*a := mul_pos (by linarith) ha
    refine ⟨by linarith [mul_pos (show 0 < A by linarith) hp],?_⟩
    linarith only [mul_le_mul_of_nonneg_left h₂ hε.le,
      mul_le_mul_of_nonneg_right ((le_max_left ..).trans he) hp.le]
  exact zoom_upper hs.sm ha hm hc.slope z (hp'.maps hz) hd.1 hd.2 w

theorem growth (q : Model X T) (hB : 0 ≤ B) (i : X) (C N : ℝ) :
    ∃ L : ℝ, ∀ R, 0 < R → R ≤ 1 → ∀ t u, Solves q R t u → Control i R B C N u →
      ∀ p ∈ box X R, score R u p ≤ L := by
  obtain ⟨A,hA,hcmp⟩ := compare q hB i C N
  obtain ⟨ε,hε,h⟩ := obstruction (q.scaled B) i C (2*A) (Or.inr rfl)
  let L := max 2 (1 + max 1 N / ε)
  have hl : 2 ≤ L := le_max_left ..
  refine ⟨A * L,fun R hR hr t u hs hc => ?_⟩
  obtain ⟨M,hM,o,ho,w,hw,hm⟩ := best hs.sm hR hc.slope
  suffices M ≤ L from hcmp R hr t u hs hc L (by linarith) (fun p hp v =>
    (hM p hp v).trans (mul_le_mul_of_nonneg_right this (w_nonneg (hc.slope p hp) v)))
  by_contra! hgt
  have hm' : 1 ≤ M := by linarith
  have hm₁ : 0 < M := by linarith
  have hv : 0 < weightDir i C u o w := weight_pos (hc.slope o ho)
    (fun he => by simp [he] at hw)
  have hd : 0 < R-‖o‖ := by
    refine lt_of_le_of_ne (sub_nonneg.mpr (mem_box.mp ho).2) fun he => ?_
    rw [← he,zero_mul] at hm
    exact (mul_pos hm₁ hv).ne' hm
  let a := (R-‖o‖)/M
  have ha : 0 < a := div_pos hd hm₁
  have had : M*a = R-‖o‖ := mul_div_cancel₀ _ hm₁.ne'
  have h₂ : 2*a ≤ M*a := mul_le_mul_of_nonneg_right (by linarith) ha.le
  have hma : M*a ≤ 1 := by linarith [norm_nonneg o]
  have hh := into ho ha (by linarith) (by linarith)
  have he : max 1 N ≤ (M-1)*ε := (div_le_iff₀ hε).mp
    (by linarith [show 1 + max 1 N / ε ≤ L from le_max_right ..])
  have hz (p) (hp : p ∈ box X 1) :
      a ≤ R - ‖shrink o a p‖ ∧ M*a ≤ R - ‖shrink o a p‖ + a := by
    constructor <;> linarith [norm_le_norm_sub_add (shrink o a p) o,
      shrink_small ha (by linarith : a ≤ 1) o hp]
  have hx := hs.zoomed ha (by linarith) hc.first hB ho hh
  refine h _ _ hx ?_
    (error_zoom hc hs.sm ha hh hε (L := M) (by linarith [le_max_right 1 N]) hma) ?_
    (by norm_num) (fun _ => ?_)
  · intro p hp
    obtain ⟨h₁,h₃⟩ := hz p hp
    rw [size_zoom hs.sm ha]
    apply le_of_mul_le_mul_right _ (ha.trans_le h₁)
    have hb := hcmp R hr t u hs hc M hm' hM _ (hh hp)
    unfold score at hb
    linarith only [mul_le_mul_of_nonneg_left hb ha.le,
      mul_le_mul_of_nonneg_left (show M*a ≤ 2*(R-‖shrink o a p‖) by linarith)
        (show 0 ≤ A by linarith)]
  · intro y hy v
    let p : Point := (y,0)
    have hp : p ∈ box X 1 := ⟨hy,le_rfl,zero_le_one⟩
    obtain ⟨h₁,h₃⟩ := hz p hp
    have hg : M*a ≤ (1+ε)*(R - ‖shrink o a p‖) := by
      linarith only [h₃,mul_le_mul_of_nonneg_left h₃ hε.le,
        mul_le_mul_of_nonneg_right ((le_max_left ..).trans he) ha.le]
    exact zoom_upper hs.sm ha hM hc.slope p (hh hp) (ha.trans_le h₁) hg v
  · refine ⟨?_,w,hw,?_⟩
    · change power (graph i (zoom o a u) 0) (0:Point).1 ≤ _
      rw [zoom_power hs.sm ha,shrink_zero]
      exact hc.slope o ho
    change weightDir i C (zoom o a u) 0 w ≤ bend i (zoom o a u) 0 w
    rw [zoom_weight hs.sm ha,zoom_bend hs.sm ha,shrink_zero]
    apply le_of_mul_le_mul_left _ hm₁
    rw [hm,← mul_assoc,had]

end Submission.Obl.Clifford__gaussianProfile.Regularity
