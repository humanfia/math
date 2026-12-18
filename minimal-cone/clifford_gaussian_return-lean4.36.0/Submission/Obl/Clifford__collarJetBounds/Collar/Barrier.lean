import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordJacobi.Fold

/-!
# A local maximum principle at a collapsing face

Use the size of the energy on a whole cylinder as the scale of a quadratic
penalty. No spatial boundary data are needed if we allow an arbitrarily
small multiple of this size on the right.
-/

open Submission.Lib
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Filter Set Metric
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar

def half : Set Point := {p | 0 ≤ p.2}

def cyl (x : X) (r : ℝ) := closedBall x r ×ˢ Icc (0:ℝ) r

def penalty (x : X) (a b : ℝ) : Profile :=
  fun p => b * p.2 - a * dot (p.1 - x) (p.1 - x)

def ContactBound (x : X) (C : ℝ) (E : Profile) (p : Point) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IsLocalMaxOn (E + penalty x a b) half p →
    b ≤ C * (1 + a + E p)

structure Control (S : Set Profile) (E : Profile → Profile) (x : X) (r : ℝ) : Prop where
  pos : 0 < r
  cont : ∀ V ∈ S, ContinuousOn (E V) (cyl x r)
  inside : ∀ t : ℝ, 0 < t → ∃ K : ℝ, ∀ V ∈ S, ∀ p ∈ cyl x r,
    t ≤ p.2 → E V p ≤ K
  contact : ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ S, ∀ p ∈ cyl x r, ContactBound x C (E V) p

variable {x : X} {r : ℝ} {S : Set Profile} {E : Profile → Profile}

theorem upper (hr : 0 < r) {V : Profile} (hv : ContinuousOn V (cyl x r))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ p ∈ cyl x r, ContactBound x C V p)
    {M : ℝ} (hm : 1 ≤ M) (hu : ∀ p ∈ cyl x r, V p ≤ M)
    {t K : ℝ} (_ht : 0 < t) (htr : t ≤ r) (hk : ∀ p ∈ cyl x r, t ≤ p.2 → V p ≤ K)
    {A B : ℝ} (ha : 0 ≤ A) (hA : 1 ≤ A * r^2)
    (hb' : 0 ≤ B) (hB : C * (2 + A) < B)
    (q : Point) (hq : q ∈ closedBall x r ×ˢ Icc (0:ℝ) t) :
    V q ≤ max K 0 + M * (B * t + A * dot (q.1 - x) (q.1 - x)) := by
  have hM : 0 ≤ M := zero_le_one.trans hm
  let Z := closedBall x r ×ˢ Icc (0:ℝ) t
  have hz : Z ⊆ cyl x r := prod_mono Subset.rfl (Icc_subset_Icc_right htr)
  have hZ : IsCompact Z := (isCompact_closedBall x r).prod isCompact_Icc
  have hc' : Continuous (penalty x (M*A) (M*B)) := by delta penalty dot; fun_prop
  obtain ⟨p,hp,hmax⟩ := hZ.exists_isMaxOn ⟨q,hq⟩ ((hv.mono hz).add hc'.continuousOn)
  have hle : V p - M * A * dot (p.1 - x) (p.1 - x) ≤ max K 0 := by
    rcases hp.2.2.eq_or_lt with he | he
    · exact (sub_le_self _ (mul_nonneg (mul_nonneg hM ha) (dot_nonneg _))).trans
        ((hk p (hz hp) he.ge).trans (le_max_left _ _))
    by_cases hd : dist p.1 x < r
    · have hloc : IsLocalMaxOn (V + penalty x (M*A) (M*B)) half p := by
        have hi : closedBall x r ×ˢ Iio t ∈ 𝓝 p :=
          prod_mem_nhds (closedBall_mem_nhds_of_mem hd) (gt_mem_nhds he)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hi, self_mem_nhdsWithin] with z h₁ h₂
        exact hmax (show z ∈ Z from ⟨h₁.1,h₂,h₁.2.le⟩)
      have h₁ := hb p (hz hp) _ _ (mul_nonneg hM ha) (mul_nonneg hM hb') hloc
      have h₂ := mul_le_mul_of_nonneg_left
        (show 1 + M * A + V p ≤ M * (2 + A) by linarith [hu p (hz hp)]) hc
      have h₃ := mul_lt_mul_of_pos_left hB (zero_lt_one.trans_le hm)
      exfalso
      linarith
    · rw [dist_eq_norm,not_lt] at hd
      have hsq := ((sq_le_sq₀ hr.le (norm_nonneg _)).mpr hd).trans
        (CliffordJacobi.norm_sq_le _)
      have hma := mul_le_mul_of_nonneg_left
        (hA.trans (mul_le_mul_of_nonneg_left hsq ha)) hM
      rw [mul_one, ← mul_assoc] at hma
      exact (sub_nonpos.mpr ((hu p (hz hp)).trans hma)).trans (le_max_right _ _)
  have h := hmax hq
  change V q + (M*B*q.2 - M*A*dot (q.1-x) (q.1-x)) ≤
    V p + (M*B*p.2 - M*A*dot (p.1-x) (p.1-x)) at h
  linarith only [hle,h,mul_nonneg (mul_nonneg hM hb') hq.2.1,
    mul_le_mul_of_nonneg_left hp.2.2 (mul_nonneg hM hb')]

theorem Control.gain (h : Control S E x r) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, ∀ᶠ q in 𝓝[half] ((x,0) : Point), ∀ V ∈ S, ∀ M : ℝ, 1 ≤ M →
      (∀ p ∈ cyl x r, E V p ≤ M) → E V q ≤ K + M * ε := by
  obtain ⟨C,hc,hb⟩ := h.contact
  have hr := h.pos
  let A := (r^2)⁻¹
  let B := C * (2+A) + 1
  have ha : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let t := min r (ε / 2 / B)
  have ht : 0 < t := by dsimp [t]; positivity
  have htB : B*t ≤ ε / 2 := by
    rw [mul_comm]; exact (le_div_iff₀ hB).mp (min_le_right _ _)
  obtain ⟨K,hk⟩ := h.inside t ht
  have hd : Continuous (fun q : Point => A * dot (q.1-x) (q.1-x)) := by delta dot; fun_prop
  have hd' : A * dot (((x,0) : Point).1-x) (((x,0) : Point).1-x) < ε/2 := by
    simp [dot_def,he]
  have hi : closedBall x r ×ˢ Iio t ∈ 𝓝 ((x,0) : Point) :=
    prod_mem_nhds (closedBall_mem_nhds _ hr) (gt_mem_nhds ht)
  refine ⟨max K 0, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hi, (hd.tendsto (x,0)).eventually (gt_mem_nhds hd')] with q hq hq'
  intro hq0 V hv M hm hu
  apply (upper hr (h.cont V hv) hc (hb V hv) hm hu ht (min_le_left _ _) (hk V hv) ha.le
    (inv_mul_cancel₀ (sq_pos_of_pos hr).ne').ge hB.le (lt_add_one _) q
    ⟨hq.1,hq0,hq.2.le⟩).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by linarith only [htB,show A * dot (q.1-x) (q.1-x) < ε/2 from hq'])
    (zero_le_one.trans hm))

end Submission.Obl.Clifford__collarJetBounds.Collar
