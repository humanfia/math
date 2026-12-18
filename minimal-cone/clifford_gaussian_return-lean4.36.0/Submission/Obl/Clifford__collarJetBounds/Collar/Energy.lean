import Submission.Obl.Clifford__collarJetBounds.Collar.Absorb

/-! # The energy test in an arbitrary height-preserving chart -/

open Submission.Lib
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Filter Set Metric
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar

open Submission.Lib.CliffordJets Submission.Lib.CliffordReturn

variable {S : Set Profile} {n : ℕ} {p : Point} {F E : Profile → Profile}
  {x : X} {f : Point → Point} {a : Profile}

def project (p : Point) : Point :=
  ((radius p)⁻¹ • p.1, (radius p)⁻¹ ^ 2 * p.2)

theorem project_mem (hp : p ∈ half) (hr : 0 < radius p) : project p ∈ unitSection := by
  refine ⟨mul_nonneg (sq_nonneg _) hp,?_⟩
  have he : radius p ^ 2 = dot p.1 p.1 + p.2 :=
    Real.sq_sqrt (add_nonneg (dot_nonneg _) hp)
  change dot ((radius p)⁻¹ • p.1) ((radius p)⁻¹ • p.1) + (radius p)⁻¹ ^ 2 * p.2 = 1
  rw [dot_left, dot_right, ← mul_assoc, ← sq, ← mul_add, ← he, inv_pow,
    inv_mul_cancel₀ (sq_pos_of_pos hr).ne']

theorem project_pull (hs : ∀ V ∈ S, Variation V) (hp : 0 < radius p) :
    Pull S id id radius project p := by
  have ht : 0 < dot p.1 p.1 + p.2 := Real.sqrt_pos.mp hp
  have hpos : ∀ᶠ q in 𝓝 p, 0 < radius q :=
    (radius_smooth ht).continuousAt.eventually (lt_mem_nhds hp)
  constructor
  · filter_upwards [hpos] with q hq
    have h := radius_smooth (Real.sqrt_pos.mp hq)
    have h' := h.inv hq.ne'
    exact ⟨h,(h'.smul contDiffAt_fst).prodMk ((h'.pow 2).mul contDiffAt_snd)⟩
  filter_upwards [self_mem_nhdsWithin,hpos.filter_mono nhdsWithin_le_nhds] with q hq hr
  have hpq := project_mem hq hr
  refine ⟨hpq.1,fun V hv => ?_⟩
  have hne : q ≠ 0 := by
    rintro rfl
    delta radius at hr; simp [dot_def] at hr
  have hw := hs V hv
  refine ⟨(CliffordJacobi.regular_near hw.1 hne).self_of_nhds,
    (CliffordJacobi.regular_near hw.1 (section_ne hpq)).self_of_nhds,?_⟩
  change V q = radius q * V ((radius q)⁻¹ • q.1, (radius q)⁻¹ ^ 2 * q.2)
  rw [hw.2.1 _ _ hq _ (inv_pos.mpr hr),← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

/-- A jet bound on the section also controls pullbacks by fixed smooth maps
locally. The floor in the section can be a fixed multiple of the chart height. -/
structure FromSection (S : Set Profile) (n : ℕ) (F : Profile → Profile) (p : Point) : Prop where
  bound : ∃ C d : ℝ, 1 ≤ C ∧ 0 < d ∧ ∀ᶠ q in 𝓝[half] p, ∀ V ∈ S, ∀ M : ℝ,
    (∀ z ∈ unitSection, d * q.2 ≤ z.2 → Size n V z M) → Size n (F V) q (C*M)

theorem raw (hs : ∀ V ∈ S, Variation V) (n : ℕ) (hp : 0 < radius p) :
    FromSection S n id p := by
  obtain ⟨C,hC,hc⟩ := (project_pull hs hp).cost n
  have h := (radius_smooth (Real.sqrt_pos.mp hp)).continuousAt
  have hd : 0 < (radius p)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hp)
  refine ⟨C, (radius p)⁻¹ ^ 2/2,hC,half_pos hd,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin,
    (h.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds,
    (((h.inv₀ hp.ne').pow 2).eventually (lt_mem_nhds (half_lt_self hd))).filter_mono
      nhdsWithin_le_nhds] with q hq hq' h₁ h₂
  intro V hv M hm
  exact hq V hv M (hm _ (project_mem hq' h₁) (mul_le_mul_of_nonneg_right (le_of_lt h₂) hq'))

theorem FromSection.pull {G : Profile → Profile} (h : FromSection S n F (f p))
    (d : Pull S G F a f p) (hf : ∀ᶠ q in 𝓝[half] p, q.2 ≤ (f q).2) :
    FromSection S n G p := by
  obtain ⟨A,hA,ha⟩ := d.cost n
  obtain ⟨C,b,hC,hb,hc⟩ := h.bound
  have ht : Tendsto f (𝓝[half] p) (𝓝[half] (f p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.smooth.self_of_nhds.2.continuousAt.continuousWithinAt,
      d.rep.mono fun _ hh => hh.1⟩
  refine ⟨A*C,b,one_le_mul_of_one_le_of_one_le hA hC,hb,?_⟩
  filter_upwards [ha,ht.eventually hc,hf] with q h₁ h₂ h₃
  intro V hv M hm
  rw [mul_assoc]
  exact h₁ V hv _ (h₂ V hv _ (fun z hz h =>
    hm _ hz ((mul_le_mul_of_nonneg_left h₃ hb.le).trans h)))

theorem cyl_exists {P : Point → Prop} (h : ∀ᶠ q in 𝓝[half] ((x,0) : Point), P q) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ cyl x r, P q := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.eventually_iff.mp
    (eventually_nhdsWithin_iff.mp h)
  refine ⟨r,hr,fun q hq => hb ?_ hq.2.1⟩
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  exact ⟨hq.1, by simpa [Real.dist_eq, abs_of_nonneg hq.2.1] using hq.2.2⟩

/-- The energy only needs to be equivalent to the sum of squared derivatives. -/
def Compares (n : ℕ) (V : Profile) (p : Point) (e c : ℝ) : Prop :=
  Size n V p (c * e) ∧ ∀ M : ℝ, Size n V p M → e ≤ c * M

theorem small_of_test (hi : ∀ t : ℝ, 0 < t → JetBounds S t)
    (h : FromSection S n F (x,0)) {c B : ℝ} (hc : 1 ≤ c) (hb : 0 ≤ B)
    (ht : ∀ᶠ q in 𝓝[half] ((x,0) : Point), ∀ V ∈ S,
      ContinuousAt (E V) q ∧ Compares n (F V) q (E V q) c ∧ ContactBound x B (E V) q) :
    Small S n F (x,0) := by
  obtain ⟨C,d,hC,hd,h₁⟩ := h.bound
  obtain ⟨r,hr,hh⟩ := cyl_exists (ht.and h₁)
  have hcp := zero_lt_one.trans_le hc
  have hcp' := zero_lt_one.trans_le hC
  have hctrl : Control S E x r := by
    refine ⟨hr,fun V hv q hq => ((hh q hq).1 V hv).1.continuousWithinAt,?_,
      B,hb,fun V hv q hq => ((hh q hq).1 V hv).2.2⟩
    intro t htp
    obtain ⟨M,hm⟩ := size_inside (hi (d*t) (mul_pos hd htp)) n
    refine ⟨c * (C*M),fun V hv q hq hqt => ((hh q hq).1 V hv).2.1.2 _
      ((hh q hq).2 V hv M (fun z hz hzt =>
        hm V hv z hz ((mul_le_mul_of_nonneg_left hqt hd.le).trans hzt)))⟩
  intro ε he
  obtain ⟨K,hk⟩ := hctrl.gain (ε := ε / (c * c * C)) (by positivity)
  have hm : cyl x r ∈ 𝓝[half] ((x,0) : Point) := by
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [prod_mem_nhds (closedBall_mem_nhds x hr) (gt_mem_nhds hr)]
      with q hq using fun hq' => ⟨hq.1,hq',hq.2.le⟩
  refine ⟨c*K,?_⟩
  filter_upwards [hk,hm] with q hq hq'
  intro V hv M hM
  have hem : ∀ p ∈ cyl x r, E V p ≤ c * (C*M) := fun p hp =>
    ((hh p hp).1 V hv).2.1.2 _ ((hh p hp).2 V hv M (fun z hz _ => hM z hz))
  have hb' := hq V hv _ (one_le_mul_of_one_le_of_one_le hc
    (one_le_mul_of_one_le_of_one_le hC (budget_one hM))) hem
  apply ((hh q hq').1 V hv).2.1.1.mono
  apply (mul_le_mul_of_nonneg_left hb' hcp.le).trans
  exact le_of_eq (by field_simp)

end Submission.Obl.Clifford__collarJetBounds.Collar
