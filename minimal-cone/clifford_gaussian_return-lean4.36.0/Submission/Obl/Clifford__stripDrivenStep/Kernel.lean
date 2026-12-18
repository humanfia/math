import Submission.Obl.Clifford__stripDrivenStep.Jets

/-! A signed null vector on the sphere descends to a null amplitude on
the triangle. The representatives used at a fixed triangle point can move. -/
open Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordRound
open Submission.Lib.CliffordRotations
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Obl.Clifford__roundCompactness
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep

variable {k : ℕ} {A f V : Shape} {p : Pair} {t e : ℝ} {v : Fn k}

theorem no_edge_zero (hv : Edge v) (hz : ∀ P ∈ shell k, v P = 0) : False := by
  have h₀ : Smooth (0 : Fn k) := fun _ _ => contDiffAt_const
  have hw (I : List (Spin k)) : word I (0 : Fn k) = 0 := by
    induction I with
    | nil => rfl
    | cons i I ih =>
      change rot i (word I (0 : Fn k)) = _
      rw [ih]
      simpa only [zero_smul] using rot_scale_fun (0:ℝ) (0 : Fn k) i
  obtain ⟨I,_,P,hp,he⟩ := hv.2
  have h := word_congr hv.1.1 h₀ hz I P hp
  rw [h,hw,Pi.zero_apply,abs_zero] at he
  exact zero_ne_one he

theorem null_limit {Q : Operator k} (hQ : Regular Q) (hv : Smooth v)
    (hn : ∀ P ∈ shell k, linear Q 0 0 v P = 0)
    {g : ℝ → ℝ} {c : ℝ} (hg : ∀ a : ℕ → ℝ, Tendsto a atTop (𝓝[>] 0) → Tendsto (fun i => g (a i)) atTop (𝓝 c))
    (he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ P ∈ shell k, a⁻¹ * applyOp Q 0 (a • v) P = g a) :
    c = 0 := by
  obtain ⟨a,ha,h⟩ := exists_seq_forall_of_frequently (he.and eventually_mem_nhdsWithin).frequently
  choose P hp hP using fun i => (h i).1
  obtain ⟨p,hp',m,hm,hl⟩ := (shell_compact k).tendsto_subseq hp
  obtain ⟨D⟩ := patch_exists hQ
  have h₁ : WordLimit (fun _ => v) v :=
    fun I _ _ q hq _ _ hx => (smooth_word hv I q hq).continuousAt.tendsto.comp hx
  have h₂ := scaledZeroLimit D h₁ ha (tendsto_const_nhds (x := (0:ℝ)))
    m hm.tendsto_atTop _ hp' (P ∘ m) (fun i => hp _) hl
  rw [← atOrigin D hv hv _ hp',hn _ hp'] at h₂
  refine tendsto_nhds_unique (hg _ (ha.comp hm.tendsto_atTop)) ?_
  apply h₂.congr'
  filter_upwards with i
  have hpos : 0 < a (m i) := (h _).2
  change scaled Q _ _ _ (P (m i)) = g (a (m i))
  rw [scaled,normalized hQ hpos _ _ _ (hp _),mul_zero,hP]


namespace Tube
variable (C : Tube A)

theorem injective (h : Center A) (he : Width C e) (hk : 2 ≤ k) (hf : ContDiff ℝ ∞ f)
    (hs : Solves k f t A) (hQ : Regular (C.op k e f t)) (hi : TrivialKernel k f t A) :
    Round.InjectiveAtZero (C.op k e f t) := by
  intro v hv hn
  obtain ⟨V,hV,hr⟩ := Trace.single hk hv.1.1 hv.1.2.1
  let U := fun x : ℝ × Pair => V x.2
  have hu : ContDiff ℝ ∞ U := hV.1.comp contDiff_snd
  obtain ⟨Z,hZ,ha,h₀,hz⟩ := reconstruct h C e hu (fun _ => hV.2)
  have hl : Linearized k f t A (Z 0) 0 := by
    refine ⟨ha 0,fun p hp => ?_⟩
    let j := fun a : ℝ => (a,(0:ℝ))
    let g := fun a : ℝ => (C.weight e U Z (j a) p)^3 *
      (a⁻¹ * defect k f t (moved A Z (j a)) p)
    apply null_limit hQ hv.1.1 hn (g := g)
    · intro a ha
      have hj : Tendsto (fun i => j (a i)) atTop (𝓝 (0:Pair)) :=
        (ha.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
      have h₁ := variation_limit hk hp h hf hs hZ 0 hj ha
      have h₂ : Tendsto (fun i => C.weight e U Z (j (a i)) p) atTop (𝓝 1) := by
        have hw := ((C.weight_sm (e := e) h hu hZ).continuous.tendsto (0,p)).comp (hj.prodMk_nhds tendsto_const_nhds)
        simpa only [Function.comp_def,Function.uncurry,C.weight_zero h hp] using hw
      simp only [mul_zero,add_zero] at h₁ ⊢
      simpa only [g,one_pow,one_mul] using (h₂.pow 3).mul h₁
    · have hj : Tendsto j (𝓝[>] 0) (𝓝 (0:Pair)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds (f := id) tendsto_id).prodMk_nhds tendsto_const_nhds
      filter_upwards [hj.eventually (C.eventually_fit h hu hZ hz),
        hj.fst_nhds.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))] with a hfit hsmall
      obtain ⟨P,hp',heq⟩ := C.pull (f := f) (t := t) h he hk hp
        (moved_amp h.amp ha (j a)).1 hu hsmall (hfit p hp) hv.1 hr 0
      refine ⟨P,hp',?_⟩
      change a⁻¹ * applyOp _ 0 ((j a).1 • v) P = _
      rw [heq,add_zero,mul_left_comm]
      rfl
  apply no_edge_zero hv
  intro P hp
  have h₁ := h₀ _ (coord_mem hp)
  rw [hi _ hl _ (coord_mem hp),eq_neg_iff_add_eq_zero,zero_add] at h₁
  have h₂ : V (coord P) = 0 := (mul_eq_zero.mp h₁).resolve_left he.pos.ne'
  rw [hr _ hp,T,h₂,mul_zero]

end Tube
end Submission.Obl.Clifford__stripDrivenStep
