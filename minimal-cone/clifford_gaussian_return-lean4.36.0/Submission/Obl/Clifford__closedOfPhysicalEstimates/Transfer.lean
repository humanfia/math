import Submission.Obl.Clifford__closedOfPhysicalEstimates.Ascoli
import Submission.Obl.Clifford__closedOfPhysicalEstimates.Transport

/-! # Passing the prescribed equation through a limit of physical jets -/
open Set Filter Metric
open scoped ContDiff Topology NNReal
open Submission.Lib.CliffordGraph Submission.Lib.CliffordTransport
open Submission.Lib.CliffordJets Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordProfile
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch

variable {G : ℕ → Scalar} {g f : Scalar} {Z : ℕ → Base} {z : Base} {t : ℝ} {u : ℕ → ℝ}

theorem chart_limit (h : JetTendsto 2 atTop G g Z z) (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => chart (G n) (Z n)) atTop (𝓝 (chart g z)) := by
  have h₁ := ((hz.fst_nhds.sub h.value).div_const (2:ℝ)).sqrt
  have h₂ := ((hz.fst_nhds.add h.value).div_const (2:ℝ)).sqrt
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i <;> first | exact h₁ | exact h₂ | exact tendsto_const_nhds | exact hz.snd_nhds
  · exact tendsto_const_nhds.sub (hz.fst_nhds.add (hz.snd_nhds.pow 2))

theorem profile_limit (h : JetTendsto 2 atTop G g Z z) (hz : Tendsto Z atTop (𝓝 z))
    (hw : ∀ n, Z n ∈ domain (G n)) (hy : z ∈ domain g) :
    JetTendsto 2 atTop (fun n => profile (G n)) (profile g)
      (fun n => chart (G n) (Z n)) (chart g z) := by
  let p := fun n => chart (G n) (Z n)
  let x := chart g z
  have hp : Tendsto p atTop (𝓝 x) := chart_limit h hz
  have hn (n : ℕ) : p n ≠ 0 := chart_ne (hw n)
  have hx : x ≠ 0 := chart_ne hy
  have hc : JetTendsto 2 atTop (fun _ => Submission.Lib.CliffordGraph.coord) Submission.Lib.CliffordGraph.coord p x :=
    .fixed hp (coord_smooth hx) (Eventually.of_forall fun n => coord_smooth (hn n))
  have hm : JetTendsto 2 atTop G g (fun n => Submission.Lib.CliffordGraph.coord (p n)) (Submission.Lib.CliffordGraph.coord x) := by
    rwa [show (fun n => Submission.Lib.CliffordGraph.coord (p n)) = Z from funext fun n => chart_coord (hw n),
      show Submission.Lib.CliffordGraph.coord x = z from chart_coord hy]
  have hr : JetTendsto 2 atTop (fun _ => rad) rad p x :=
    .fixed hp (rad_smooth hx) (Eventually.of_forall fun n => rad_smooth (hn n))
  let F := fun w : Point => L w.1 / rad w
  have hf (w : Point) (hw : w ≠ 0) : ContDiffAt ℝ ∞ F w := by
    refine ContDiffAt.div ?_ (rad_smooth hw) (rad_pos hw).ne'
    delta L A B
    fun_prop
  have ha : JetTendsto 2 atTop (fun _ => F) F p x :=
    .fixed hp (hf _ hx) (Eventually.of_forall fun n => hf _ (hn n))
  exact (ha.prodMk (hr.mul (hm.comp hc))).postcomp
    (v := fun y : ℝ × ℝ => y.1 + y.2) (by fun_prop)

theorem prescribed_limit (h : JetTendsto 2 atTop G g Z z) (hz : Tendsto Z atTop (𝓝 z))
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (hg : ContDiff ℝ ∞ g)
    (hw : ∀ n, Z n ∈ domain (G n)) (hy : z ∈ domain g)
    (hf : Continuous f) (ht : Tendsto u atTop (𝓝 t)) (he : ∀ n, Prescribed f (u n) (G n)) :
    defect f t g z = 0 := by
  have hp := profile_limit h hz hw hy
  have hx := tendsto_gx hp
  have hd := (tendsto_equation hp).sub ((ht.mul ((hf.tendsto _).comp hz)).mul
    ((tendsto_dot hx hx).sqrt.pow 3))
  have hl : Tendsto (fun n => defect f (u n) (G n) (Z n)) atTop (𝓝 (defect f t g z)) := by
    rw [defect,← residual_eq hg hy]
    apply hd.congr'
    exact Eventually.of_forall fun n => by
      dsimp only
      rw [defect,← residual_eq (hG n) (hw n)]
      rfl
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (he _ _ (hw n)).symm))

/-- Uniform approximation by a smooth extension on the moving physical sets.
The limit extension is allowed to have additional level components. -/
def Tracks (G : ℕ → Scalar) (g : Scalar) : Prop :=
  ∀ j : ℕ, j ≤ 3 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ domain (G n),
    ‖iteratedFDeriv ℝ j (G n) z - iteratedFDeriv ℝ j g z‖ < ε

theorem Tracks.reindex {k : ℕ → ℕ} (h : Tracks G g) (hk : Tendsto k atTop atTop) :
    Tracks (G ∘ k) g := fun j hj ε hε => hk.eventually (h j hj ε hε)

theorem Tracks.jets (h : Tracks G g) (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (hg : ContDiff ℝ ∞ g) (hw : ∀ n, Z n ∈ domain (G n)) (hz : Tendsto Z atTop (𝓝 z)) :
    JetTendsto 3 atTop G g Z z := by
  refine ⟨Eventually.of_forall fun n => (hG n).contDiffAt,hg.contDiffAt,fun j hj => ?_⟩
  have hu := ((hg.continuous_iteratedFDeriv (m := j) (by simp)).tendsto z).comp hz
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε hε
  filter_upwards [hu (ε/2) (half_pos hε), h j hj _ (half_pos hε)] with n hn hh
  have he := hh (Z n) (hw n)
  rw [← dist_eq_norm] at he
  exact (dist_triangle _ (iteratedFDeriv ℝ j g (Z n)) _).trans_lt
    ((add_lt_add he hn).trans_eq (add_halves ε))

theorem Tracks.germ {a : Scalar} (h : Tracks G g) (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (hg : ContDiff ℝ ∞ g) (hw : ∀ n, Z n ∈ domain (G n)) (hz : Tendsto Z atTop (𝓝 z))
    (he : a =ᶠ[𝓝 z] g) :
    JetTendsto 3 atTop G a Z z := by
  have ht := h.jets hG hg hw hz
  refine ⟨ht.smooth,hg.contDiffAt.congr_of_eventuallyEq he,fun j hj => ?_⟩
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
  exact ht.jet j hj

theorem speed_limit {s r : ℝ} (h : JetTendsto 3 atTop G g (fun n => Cap.arc r (u n))
    (Cap.arc r t)) (ht : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => speed (G n) s r (u n)) atTop (𝓝 (speed g s r t)) := by
  have hc : Continuous (fun p : (Base →L[ℝ] ℝ) × ℝ => s * p.1 (-2*p.2,1) + 2*p.2) :=
    (continuous_const.mul (continuous_fst.clm_apply
      ((continuous_const.mul continuous_snd).prodMk continuous_const))).add
      (continuous_const.mul continuous_snd)
  have hp := h.differentiate.value.prodMk_nhds ht
  have hd := (hc.tendsto (fderiv ℝ g (Cap.arc r t),t)).comp hp
  simpa only [Function.comp_def,speed] using! hd

variable {c : Endpoints} {C : ℕ → Endpoints} {L : ℝ≥0} {s δ : ℝ}

structure Converging (C : ℕ → Endpoints) (c : Endpoints) : Prop where
  cont : Continuous c
  along : ∀ {k : ℕ → ℕ}, StrictMono k → ∀ {r : ℝ}, r ∈ Icc (0:ℝ) 1 →
    ∀ {v : ℕ → ℝ}, (∀ n, v n ∈ Icc (0:ℝ) 1) → Tendsto v atTop (𝓝 r) →
      Tendsto (fun n => C (k n) (v n)) atTop (𝓝 (c r))

theorem Converging.reindex (h : Converging C c) {k : ℕ → ℕ} (hk : StrictMono k) :
    Converging (C ∘ k) c := ⟨h.cont,fun h' => h.along (hk.comp h')⟩

theorem Converging.point (h : Converging C c) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => C n r) atTop (𝓝 (c r)) :=
  h.along strictMono_id hr (fun _ => hr) tendsto_const_nhds

theorem Converging.coord_limit (h : Converging C c) {k : ℕ → ℕ} (hk : StrictMono k)
    {w : Base} (hw : w ∈ rect) {W : ℕ → Base} (hm : ∀ n, W n ∈ rect)
    (ht : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => coord (C (k n)) (W n)) atTop (𝓝 (coord c w)) := by
  have hd := ht.snd_nhds.mul (h.along hk hw.1 (fun n => (hm n).1) ht.fst_nhds)
  exact (ht.fst_nhds.sub (hd.pow 2)).prodMk_nhds hd

theorem data_limit (h : Converging C c) (hδ : 0 < δ)
    (hh : ∀ n, Data (G n) s (C n))
    (hs : ∀ n, ∀ r ∈ Icc (0:ℝ) 1, δ ≤ speed (G n) s r (C n r))
    (hg : SmoothOdd g) (hj : Tracks G g) : Data g s c := by
  have hn (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : 0 ≤ c r :=
    ge_of_tendsto (h.point hr) (Eventually.of_forall fun n => (hh n).nonneg _ hr)
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      JetTendsto 3 atTop G g (fun n => Cap.arc r (C n r)) (Cap.arc r (c r)) := by
    have ha (n : ℕ) : Cap.arc r (C n r) ∈ domain (G n) := by
      apply (hh n).inner
      have h₁ : Cap.radius (Cap.arc r (C n r)) = r := sub_add_cancel _ _
      exact ⟨h₁.symm ▸ hr,by rw [h₁]; exact (abs_of_nonneg ((hh n).nonneg r hr)).le⟩
    exact hj.jets (fun n => (hh n).odd.1) hg.1 ha
      ((tendsto_const_nhds.sub ((h.point hr).pow 2)).prodMk_nhds (h.point hr))
  refine ⟨hg,(hh 0).sign,h.cont,hn,?_,?_,?_⟩
  · rw [← coord_range hn]
    rintro _ ⟨w,hw,rfl⟩
    have hm (n : ℕ) : coord (C n) w ∈ domain (G n) := by
      apply (hh n).inner
      rw [← coord_range (hh n).nonneg]
      exact mem_image_of_mem _ hw
    have ht : Tendsto (fun n => coord (C n) w) atTop (𝓝 (coord c w)) :=
      h.coord_limit strictMono_id hw (fun _ => hw) tendsto_const_nhds
    have hj' := hj.jets (fun n => (hh n).odd.1) hg.1 hm ht
    exact ⟨le_of_tendsto_of_tendsto hj'.value.abs ht.fst_nhds
      (Eventually.of_forall fun n => (hm n).1),by
      change Cap.radius (coord c w) ≤ 1
      simpa [Cap.radius,coord,Cap.arc] using hw.1.2⟩
  · intro r hr
    have ht : Tendsto (fun n => height (G n) s r (C n r)) atTop
        (𝓝 (height g s r (c r))) :=
      (tendsto_const_nhds.mul (he _ hr).value).sub
        (tendsto_const_nhds.sub ((h.point hr).pow 2))
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((hh n).edge r hr).symm))
  · intro r hr
    exact hδ.trans_le (ge_of_tendsto (speed_limit (he _ hr) (h.point hr))
      (Eventually.of_forall fun n => hs n _ hr))

/-- Convergence on both sides of a moving domain recorded by a
parametrization on a common compact set. -/
structure Realization (G : ℕ → Scalar) (C : ℕ → Endpoints) (g : Scalar) (c : Endpoints) : Prop where
  source : ∀ n, Frame (G n) (C n) L
  onto : coord c '' rect = domain g
  odd : SmoothOdd g
  caps : Converging C c
  jets : ∀ {k : ℕ → ℕ}, StrictMono k → ∀ {w : Base}, w ∈ rect →
    ∀ {W : ℕ → Base}, (∀ n, W n ∈ rect) → Tendsto W atTop (𝓝 w) →
      JetTendsto 3 atTop (G ∘ k) g (fun n => coord (C (k n)) (W n)) (coord c w)

theorem realization (h : Converging C c) (hδ : 0 < δ)
    (hh : ∀ n, Data (G n) s (C n)) (hF : ∀ n, Frame (G n) (C n) L)
    (hs : ∀ n, ∀ r ∈ Icc (0:ℝ) 1, δ ≤ speed (G n) s r (C n r))
    (hg : SmoothOdd g) (hj : Tracks G g) :
    ∃ b : Scalar, Realization (L := L) G C b c := by
  have hd := data_limit h hδ hh hs hg hj
  obtain ⟨b,hb,he,hgerm⟩ := hd.patch
  refine ⟨b,hF,(coord_range hd.nonneg).trans he.symm,hb,h,?_⟩
  intro k hk w hw W hm ht
  apply (hj.reindex hk.tendsto_atTop).germ (fun n => (hh (k n)).odd.1) hg.1
    (fun n => (hF (k n)).maps (hm n)) (h.coord_limit hk hw hm ht)
  apply hgerm
  rw [← coord_range hd.nonneg]
  exact mem_image_of_mem _ hw

variable {a : Scalar} {d : ℕ → ℝ} {b : ℝ}

theorem Realization.prescribed (h : Realization (L := L) G C g c) (hf : Continuous f)
    (ht : Tendsto u atTop (𝓝 t)) (he : ∀ n, Prescribed f (u n) (G n)) :
    Prescribed f t g := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := h.onto.symm.subset hz
  have hj := h.jets strictMono_id hw (fun _ => hw) tendsto_const_nhds
  exact prescribed_limit (hj.mono (by norm_num)) (h.caps.coord_limit strictMono_id hw
    (fun _ => hw) tendsto_const_nhds) (fun n => (h.source n).smooth) h.odd.1
    (fun n => (h.source n).maps hw) hz hf ht he

theorem Realization.left (h : Realization (L := L) G C g c)
    (hd : Tendsto d atTop (𝓝 b)) (ha : ∀ n, Covers a (G n) (d n)) : Covers a g b := by
  intro z hz
  choose Z hZ hx hy using fun n => ha n z hz
  have hm (n : ℕ) : Z n ∈ coord (C n) '' rect := by
    rw [coord_range (fun r hr => ((h.source n).range r hr).1),(h.source n).exact_region]
    exact hZ n
  choose W hw he using hm
  obtain ⟨w,hw',k,hk,ht⟩ := rect_compact.tendsto_subseq hw
  have hu := h.caps.coord_limit hk hw' (fun n => hw (k n)) ht
  have hv := h.jets hk hw' (fun n => hw (k n)) ht
  refine ⟨coord c w,h.onto.subset (mem_image_of_mem _ hw'),?_,?_⟩
  · apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hu).norm (hd.comp hk.tendsto_atTop)
    exact Eventually.of_forall fun n => by simpa only [he,Function.comp_apply] using hx (k n)
  · intro j hj
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hv.jet j hj)).norm
      (hd.comp hk.tendsto_atTop)
    filter_upwards with n
    simpa only [he,Function.comp_apply] using hy (k n) j hj

theorem Realization.right (h : Realization (L := L) G C g c)
    (hA : Shape a) (hd : Tendsto d atTop (𝓝 b))
    (ha : ∀ n, Covers (G n) a (d n)) : Covers g a b := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := h.onto.symm.subset hz
  choose Z hZ hx hy using fun n => ha n _ ((h.source n).maps hw)
  obtain ⟨v,hv,k,hk,ht⟩ := (Intrinsic.compact_domain hA).tendsto_subseq hZ
  have hu := h.caps.coord_limit hk hw (fun _ => hw) tendsto_const_nhds
  have hj := h.jets hk hw (fun _ => hw) tendsto_const_nhds
  refine ⟨v,hv,?_,?_⟩
  · exact le_of_tendsto_of_tendsto (hu.sub ht).norm (hd.comp hk.tendsto_atTop)
      (Eventually.of_forall fun n => hx (k n))
  · intro j hle
    have hm := ((hA.smooth.continuous_iteratedFDeriv (m := j) (by simp)).tendsto v).comp ht
    exact le_of_tendsto_of_tendsto ((hj.jet j hle).sub hm).norm (hd.comp hk.tendsto_atTop)
      (Eventually.of_forall fun n => hy (k n) j hle)

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
