import Submission.Lib.PolygonMotion
import Submission.Obl.Piccirillo__projectVertexStep.CircleLift

open Function Set Filter Metric
open LeanEval.KnotTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion
open scoped Topology

namespace Submission.Obl.Piccirillo__projectVertexStep

private noncomputable abbrev period := 2 * Real.pi
local instance : Fact (0 < period) := ⟨by dsimp [period]; positivity⟩

/-- Estimates on the same short parameter interval for a polygon and its local inverse. -/
structure RegularParameter (f : ℝ → R3) : Prop where
  cont : Continuous f
  per : Periodic f (2*Real.pi)
  inj : InjOn f (Ico 0 (2*Real.pi))
  bounds : ∀ s, ∃ (L : R3 →L[ℝ] ℝ) (r m C : ℝ), 0 < r ∧ 0 < m ∧ 0 ≤ C ∧
    ∀ u ∈ ball s r, ∀ v ∈ ball s r, u ≤ v →
      m * (v-u) ≤ L (f v-f u) ∧ ‖f v-f u‖ ≤ C*(v-u)

private theorem corner_norm (P : PLKnot) (i : ℤ) {u v : ℝ} (huv : u ≤ v) :
    ‖corner P i v - corner P i u‖ ≤
      max ‖edgeVelocity P (i-1)‖ ‖edgeVelocity P i‖ * (v-u) := by
  let a (s : ℝ) := min (s-i) 0
  let b (s : ℝ) := max (s-i) 0
  have h (s : ℝ) : a s + b s = s-i := by simp [a,b,min_add_max]
  have ha : 0 ≤ a v - a u := sub_nonneg.mpr (min_le_min_right 0 (sub_le_sub_right huv _))
  have hb : 0 ≤ b v - b u := sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_right huv _))
  have he : v-u = (a v-a u)+(b v-b u) := by linarith [h v,h u]
  have hv : corner P i v - corner P i u =
      (a v-a u) • edgeVelocity P (i-1) + (b v-b u) • edgeVelocity P i := by
    dsimp [a,b,corner]
    module
  rw [hv]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,he,mul_comm (max ..)]
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ha)
    (mul_le_mul_of_nonneg_left (le_max_right ..) hb)

theorem regularParameter_of_simple (P : PLKnot) (hP : P.IsSimple) : RegularParameter (parameter P) := by
  let n := P.vertices.length
  let k := (n : ℝ)/period
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) P.three_le
  have hp : 0 < period := Fact.out
  have hk : 0 < k := div_pos (Nat.cast_pos.mpr hn) hp
  have hkp : k * period = n := div_mul_cancel₀ _ hp.ne'
  have hpar (s : ℝ) : parameter P s = plCurve P.vertices (k*s) := by
    change plCurve P.vertices (s/period*n) = _
    apply congrArg (plCurve P.vertices)
    dsimp [k]
    ring
  have hcell (s : ℝ) : ∃ (i : ℤ) (r : ℝ), 0 < r ∧
      ∀ u ∈ ball s r, parameter P u = corner P i (k*u) := by
    obtain ⟨i,hi⟩ := exists_corner (k*s)
    have hu : ∀ᶠ u : ℝ in 𝓝 s, k*u ∈ Ioo ((i:ℝ)-1) (i+1) :=
      (continuous_const.mul continuous_id).continuousAt (Ioo_mem_nhds hi.1 hi.2)
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hu
    exact ⟨i,r,hr,fun u h => (hpar u).trans (pl_corner P i ⟨(hball h).1.le,(hball h).2.le⟩)⟩
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro s
    obtain ⟨i,r,hr,he⟩ := hcell s
    have hc : Continuous (fun s => corner P i (k*s)) := by unfold corner; fun_prop
    exact hc.continuousAt.congr_of_eventuallyEq (mem_of_superset (ball_mem_nhds s hr) he)
  · intro s
    rw [hpar,hpar]
    change plCurve P.vertices (k*(s+period)) = _
    rw [mul_add,hkp]
    exact pl_periodic P _
  · intro u hu v hv he
    rw [hpar,hpar] at he
    have hmem {a : ℝ} (ha : a ∈ Ico 0 period) : k*a ∈ Ico 0 (n:ℝ) :=
      ⟨mul_nonneg hk.le ha.1, (mul_lt_mul_of_pos_left ha.2 hk).trans_eq hkp⟩
    exact mul_left_cancel₀ hk.ne' (hP _ _ (hmem hu) (hmem hv) he)
  · intro s
    obtain ⟨i,r,hr,hcell'⟩ := hcell s
    obtain ⟨L,m,hm,hl,hr'⟩ := positive_corner P hP i
    let C := max ‖edgeVelocity P (i-1)‖ ‖edgeVelocity P i‖
    have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left ..)
    refine ⟨L,r,m*k,C*k,hr,mul_pos hm hk,mul_nonneg hC hk.le,?_⟩
    intro u hu v hv huv
    rw [hcell' _ hv,hcell' _ hu]
    have hkuv := mul_le_mul_of_nonneg_left huv hk.le
    constructor
    · calc
        _ = m*(k*v-k*u) := by ring
        _ ≤ _ := corner_slope P i hl.le hr'.le hkuv
    · calc
        _ ≤ C*(k*v-k*u) := corner_norm P i hkuv
        _ = _ := by ring

private theorem range_per_lift {f : ℝ → R3} (hf : Periodic f period) :
    range hf.lift = range f := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨s,rfl⟩
  · rintro ⟨s,rfl⟩
    exact ⟨s,rfl⟩

private theorem circle_embedding {f : ℝ → R3} (h : RegularParameter f) :
    Topology.IsEmbedding h.per.lift := by
  have hc : Continuous h.per.lift := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr h.cont
  apply (hc.isClosedEmbedding _).isEmbedding
  intro x y he
  let e := AddCircle.equivIco period 0
  have hx : ((e x : ℝ) : AddCircle period) = x := AddCircle.coe_equivIco
  have hy : ((e y : ℝ) : AddCircle period) = y := AddCircle.coe_equivIco
  rw [← hx,← hy] at he
  exact e.injective (Subtype.ext (h.inj (by simpa using (e x).2) (by simpa using (e y).2) he))

theorem range_polygon_parameter (P : PLKnot) : range (parameter P) = P.image := by
  let n := P.vertices.length
  have hn₀ : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) P.three_le
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hp : 0 < period := Fact.out
  let : Fact (0 < (n:ℝ)) := ⟨hn⟩
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    let z : ℝ := s/period*n
    let y := AddCircle.equivIco (n:ℝ) 0 (z : AddCircle (n:ℝ))
    have hy : ((y:ℝ) : AddCircle (n:ℝ)) = z := AddCircle.coe_equivIco
    exact ⟨y,by simpa using y.2,congrArg (pl_periodic P).lift hy⟩
  · rintro ⟨s,hs,rfl⟩
    refine ⟨s / n * period, ?_⟩
    change plCurve P.vertices (_ / period * n) = _
    rw [mul_div_cancel_right₀ _ hp.ne',div_mul_cancel₀ _ hn.ne']

/-- Equal polygon images give an increasing reparametrization with unit winding number. -/
theorem reparameterize_polygons {P Q : PLKnot} (hP : P.IsSimple) (hQ : Q.IsSimple)
    (he : P.image = Q.image) :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ (∀ s, g (s+period) = g s + period) ∧
      ((∀ s, parameter P (g s) = parameter Q s) ∨ (∀ s, parameter P (g s) = parameter Q (-s))) := by
  let h := regularParameter_of_simple P hP
  let k := regularParameter_of_simple Q hQ
  let A := (circle_embedding h).toHomeomorph
  let B := (circle_embedding k).toHomeomorph
  have him : range k.per.lift = range h.per.lift := by
    rw [range_per_lift,range_per_lift,range_polygon_parameter,range_polygon_parameter,he]
  let e := (B.trans (.setCongr him)).trans A.symm
  have hcoe (s : AddCircle period) : h.per.lift (e s) = k.per.lift s := by
    change ((A (A.symm ((Homeomorph.setCongr him) (B s)))) : R3) = _
    rw [A.apply_symm_apply]
    rfl
  obtain ⟨g,hc,hm,hg,H⟩ := oriented_circle_lift e
  refine ⟨g,hc,hm,hg,H.imp (fun a s => ?_) (fun a s => ?_)⟩
  · exact (congrArg h.per.lift (a s)).trans (hcoe s)
  · exact (congrArg h.per.lift (a s)).trans (hcoe (-s:ℝ))

end Submission.Obl.Piccirillo__projectVertexStep
