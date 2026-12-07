import Submission.Obl.Piccirillo__traceOfKirbyReductions.LinearGerms

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Function Set Filter Metric LeanEval.KnotTheory
open Submission.Lib.ProjectedCurveSmoothing Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval ContDiff

noncomputable section

/-- A time-dependent curve has two smooth formulas near a parameter value, one
on either side. The formulas may be different at each point under consideration. -/
def SmoothSides {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × ℝ → E) : Prop :=
  ∀ (t s : ℝ), ∃ l r : ℝ × ℝ → E, ContDiffAt ℝ 1 l (t,s) ∧ ContDiffAt ℝ 1 r (t,s) ∧
    ∀ᶠ p in 𝓝 (t,s), (p.2 ≤ s → F p = l p) ∧ (s ≤ p.2 → F p = r p)

theorem LinearGerms.smoothSides {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (g : LinearGerms f) : SmoothSides (fun p => f p.2) := by
  intro t s
  obtain ⟨u,A,ha,left⟩ := g s (-1)
  obtain ⟨v,B,hb,right⟩ := g s 1
  refine ⟨fun p => f s + (s-p.2) • u,fun p => f s + (p.2-s) • v,by fun_prop,by fun_prop,?_⟩
  have n : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,s), p.2 ∈ ball s (min A B) :=
    continuous_snd.continuousAt (ball_mem_nhds _ (lt_min ha hb))
  filter_upwards [n] with p h
  rw [mem_ball,Real.dist_eq,abs_lt] at h
  constructor
  · intro h₁
    have e := left (s-p.2) ⟨sub_nonneg.mpr h₁,by linarith [min_le_left A B,h.1]⟩
    simpa only [mul_neg_one,← sub_eq_add_neg,sub_sub_cancel] using e
  · intro h₂
    have e := right (p.2-s) ⟨sub_nonneg.mpr h₂,h.2.le.trans (min_le_right ..)⟩
    simpa only [mul_one,add_sub_cancel] using e

theorem SmoothSides.comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ × ℝ → E} (hf : SmoothSides F)
    {g : E → G} (hg : ContDiff ℝ 1 g) : SmoothSides (g ∘ F) := by
  intro t s
  obtain ⟨l,r,cl,cr,eq⟩ := hf t s
  exact ⟨g ∘ l,g ∘ r,hg.contDiffAt.comp _ cl,hg.contDiffAt.comp _ cr,
    eq.mono fun p h => ⟨fun u => congrArg g (h.1 u),fun u => congrArg g (h.2 u)⟩⟩

theorem SmoothSides.lerp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ × ℝ → E} (hf : SmoothSides F) (hg : SmoothSides G) :
    SmoothSides (fun p => F p + p.1 • (G p-F p)) := by
  intro t s
  obtain ⟨l,r,cl,cr,e⟩ := hf t s
  obtain ⟨l',r',cl',cr',e'⟩ := hg t s
  refine ⟨fun p => l p+p.1 • (l' p-l p),fun p => r p+p.1 • (r' p-r p),
    cl.add (contDiffAt_fst.smul (cl'.sub cl)),cr.add (contDiffAt_fst.smul (cr'.sub cr)),?_⟩
  filter_upwards [e,e'] with p h k
  exact ⟨fun le => by rw [h.1 le,k.1 le],fun le => by rw [h.2 le,k.2 le]⟩

private def ChordError (f : ℝ → R3) (u : R3) (ε x y : ℝ) :=
  ‖f y-f x - (y-x) • u‖ ≤ ε*(y-x)

private theorem strict_chords {l : ℝ × ℝ → R3} {t s : ℝ} (c : ContDiffAt ℝ 1 l (t,s))
    {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ z ∈ ball t r, ∀ x ∈ ball s r, ∀ y ∈ ball s r, x ≤ y →
      ChordError (fun v => l (z,v)) (fderiv ℝ l (t,s) (0,1)) ε x y := by
  obtain ⟨r,hr,B⟩ := Metric.mem_nhds_iff.mp ((c.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound he)
  refine ⟨r,hr,?_⟩
  intro z hz x hx y hy le
  have hh := B (a := ((z,y),(z,x))) (by
    simpa only [mem_ball,Prod.dist_eq,max_lt_iff] using And.intro ⟨hz,hy⟩ (And.intro hz hx))
  change ‖l (z,y)-l (z,x)-fderiv ℝ l (t,s) ((z,y)-(z,x))‖ ≤ ε * ‖(z,y)-(z,x)‖ at hh
  have eq : (z,y)-(z,x) = (y-x) • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [eq,map_smul,norm_smul] at hh
  simpa [ChordError,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr le)] using hh

private def SidedEstimates (F : ℝ × ℝ → R3) (t s : ℝ) (u v : R3) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ z ∈ ball t r, ∀ x ∈ ball s r, ∀ y ∈ ball s r, x ≤ y →
    (y ≤ s → ChordError (fun h => F (z,h)) u ε x y) ∧
    (s ≤ x → ChordError (fun h => F (z,h)) v ε x y)

private theorem SmoothSides.estimates {F : ℝ × ℝ → R3} (hf : SmoothSides F) (t s : ℝ) :
    ∃ u v, SidedEstimates F t s u v := by
  obtain ⟨l,r,cl,cr,e⟩ := hf t s
  refine ⟨fderiv ℝ l (t,s) (0,1),fderiv ℝ r (t,s) (0,1),?_⟩
  intro ε he
  obtain ⟨a,ha,A⟩ := strict_chords cl he
  obtain ⟨b,hb,B⟩ := strict_chords cr he
  obtain ⟨c,hc,C⟩ := Metric.mem_nhds_iff.mp e
  let R := min (min a b) c
  have aR : R ≤ a := (min_le_left ..).trans (min_le_left ..)
  have bR : R ≤ b := (min_le_left ..).trans (min_le_right ..)
  have cR : R ≤ c := min_le_right ..
  refine ⟨R,lt_min (lt_min ha hb) hc,?_⟩
  intro z hz x hx y hy le
  have formula {v : ℝ} (hv : v ∈ ball s R) := C
    (a := (z,v)) (by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_ball.mp hz).trans_le cR,(mem_ball.mp hv).trans_le cR⟩)
  constructor
  · intro ys
    have bd := A z (ball_subset_ball aR hz) x (ball_subset_ball aR hx) y (ball_subset_ball aR hy) le
    simpa only [ChordError,(formula hy).1 ys,(formula hx).1 (le.trans ys)] using bd
  · intro sx
    have bd := B z (ball_subset_ball bR hz) x (ball_subset_ball bR hx) y (ball_subset_ball bR hy) le
    simpa only [ChordError,(formula hy).2 (sx.trans le),(formula hx).2 sx] using bd

/-- A local inverse Lipschitz bound at each parameter point. -/
def LowerChords {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) : Prop :=
  ∀ s, ∃ r > 0, ∃ k > 0, ∀ x ∈ ball s r, ∀ y ∈ ball s r, x ≤ y → k*(y-x) ≤ ‖f y-f x‖

private theorem SidedEstimates.separate {F : ℝ × ℝ → R3} {t s : ℝ} {u v : R3}
    (est : SidedEstimates F t s u v) (low : LowerChords (fun z => F (t,z))) :
    ∃ (L : R3 →L[ℝ] ℝ) (m : ℝ), 0 < m ∧ m < L u ∧ m < L v := by
  obtain ⟨r,hr,k,hk,below⟩ := low s
  obtain ⟨ρ,hρ,err⟩ := est _ (half_pos hk)
  have zero : (0:R3) ∉ segment ℝ u v := by
    rintro ⟨a,b,ha,hb,sum,vanish⟩
    let d := min r ρ / 2
    have hd : 0 < d := half_pos (lt_min hr hρ)
    have bound : d < min r ρ := half_lt_self (lt_min hr hρ)
    have a0 : 0 ≤ d*a := mul_nonneg hd.le ha
    have b0 : 0 ≤ d*b := mul_nonneg hd.le hb
    have aR : d*a < min r ρ := (mul_le_of_le_one_right hd.le (by linarith)).trans_lt bound
    have bR : d*b < min r ρ := (mul_le_of_le_one_right hd.le (by linarith)).trans_lt bound
    have xb : s-d*a ∈ ball s (min r ρ) := by simpa [mem_ball,Real.dist_eq,abs_of_pos hd,abs_of_nonneg ha] using aR
    have yb : s+d*b ∈ ball s (min r ρ) := by simpa [mem_ball,Real.dist_eq,abs_of_pos hd,abs_of_nonneg hb] using bR
    have xle : s-d*a ≤ s := sub_le_self _ a0
    have yle : s ≤ s+d*b := le_add_of_nonneg_right b0
    have el := (err t (mem_ball_self hρ) _ (ball_subset_ball (min_le_right ..) xb) s (mem_ball_self hρ) xle).1 le_rfl
    have er := (err t (mem_ball_self hρ) s (mem_ball_self hρ) _ (ball_subset_ball (min_le_right ..) yb) yle).2 le_rfl
    let l := F (t,s) - F (t,s-d*a) - (d*a) • u
    let g := F (t,s+d*b) - F (t,s) - (d*b) • v
    have le : ‖l‖ ≤ k/2*(d*a) := by simpa [l,ChordError] using el
    have ge : ‖g‖ ≤ k/2*(d*b) := by simpa [g,ChordError] using er
    have eq : F (t,s+d*b) - F (t,s-d*a) = l+g := by
      have zv := congrArg (fun x : R3 => d • x) vanish
      simp only [smul_add,smul_smul,smul_zero] at zv
      dsimp [l,g]
      calc
        _ = F (t,s+d*b)-F (t,s-d*a)-((d*a) • u+(d*b) • v) := by rw [zv,sub_zero]
        _ = _ := by abel
    have lo := below _ (ball_subset_ball (min_le_left ..) xb) _ (ball_subset_ball (min_le_left ..) yb)
      (xle.trans yle)
    rw [eq] at lo
    have ds : d*a+d*b = d := by rw [← mul_add,sum,mul_one]
    have up := (norm_add_le l g).trans (add_le_add le ge)
    have con : k*d ≤ k/2*d := by
      calc
        _ = k*((s+d*b)-(s-d*a)) := by congr 1; linarith
        _ ≤ _ := lo.trans up
        _ = k/2*d := by rw [← mul_add,ds]
    linarith [mul_pos hk hd]
  have cs : IsCompact (segment ℝ u v) := by rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨L,m,hm,hd⟩ := geometric_hahn_banach_point_closed (convex_segment u v) cs.isClosed zero
  exact ⟨L,m,by simpa using hm,hd _ (left_mem_segment ..),hd _ (right_mem_segment ..)⟩

private def ChordBounds (f : ℝ → R3) (L : R3 →L[ℝ] ℝ) (m C x y : ℝ) :=
  m*(y-x) ≤ L (f y-f x) ∧ ‖f y-f x‖ ≤ C*(y-x)

private theorem ChordBounds.join {f L m C x y z} (h : ChordBounds f L m C x y)
    (k : ChordBounds f L m C y z) : ChordBounds f L m C x z := by
  have e : f z-f x = (f z-f y)+(f y-f x) := by abel
  constructor
  · rw [e,map_add]; linarith [h.1,k.1]
  · rw [e]
    exact (norm_add_le ..).trans (by linarith [h.2,k.2])

private theorem ChordError.bounds {f u ε x y} (h : ChordError f u ε x y) (le : x ≤ y)
    (L : R3 →L[ℝ] ℝ) {m C : ℝ} (lower : m ≤ L u - ‖L‖*ε) (upper : ‖u‖+ε ≤ C) :
    ChordBounds f L m C x y := by
  let d := y-x
  have d0 : 0 ≤ d := sub_nonneg.mpr le
  let w := f y-f x
  change ‖w-d • u‖ ≤ ε*d at h
  have op := (L.le_opNorm (w-d • u)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg L))
  rw [map_sub,map_smul,smul_eq_mul,Real.norm_eq_abs,abs_le] at op
  have h₁ := mul_le_mul_of_nonneg_right lower d0
  have h₂ := mul_le_mul_of_nonneg_right upper d0
  have bd := norm_sub_norm_le w (d • u)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg d0] at bd
  change m*d ≤ L w ∧ ‖w‖ ≤ C*d
  constructor
  · linarith [op.1]
  · linarith

private theorem SmoothSides.local_bounds {F : ℝ × ℝ → R3} (h : SmoothSides F) {t : I}
    (low : LowerChords (fun s => F (t,s))) (s : ℝ) :
    ∃ (L : R3 →L[ℝ] ℝ) (r m C : ℝ), 0 < r ∧ 0 < m ∧ 0 ≤ C ∧ ∃ V ∈ 𝓝 t,
      ∀ z ∈ V, ∀ x ∈ ball s r, ∀ y ∈ ball s r, x ≤ y → ChordBounds (fun w => F (z,w)) L m C x y := by
  obtain ⟨u,v,est⟩ := h.estimates t s
  obtain ⟨L,m,hm,hu,hv⟩ := est.separate low
  let ε := (m/2)/(‖L‖+1)
  have he : 0 < ε := div_pos (half_pos hm) (by positivity)
  have eps : ‖L‖*ε ≤ m/2 := by
    calc
      _ ≤ (‖L‖+1)*ε := mul_le_mul_of_nonneg_right (by linarith) he.le
      _ = _ := by dsimp [ε]; field_simp
  obtain ⟨r,hr,A⟩ := est ε he
  let C := max ‖u‖ ‖v‖ + ε
  have uC : ‖u‖+ε ≤ C := add_le_add (le_max_left ..) le_rfl
  have vC : ‖v‖+ε ≤ C := add_le_add (le_max_right ..) le_rfl
  let V : Set I := Subtype.val ⁻¹' ball (t:ℝ) r
  refine ⟨L,r,m/2,C,hr,half_pos hm,(add_nonneg (norm_nonneg u) he.le).trans uC,V,
    continuousAt_subtype_val (ball_mem_nhds _ hr),?_⟩
  intro z hz x hx y hy le
  have left {a b} (ha : a ∈ ball s r) (hb : b ∈ ball s r) (ab : a ≤ b) (bs : b ≤ s) :=
    ((A z hz a ha b hb ab).1 bs).bounds ab L (by linarith : m/2 ≤ L u-‖L‖*ε) uC
  have right {a b} (ha : a ∈ ball s r) (hb : b ∈ ball s r) (ab : a ≤ b) (sa : s ≤ a) :=
    ((A z hz a ha b hb ab).2 sa).bounds ab L (by linarith : m/2 ≤ L v-‖L‖*ε) vC
  rcases le_total y s with ys | sy
  · exact left hx hy le ys
  rcases le_total s x with sx | xs
  · exact right hx hy le sx
  exact (left hx (mem_ball_self hr) xs le_rfl).join (right (mem_ball_self hr) hy sy le_rfl)

theorem SmoothSides.projected {F : ℝ × ℝ → R3} (h : SmoothSides F)
    (low : ∀ t : I, LowerChords (fun s => F (t,s))) :
    LocallyProjected (fun (t : I) s => F (t,s)) := by
  intro t s
  obtain ⟨L,r,m,_,hr,hm,_,V,hV,B⟩ := h.local_bounds (low t) s
  exact ⟨V,hV,r,hr,m,hm,L,fun z hz x hx y hy le => (B z hz x hx y hy le).1⟩

theorem SmoothSides.regular {F : ℝ × ℝ → R3} (h : SmoothSides F) (t : I)
    (low : LowerChords (fun s => F (t,s))) (c : Continuous (fun s => F (t,s)))
    (p : Periodic (fun s => F (t,s)) period) (i : InjOn (fun s => F (t,s)) (Ico 0 period)) :
    RegularParameter (fun s => F (t,s)) := by
  refine ⟨c,p,i,?_⟩
  intro s
  obtain ⟨L,r,m,C,hr,hm,hC,V,hV,B⟩ := h.local_bounds low s
  exact ⟨L,r,m,C,hr,hm,hC,B t (mem_of_mem_nhds hV)⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
