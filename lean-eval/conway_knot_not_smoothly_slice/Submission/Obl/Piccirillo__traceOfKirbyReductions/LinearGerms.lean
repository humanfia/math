import Submission.Obl.Piccirillo__traceOfKirbyReductions.Clocks
import Submission.Lib.PolygonMotion

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Function Set Filter Metric LeanEval.KnotTheory
open Submission.Lib.ProjectedCurveSmoothing Submission.Lib.KnotMotion Submission.Lib.PolygonMotion
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval

/-- A curve is straight for a short distance down each ray of its source. -/
def LinearGerms {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E) : Prop :=
  ∀ s d : ℝ, ∃ (v : E) (r : ℝ), 0 < r ∧
    ∀ h ∈ Icc 0 r, f (s + h*d) = f s + h • v

/-- A sufficiently short initial part of a line covered by finitely many
closed convex cells lies entirely in one of those cells. -/
theorem exists_ray_cell {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (C : ι → Set E) (cl : ∀ i, IsClosed (C i)) (cv : ∀ i, Convex ℝ (C i))
    (x v : E) {R : ℝ} (hR : 0 < R)
    (cover : ∀ h ∈ Icc 0 R, ∃ i, x + h • v ∈ C i) :
    ∃ (i : ι) (r : ℝ), 0 < r ∧ r ≤ R ∧ ∀ h ∈ Icc 0 r, x + h • v ∈ C i := by
  classical
  have inc (i : ι) : ∀ᶠ h : ℝ in 𝓝 0, x + h • v ∈ C i → x ∈ C i := by
    by_cases hi : x ∈ C i
    · exact Eventually.of_forall fun _ _ => hi
    have hc : Continuous (fun h : ℝ => x + h • v) := by fun_prop
    have hx : x + (0 : ℝ) • v ∈ (C i)ᶜ := by simpa using hi
    filter_upwards [hc.continuousAt ((cl i).isOpen_compl.mem_nhds hx)] with h hh
    exact fun z => (hh z).elim
  obtain ⟨δ,hδ,B⟩ := Metric.mem_nhds_iff.mp ((Filter.eventually_all).mpr inc)
  let r := min (δ/2) R
  have hr : 0 < r := lt_min (by positivity) hR
  have hrδ : r < δ := (min_le_left ..).trans_lt (by linarith)
  obtain ⟨i,hy⟩ := cover r ⟨hr.le,min_le_right ..⟩
  have hx := B (show r ∈ ball (0 : ℝ) δ by simpa [Real.dist_eq,abs_of_pos hr] using hrδ) i hy
  refine ⟨i,r,hr,min_le_right ..,?_⟩
  intro h hh
  have hz := (cv i).add_smul_sub_mem hx hy
    (show h/r ∈ Icc 0 1 from ⟨div_nonneg hh.1 hr.le,(div_le_one hr).mpr hh.2⟩)
  simpa only [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hr.ne'] using hz

theorem LinearGerms.comp_on_cells {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι]
    {f : ℝ → E} (hf : LinearGerms f) (g : E → F) (C : ι → Set E)
    (cl : ∀ i, IsClosed (C i)) (cv : ∀ i, Convex ℝ (C i))
    (cover : ∀ s, ∃ i, f s ∈ C i) (B : ι → E →ᵃ[ℝ] F)
    (eqs : ∀ i, EqOn g (B i) (C i)) : LinearGerms (g ∘ f) := by
  intro s d
  obtain ⟨v,R,hR,straight⟩ := hf s d
  obtain ⟨i,r,hr,le,cell⟩ := exists_ray_cell C cl cv (f s) v hR (fun h hh => by
    rw [← straight h hh]; exact cover _)
  refine ⟨(B i).linear v,r,hr,?_⟩
  intro h hh
  have hx : f s ∈ C i := by simpa using cell 0 ⟨le_rfl,hr.le⟩
  change g (f (s+h*d)) = g (f s) + _
  rw [straight h ⟨hh.1,hh.2.trans le⟩, eqs i (cell h hh), eqs i hx, add_comm (f s)]
  simpa [vadd_eq_add,add_comm] using (B i).map_vadd (f s) (h • v)

/-- The standard clock on a polygon has linear germs, including at the
cyclic splice and at any subdivision of a straight side. -/
theorem polygon_linear_germs (P : PLKnot) : LinearGerms (parameter P) := by
  let k := (P.vertices.length : ℝ) / (2*Real.pi)
  have hpar (s : ℝ) : parameter P s = plCurve P.vertices (k*s) := by
    apply congrArg (plCurve P.vertices)
    change s/(2*Real.pi)*P.vertices.length = _
    dsimp [k]; ring
  intro s d
  obtain ⟨i,hi⟩ := exists_corner (k*s)
  let j : Bool → ℤ := fun b => if b then i else i-1
  let C (b : Bool) := Icc (j b : ℝ) (j b + 1 : ℝ)
  have nc : ∀ᶠ h : ℝ in 𝓝 0, k*s + h*(k*d) ∈ Ioo ((i:ℝ)-1) (i+1) := by
    apply (show Continuous (fun h : ℝ => k*s + h*(k*d)) by fun_prop).continuousAt
    simpa using Ioo_mem_nhds hi.1 hi.2
  obtain ⟨δ,hδ,near⟩ := Metric.mem_nhds_iff.mp nc
  have cover (h : ℝ) (hh : h ∈ Icc 0 (δ/2)) : ∃ b, k*s + h • (k*d) ∈ C b := by
    have z := near (show h ∈ ball (0:ℝ) δ by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hh.1]; linarith [hh.2])
    by_cases e : k*s + h*(k*d) ≤ (i:ℝ)
    · refine ⟨false,?_⟩
      simpa [C,j,smul_eq_mul] using And.intro z.1.le e
    · exact ⟨true,by simpa [C,j,smul_eq_mul] using And.intro (le_of_not_ge e) z.2.le⟩
  obtain ⟨b,r,hr,_,cell⟩ := exists_ray_cell C (fun _ => isClosed_Icc) (fun _ => convex_Icc ..)
    (k*s) (k*d) (by positivity) cover
  refine ⟨(k*d) • edgeVelocity P (j b),r,hr,?_⟩
  intro h hh
  have hx : k*s ∈ C b := by simpa using cell 0 ⟨le_rfl,hr.le⟩
  rw [hpar,hpar,show k*(s+h*d) = k*s+h*(k*d) by ring,
    pl_edge P (j b) (k*s+h*(k*d)) (cell h hh),pl_edge P (j b) _ hx]
  module

/-- Local form with separate incoming and outgoing velocities, on a single
parameter interval shared by the entire family. -/
def MovingCorners {A : Type*} [TopologicalSpace A] (F : A → ℝ → R3) : Prop :=
  ∀ s, ∃ (r : ℝ) (u v : A → R3), 0 < r ∧ Continuous u ∧ Continuous v ∧
    ∀ t h, h ∈ Icc 0 r → F t (s-h) = F t s - h • u t ∧ F t (s+h) = F t s + h • v t

theorem movingCorners_of_linear {A : Type*} [TopologicalSpace A] (w : A → ℝ)
    (hw : Continuous w) {f g : ℝ → R3} (hf : LinearGerms f) (hg : LinearGerms g) :
    MovingCorners (fun t s => f s + w t • g s) := by
  intro s
  obtain ⟨a,ra,ha,fa⟩ := hf s (-1)
  obtain ⟨b,rb,hb,fb⟩ := hf s 1
  obtain ⟨c,rc,hc,gc⟩ := hg s (-1)
  obtain ⟨d,rd,hd,gd⟩ := hg s 1
  let r := min (min ra rb) (min rc rd)
  refine ⟨r,(fun t => -(a + w t • c)),(fun t => b + w t • d),
    lt_min (lt_min ha hb) (lt_min hc hd),by fun_prop,by fun_prop,?_⟩
  intro t h hh
  have e := le_min_iff.mp hh.2
  have ea := le_min_iff.mp e.1
  have eb := le_min_iff.mp e.2
  have af := fa h ⟨hh.1,ea.1⟩
  have bf := fb h ⟨hh.1,ea.2⟩
  have cg := gc h ⟨hh.1,eb.1⟩
  have dg := gd h ⟨hh.1,eb.2⟩
  simp only [mul_neg_one,← sub_eq_add_neg,mul_one] at af bf cg dg
  dsimp only
  rw [af,bf,cg,dg]
  constructor <;> module

private theorem corner_separation {f : ℝ → R3} {r s : ℝ} {u v : R3}
    (hr : 0 < r) (per : Periodic f period) (inj : InjOn f (Ico 0 period))
    (corner : ∀ h ∈ Icc 0 r, f (s-h) = f s - h • u ∧ f (s+h) = f s + h • v) :
    ∃ (L : R3 →L[ℝ] ℝ) (m : ℝ), 0 < m ∧ m < L u ∧ m < L v := by
  have hp : 0 < period := mul_pos two_pos Real.pi_pos
  let k := min r (period/4)
  have hk : 0 < k := lt_min hr (by positivity)
  have kr : k ≤ r := min_le_left ..
  have kp : k ≤ period/4 := min_le_right ..
  have hz : (0:R3) ∉ segment ℝ u v := by
    rintro ⟨a,b,ha,hb,sum,eq⟩
    have ha' : 0 ≤ k*a := mul_nonneg hk.le ha
    have hb' : 0 ≤ k*b := mul_nonneg hk.le hb
    have ak : k*a ≤ k := mul_le_of_le_one_right hk.le (by linarith)
    have bk : k*b ≤ k := mul_le_of_le_one_right hk.le (by linarith)
    have he : f (s-k*a) = f (s+k*b) := by
      rw [(corner _ ⟨ha',ak.trans kr⟩).1,(corner _ ⟨hb',bk.trans kr⟩).2]
      have eq' := congrArg (fun x : R3 => k • x) eq
      simp only [smul_add,smul_smul,smul_zero] at eq'
      rw [← neg_eq_of_add_eq_zero_right eq']
      abel
    have inj' := injOn_shift hp per inj (s-period/3)
    have e := inj' (x₁ := s-k*a) (x₂ := s+k*b)
      (by constructor <;> linarith) (by constructor <;> linarith) he
    have : k*a+k*b = k := by rw [← mul_add,sum,mul_one]
    linarith
  have cmp : IsCompact (segment ℝ u v) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨L,m,mpos,bounds⟩ := geometric_hahn_banach_point_closed (convex_segment u v) cmp.isClosed hz
  exact ⟨L,m,by simpa using mpos,bounds _ (left_mem_segment ..),bounds _ (right_mem_segment ..)⟩

private theorem corner_chord {f : ℝ → R3} {s r : ℝ} {u v : R3}
    (corner : ∀ h ∈ Icc 0 r, f (s-h) = f s - h • u ∧ f (s+h) = f s + h • v)
    {x y : ℝ} (hx : x ∈ ball s r) (hy : y ∈ ball s r) (xy : x ≤ y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = y-x ∧ f y-f x = a • u + b • v := by
  have form (z : ℝ) (hz : z ∈ ball s r) :
      f z = f s + min (z-s) 0 • u + max (z-s) 0 • v := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hz
    rcases le_total z s with zs | sz
    · have e := (corner (s-z) ⟨sub_nonneg.mpr zs,by linarith [hz.1]⟩).1
      rw [sub_sub_cancel] at e
      rw [e,min_eq_left (sub_nonpos.mpr zs),max_eq_right (sub_nonpos.mpr zs)]
      module
    · have e := (corner (z-s) ⟨sub_nonneg.mpr sz,hz.2.le⟩).2
      rw [add_sub_cancel] at e
      simp [e,min_eq_right (sub_nonneg.mpr sz),max_eq_left (sub_nonneg.mpr sz)]
  refine ⟨min (y-s) 0 - min (x-s) 0, max (y-s) 0 - max (x-s) 0,
    sub_nonneg.mpr (min_le_min_right _ (sub_le_sub_right xy s)),
    sub_nonneg.mpr (max_le_max_right _ (sub_le_sub_right xy s)),?_,?_⟩
  · linarith [min_add_max (y-s) 0,min_add_max (x-s) 0]
  · rw [form y hy,form x hx]
    module

/-- Injectivity rules out opposite velocities at a moving corner. A separating
linear functional therefore bounds chords on both sides, uniformly near each time. -/
theorem MovingCorners.projected {A : Type*} [TopologicalSpace A] {F : A → ℝ → R3}
    (hc : MovingCorners F) (per : ∀ t, Periodic (F t) period)
    (inj : ∀ t, InjOn (F t) (Ico 0 period)) :
    LocallyProjected F := by
  intro t s
  obtain ⟨r,u,v,hr,cu,cv,corner⟩ := hc s
  obtain ⟨L,m,hm,hu,hv⟩ := corner_separation hr (per t) (inj t) (corner t)
  let V := {z | m < L (u z) ∧ m < L (v z)}
  have hvn : V ∈ 𝓝 t := ((isOpen_lt continuous_const (L.continuous.comp cu)).inter
    (isOpen_lt continuous_const (L.continuous.comp cv))).mem_nhds ⟨hu,hv⟩
  refine ⟨V,hvn,r,hr,m,hm,L,?_⟩
  intro z hz x hx y hy xy
  obtain ⟨a,b,ha,hb,sum,chord⟩ := corner_chord (corner z) hx hy xy
  rw [chord,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← sum,mul_add]
  exact add_le_add (mul_comm m a ▸ mul_le_mul_of_nonneg_left hz.1.le ha)
    (mul_comm m b ▸ mul_le_mul_of_nonneg_left hz.2.le hb)

theorem MovingCorners.regular {A : Type*} [TopologicalSpace A] {F : A → ℝ → R3}
    (hc : MovingCorners F) {t : A} (ct : Continuous (F t)) (per : Periodic (F t) period)
    (inj : InjOn (F t) (Ico 0 period)) : RegularParameter (F t) := by
  refine ⟨ct,per,inj,?_⟩
  intro s
  obtain ⟨r,u,v,hr,_,_,corner⟩ := hc s
  obtain ⟨L,m,hm,hu,hv⟩ := corner_separation hr per inj (corner t)
  let C := max ‖u t‖ ‖v t‖
  refine ⟨L,r,m,C,hr,hm,(norm_nonneg _).trans (le_max_left ..),?_⟩
  intro x hx y hy hxy
  obtain ⟨a,b,ha,hb,sum,chord⟩ := corner_chord (corner t) hx hy hxy
  rw [chord,← sum]
  constructor
  · simp only [map_add,map_smul,smul_eq_mul,mul_add]
    exact add_le_add (mul_comm m a ▸ mul_le_mul_of_nonneg_left hu.le ha)
      (mul_comm m b ▸ mul_le_mul_of_nonneg_left hv.le hb)
  · apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
      mul_comm C,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ha)
      (mul_le_mul_of_nonneg_left (le_max_right ..) hb)

end Submission.Obl.Piccirillo__traceOfKirbyReductions
