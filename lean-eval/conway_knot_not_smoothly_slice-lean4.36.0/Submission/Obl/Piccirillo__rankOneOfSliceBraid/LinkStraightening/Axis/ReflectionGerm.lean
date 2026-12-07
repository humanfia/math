-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ReflectionGerm.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CubicalVolume
import Submission.Lib.GermLocalization

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CubicalVolume

open Set Metric Filter
open scoped Topology

noncomputable section

private def sat (d x : ℝ) := max (-d) (min d x)
private def clip (d : ℝ) (x : E) : E := fun i => sat d (x i)

private theorem clip_reflect (d : ℝ) (hd : 0 ≤ d) (x : E) :
    clip d (reflect x) = reflect (clip d x) := by
  funext i
  fin_cases i <;> simp [clip,reflect,sat]
  grind

private theorem one_constant {d : ℝ} (hd : 0 ≤ d) {x : E} (hx : d < ‖x‖) :
    ∃ (i : Fin 3) (s : ℝ), ∀ᶠ y in 𝓝 x, clip d y i = s := by
  have w : ∃ i, d < ‖x i‖ := by
    by_contra! h
    exact hx.not_ge ((pi_norm_le_iff_of_nonneg hd).mpr h)
  obtain ⟨i,hi⟩ := w
  obtain h | h := lt_abs.mp hi
  · refine ⟨i,d,?_⟩
    filter_upwards [(isOpen_lt continuous_const (continuous_apply i)).mem_nhds h] with y hy
    exact (congrArg (max (-d)) (min_eq_left hy.le)).trans (max_eq_right (neg_le_self hd))
  · refine ⟨i,-d,?_⟩
    have hh : x i < -d := by linarith
    filter_upwards [(isOpen_lt (continuous_apply i) continuous_const).mem_nhds hh] with y hy
    exact max_eq_left ((min_le_right ..).trans hy.le)

private def Good (d : ℝ) (g : E → E) (A : Set E) : Prop :=
  EqOn (fun x => clip d (g x)) (fun x => reflect (clip d x)) A ∨
  (∃ (i : Fin 3) (s : ℝ), ∀ x ∈ A, clip d (g x) i = s) ∧
    ∃ (i : Fin 3) (s : ℝ), ∀ x ∈ A, clip d x i = s

private theorem cover (g : E ≃ₜ E) (near : ⇑g =ᶠ[𝓝 0] reflect) :
    ∃ d > 0, ∀ x : E, ∃ A : Set E, x ∈ A ∧ IsOpen A ∧ Good d g A := by
  let W := interior {x | g x = reflect x}
  have z : (0 : E) ∈ W := mem_interior_iff_mem_nhds.mpr near
  have zero : g 0 = 0 := near.eq_of_nhds.trans (by ext i; fin_cases i <;> simp [reflect])
  have zz : (0 : E) ∈ W ∩ g '' W := ⟨z,0,z,zero⟩
  obtain ⟨r,rpos,sub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_interior.inter (g.isOpenMap W isOpen_interior)).mem_nhds zz)
  refine ⟨r/2,half_pos rpos,fun x => ?_⟩
  by_cases h : x ∈ W
  · exact ⟨W,h,isOpen_interior,Or.inl (fun q hq => by
      change clip (r/2) (g q) = _
      rw [show g q = reflect q from interior_subset hq,clip_reflect _ (half_pos rpos).le])⟩
  · have far (p : E) (hp : p ∉ W ∩ g '' W) : r/2 < ‖p‖ := by
      by_contra! small
      exact hp (sub (by simpa only [mem_ball,dist_zero_right] using small.trans_lt (half_lt_self rpos)))
    obtain ⟨i,c,hc⟩ := one_constant (half_pos rpos).le (far x (fun w => h w.1))
    obtain ⟨j,s,hs⟩ := one_constant (half_pos rpos).le (far (g x) (fun w => h (g.injective.mem_set_image.mp w.2)))
    obtain ⟨A,hA,oA,xA⟩ := _root_.mem_nhds_iff.mp (hc.and ((g.continuous.tendsto x) hs))
    exact ⟨A,xA,oA,Or.inr ⟨⟨j,s,fun y hy => (hA hy).2⟩,i,c,fun y hy => (hA hy).1⟩⟩

private def vertex (u : ℕ → ℝ) (i j k : ℕ) : E := ![u i,u j,u k]

/-- A uniform grid adapted to the given open cover of the closed cube. -/
private theorem fine_grid {R : ℝ} (hR : 0 < R) (P : Set E → Prop)
    (localP : ∀ x : E, ∃ A : Set E, x ∈ A ∧ IsOpen A ∧ P A) :
    ∃ (N : ℕ) (u : ℕ → ℝ), u 0 = -R ∧ u N = R ∧
      ∀ i < N, ∀ j < N, ∀ k < N, ∃ A : Set E, P A ∧
        ∀ (a b c : Fin 2), vertex u (i+a.val) (j+b.val) (k+c.val) ∈ A := by
  choose A hA oA pA using localP
  obtain ⟨d,hd,ins⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : E) R) oA
    (fun x _ => mem_iUnion.mpr ⟨x,hA x⟩)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*R/d)
  have Npos : 0 < (N : ℝ) := (div_pos (by linarith) hd).trans hN
  let D := 2*R/N
  have Dpos : 0 < D := div_pos (by linarith) Npos
  have Dlt : D < d := (div_lt_iff₀ Npos).mpr (by linarith [(div_lt_iff₀ hd).mp hN])
  have span : D * N = 2*R := div_mul_cancel₀ _ Npos.ne'
  let u (i : ℕ) := -R + D*i
  have bounds (i : ℕ) (hi : i ≤ N) : |u i| ≤ R := by
    apply abs_le.mpr
    change -R ≤ -R+D*i ∧ -R+D*i ≤ R
    have h := mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ N by exact_mod_cast hi) Dpos.le
    constructor <;> nlinarith [mul_nonneg Dpos.le (Nat.cast_nonneg (α := ℝ) i)]
  have step (i : ℕ) (a : Fin 2) : dist (u (i+a.val)) (u i) ≤ D := by
    rw [Real.dist_eq]
    fin_cases a <;> simp [u,mul_add,Dpos.le,abs_of_pos Dpos]
  refine ⟨N,u,by simp [u],by dsimp [u]; linarith,fun i hi j hj k hk => ?_⟩
  have base : vertex u i j k ∈ closedBall 0 R := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR.le]
    intro l
    fin_cases l
    · exact bounds i hi.le
    · exact bounds j hj.le
    · exact bounds k hk.le
  obtain ⟨x,hx⟩ := ins _ base
  refine ⟨A x,pA x,fun a b c => hx (lt_of_le_of_lt ?_ Dlt)⟩
  apply (dist_pi_le_iff Dpos.le).mpr
  intro l
  fin_cases l
  · exact step i a
  · exact step j b
  · exact step k c

/-- A homeomorphism of three-space that is the identity outside a compact
set cannot equal a coordinate reflection on a neighborhood of the origin. -/
theorem no_supported_reflection (g : E ≃ₜ E) {K : Set E} (cK : IsCompact K)
    (off : EqOn g id Kᶜ) (near : ⇑g =ᶠ[𝓝 0] reflect) : False := by
  obtain ⟨d,hd,localP⟩ := cover g near
  obtain ⟨R,dR,RK⟩ := cK.isBounded.subset_ball_lt d (0:E)
  have hR := hd.trans dR
  obtain ⟨N,u,u0,uN,good⟩ := fine_grid hR (Good d g) localP
  let F : Grid := fun i j k => clip d (g (vertex u i j k))
  let G : Grid := fun i j k => clip d (vertex u i j k)
  have diff : total N F = -total N G := by
    apply total_eq_neg_of_cells
    intro i hi j hj k hk
    obtain ⟨A,alt,hA⟩ := good i hi j hj k hk
    rcases alt with e | ⟨⟨l,v,hv⟩,⟨m,w,hw⟩⟩
    · have same : patch F i j k = fun a b c => reflect (patch G i j k a b c) :=
        funext fun a => funext fun b => funext fun c => e (hA a b c)
      rw [same,cell_reflect]
    · rw [cell_flat (v := patch F i j k) l (fun a b c => hv _ (hA a b c)),cell_flat (v := patch G i j k) m (fun a b c => hw _ (hA a b c)),neg_zero]
  have edge (i : ℕ) (hi : i = 0 ∨ i = N) : |u i| = R := by
    rcases hi with rfl | rfl <;> simp [u0,uN,abs_of_pos hR]
  have outside (x : E) (i : Fin 3) (hx : |x i| = R) : clip d (g x) = clip d x := by
    have far : R ≤ ‖x‖ := hx ▸ norm_le_pi_norm x i
    have nK : x ∉ K := fun mem => far.not_gt (by simpa only [mem_ball,dist_zero_right] using RK mem)
    rw [off nK,id_eq]
  have equal : total N F = total N G := total_eq_of_boundary
    (fun i hi j k => outside _ 0 (edge i hi))
    (fun j hj i k => outside _ 1 (edge j hj))
    (fun k hk i j => outside _ 2 (edge k hk))
  have form : G = fun i j k => ![sat d (u i),sat d (u j),sat d (u k)] := by
    funext i j k l
    fin_cases l <;> rfl
  have left : sat d (u 0) = -d := by
    rw [u0]
    exact max_eq_left ((min_le_right ..).trans (neg_le_neg dR.le))
  have right : sat d (u N) = d := by simp [uN,sat,min_eq_left dR.le,max_eq_right (neg_le_self hd.le)]
  have pos : 0 < total N G := by
    rw [form,total_box,right,left,sub_neg_eq_add]
    positivity
  linarith

/-- The orientation recorded by an identity germ anywhere is incompatible
with a reflection germ at the origin. -/
theorem no_identity_and_reflection (g : E ≃ₜ E) {a : E} (fix : ⇑g =ᶠ[𝓝 a] id)
    (near : ⇑g =ᶠ[𝓝 0] reflect) : False := by
  obtain ⟨u,K,cK,off,eq⟩ := Submission.Lib.GermLocalization.localize_of_bounded_germ g
    (Homeomorph.refl E) fix (C := 0) (fun x => by simp) (closedBall 0 1) (isCompact_closedBall _ _)
  exact no_supported_reflection u cK off ((eq.eventuallyEq_of_mem
    (closedBall_mem_nhds _ zero_lt_one)).trans near)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CubicalVolume
