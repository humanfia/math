-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TraceCompactification.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceSupport
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Puncture

open Set Metric Filter EuclideanGeometry LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

/-- Push a point of a marked linear subspace out of a compactum while fixing a
closed convex set. Reflection invariance keeps the subspace marked. -/
private theorem escape_convex {C K : Set R3} (M : Submodule ℝ R3) {p : R3}
    (ne : C.Nonempty) (cl : IsClosed C) (cv : Convex ℝ C) (outside : p ∉ C)
    (symm : MapsTo M.reflection C C) (hc : IsCompact K) :
    ∃ d : R3 ≃ₜ R3, EqOn d id C ∧ MapsTo d (M : Set R3) M ∧ d p ∉ K := by
  obtain ⟨P⟩ := NormalProjection.exists_of_complete ne cl.isComplete cv
  obtain ⟨B,Bpos,bound⟩ := hc.isBounded.subset_closedBall_lt 0 (0:R3)
  have nonzero : p - P.proj p ≠ 0 := sub_ne_zero.mpr fun eq => outside (eq ▸ P.mem p)
  let t := (B + ‖P.proj p‖ + 1)/‖p - P.proj p‖
  have ht : 0 < t := div_pos (by positivity) (norm_pos_iff.mpr nonzero)
  refine ⟨P.homeo t ht,fun x hx => P.scale_fixes hx _,fun x hx => ?_,fun hk => ?_⟩
  · let f := M.reflection
    have fx : f x = x := M.reflection_mem_subspace_eq_self hx
    have fp : f (P.proj x) = P.proj x := by
      symm
      apply P.unique (symm (P.mem x))
      intro z hz
      have h := P.normal x (f z) (symm hz)
      rw [← f.inner_map_map,map_sub,map_sub,fx,show f (f z) = z from M.reflection_reflection z] at h
      exact h
    have pp : P.proj x ∈ M := (Submodule.reflection_eq_self_iff _).mp fp
    exact M.add_mem pp (M.smul_mem t (M.sub_mem hx pp))
  · have le := mem_closedBall_zero_iff.mp (bound hk)
    change ‖P.scale t p‖ ≤ B at le
    have tri := norm_sub_le (P.scale t p) (P.proj p)
    rw [show P.scale t p - P.proj p = t • (p-P.proj p) from add_sub_cancel_left ..,
      norm_smul,Real.norm_of_nonneg ht.le] at tri
    have ts : t * ‖p-P.proj p‖ = B + ‖P.proj p‖ + 1 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr nonzero)
    linarith

/-- Inversion at a unit pole sends the open unit ball into the far side of
a plane. The pole and the inverted ball thus have positive separation. -/
private theorem inversion_in_halfspace {v x : R3} (hv : ‖v‖ = 1) (hx : ‖x‖ < 1) :
    (1/2 : ℝ) ≤ inner ℝ v (inversion (-v) 1 x - (-v)) := by
  have hn : x ≠ -v := fun eq => (eq ▸ hx).ne (norm_neg v |>.trans hv)
  have den : 0 < dist x (-v) := dist_pos.mpr hn
  have sq := norm_add_sq_real x v
  rw [hv,real_inner_comm v x] at sq
  have normdist : dist x (-v) = ‖x+v‖ := by rw [dist_eq_norm,sub_neg_eq_add]
  have val : inversion (-v) 1 x - (-v) = (1 / dist x (-v))^2 • (x+v) := by
    rw [inversion, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,sub_neg_eq_add]
  rw [val,real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,hv,div_pow]
  norm_num
  field_simp
  rw [normdist,sq]
  nlinarith [sq_nonneg (1-‖x‖),norm_nonneg x,mul_pos (sub_pos.mpr hx) (show 0 < 1+‖x‖ by positivity)]

/-- Compactly realize a prescribed trace on an entire linear mark. Outside
the open unit ball only pointwise fixation is assumed. The full identity
germ at one pole is used to exchange that pole with infinity. -/
theorem compactify_exterior_trace (M : Submodule ℝ R3) {v : R3} (hv : ‖v‖ = 1) (vm : v ∈ M)
    (g : R3 ≃ₜ R3) (pole : ⇑g =ᶠ[𝓝 (-v)] id)
    (fixed : ∀ x ∈ M, 1 ≤ ‖x‖ → g x = x)
    (inside : MapsTo g ((M : Set R3) ∩ ball 0 1) (ball 0 1)) :
    ∃ (q : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ EqOn q id Kᶜ ∧ EqOn q g M := by
  let c := -v
  have cm : c ∈ M := M.neg_mem vm
  let I := inversion c 1
  have ii : Function.Involutive I := inversion_involutive c one_ne_zero
  have im (x : R3) (hx : x ∈ M) : I x ∈ M :=
    M.add_mem (M.smul_mem _ (M.sub_mem hx cm)) cm
  obtain ⟨j,⟨K,cK,_,off⟩,jval⟩ := invert_fixed_germ (R := 1) one_ne_zero g pole
  let C := {z : R3 | 1/2 ≤ inner ℝ v (z-c)}
  have closed : IsClosed C := isClosed_le continuous_const (by fun_prop)
  have conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change 1/2 ≤ inner ℝ v (a • x + b • y - c)
    rw [show a • x + b • y - c = a • (x-c) + b • (y-c) by
      calc
        _ = a • x + b • y - (a+b) • c := by rw [hab,one_smul]
        _ = _ := by module]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    change 1/2 ≤ inner ℝ v (x-c) at hx
    change 1/2 ≤ inner ℝ v (y-c) at hy
    linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
  have mirror : MapsTo M.reflection C C := by
    intro z hz
    have eq := M.reflection.inner_map_map v (z-c)
    rw [M.reflection_mem_subspace_eq_self vm,map_sub,M.reflection_mem_subspace_eq_self cm] at eq
    change 1/2 ≤ inner ℝ v (M.reflection z - c)
    rw [eq]
    exact hz
  have far {x : R3} (hx : x ∈ ball 0 1) : I x ∈ C := inversion_in_halfspace hv (mem_ball_zero_iff.mp hx)
  have near : c ∉ C := by simp [C]
  obtain ⟨d,fix,mapM,avoid⟩ := escape_convex M ⟨_,far (mem_ball_self one_pos)⟩ closed conv near mirror cK
  let f := d.trans (j.trans d.symm)
  have fp : ⇑f =ᶠ[𝓝 c] id := by
    filter_upwards [d.continuous.continuousAt.preimage_mem_nhds (cK.isClosed.isOpen_compl.mem_nhds avoid)] with x hx
    change d.symm (j (d x)) = x
    rw [off hx,id_eq,d.symm_apply_apply]
  have outside {z : R3} (zm : z ∈ M) (zc : z ∉ C) : j z = z := by
    have ext : 1 ≤ ‖I z‖ := le_of_not_gt fun small => zc (ii z ▸ far (mem_ball_zero_iff.mpr small))
    rw [jval,fixed _ (im z zm) ext]
    exact ii z
  have trace {z : R3} (zm : z ∈ M) : f z = j z := by
    change d.symm (j (d z)) = j z
    by_cases zc : z ∈ C
    · rw [fix zc,id_eq]
      apply d.symm_apply_eq.mpr
      by_cases core : ‖I z‖ < 1
      · have mem := far (inside ⟨im z zm,mem_ball_zero_iff.mpr core⟩)
        exact (fix ((jval z).symm ▸ mem)).symm
      · have e : j z = z := by rw [jval,fixed _ (im z zm) (le_of_not_gt core)]; exact ii z
        rw [e,fix zc,id_eq]
    · have dz : d z ∉ C := fun h => zc ((d.injective (fix h)) ▸ h)
      rw [outside (mapM zm) dz,d.symm_apply_apply,outside zm zc]
  obtain ⟨q,⟨L,hL,_,out⟩,qval⟩ := invert_fixed_germ (R := 1) one_ne_zero f fp
  refine ⟨q,L,hL,out,fun x hx => ?_⟩
  rw [qval,show f (I x) = j (I x) from trace (im x hx),jval]
  change I (I (g (I (I x)))) = g x
  rw [ii,ii]

/-- An ambient comparison need only fix the *points* of the external rays.
If it carries the open diameter into the ball and fixes the pole germs, then
its whole marked trace is realized by a change supported in the open ball.
The interval in the image may curve arbitrarily inside that ball. -/
theorem realize_exterior_trace (M : Submodule ℝ R3) {v : R3} (hv : ‖v‖ = 1) (vm : v ∈ M)
    (g : R3 ≃ₜ R3) (poles : ∀ x ∈ M, ‖x‖ = 1 → ⇑g =ᶠ[𝓝 x] id)
    (fixed : ∀ x ∈ M, 1 ≤ ‖x‖ → g x = x)
    (inside : MapsTo g ((M : Set R3) ∩ ball 0 1) (ball 0 1)) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (ball 0 1) ∧ EqOn u g M := by
  obtain ⟨q,K,cK,off,agree⟩ := compactify_exterior_trace M hv vm g
    (poles _ (M.neg_mem vm) (by rwa [norm_neg])) fixed inside
  let E := {x : R3 | g x = x}
  let B := ((M : Set R3) ∩ closedBall 0 1) ∩ (interior E)ᶜ
  have cb : IsCompact B := ((isCompact_closedBall (0:R3) 1).inter_left M.isClosed_of_finiteDimensional).diff
    isOpen_interior
  have ins : B ⊆ ball 0 1 := by
    intro x hx
    apply mem_ball_zero_iff.mpr
    apply (mem_closedBall_zero_iff.mp hx.1.2).lt_of_ne
    intro eq
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (poles x hx.1.1 eq))
  obtain ⟨z,hz,large⟩ := (cb.insert 0).exists_isMaxOn (insert_nonempty _ _) continuous_norm.continuousOn
  have zlt : ‖z‖ < 1 := mem_ball_zero_iff.mp ((insert_subset (mem_ball_self one_pos) ins) hz)
  let c := (‖z‖+1)/2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hlt : c < 1 := by dsimp [c]; linarith
  have fix (x : R3) (xm : x ∈ M) (far : c ≤ ‖x‖) : q x = x := by
    rw [agree xm]
    by_cases one : 1 ≤ ‖x‖
    · exact fixed x xm one
    have ok : x ∈ interior E := by
      by_contra notIn
      have inB : x ∈ B := ⟨⟨xm, mem_closedBall_zero_iff.mpr (le_of_not_ge one)⟩,notIn⟩
      have top : ‖x‖ ≤ ‖z‖ := large (mem_insert_of_mem _ inB)
      dsimp [c] at far
      linarith
    exact interior_subset ok
  have keep : MapsTo q ((M : Set R3) ∩ closedBall 0 c) (ball 0 1) := by
    intro x hx
    rw [agree hx.1]
    exact inside ⟨hx.1,closedBall_subset_ball hlt hx.2⟩
  obtain ⟨u,L,hL,lB,uf,eq⟩ := localize_exterior_trace M q cK off hc hlt fix keep
  exact ⟨u,⟨L,hL,lB,uf⟩,eq.trans agree⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
